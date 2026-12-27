// Check both defenses independently. Use a private copy so a parallel
// positive test always sees the original file, even on failure.
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';

const dir = process.argv[2];
const root = mkdtempSync(join(dir, '.negative-'));
try {
  const out = join(root, dir);
  for (const path of [out, join(root, 'build/verified'), join(root, 'tests/verified')])
    mkdirSync(path, {recursive: true});
  const entry = readFileSync('tests/verified/modules.txt', 'utf8').split('\n').find(s => s.endsWith(':poly'));
  writeFileSync(join(root, 'tests/verified/modules.txt'), entry + '\n');
  copyFileSync('build/verified/poly.wasm', join(root, 'build/verified/poly.wasm'));
  for (const file of ['poly.json', 'poly.lean']) copyFileSync(join(dir, file), join(out, file));

  const bytes = readFileSync(join(dir, 'poly.wasm'));
  const pos = bytes.indexOf('poly');
  assert.ok(pos >= 0);
  bytes[pos] ^= 32; // Rename an export without changing length or validity.
  writeFileSync(join(out, 'poly.wasm'), bytes);
  execFileSync('wasm-tools', ['validate', join(out, 'poly.wasm')]);
  const path = join(out, 'poly.json');
  const row = JSON.parse(readFileSync(path, 'utf8'));
  const run = (action, ...names) => spawnSync(process.execPath,
    [resolve('tools/optimized.mjs'), ...(row.locals === 'grouped' ? ['--group-locals'] : []),
      action, row.level, ...names], {cwd: root, encoding: 'utf8'});
  const stale = run('report');
  assert.equal(stale.status, 1);
  assert.match(stale.stderr, /stale optimization report/);
  row.after.sha256 = createHash('sha256').update(bytes).digest('hex');
  writeFileSync(path, JSON.stringify(row));
  const forged = run('report');
  assert.equal(forged.status, 0, forged.stderr);

  // Replay the generated theorem against the altered literal bytes.
  const check = spawnSync('tests/axioms.sh', [join(out, 'poly.lean')], {encoding: 'utf8'});
  assert.equal(check.status, 1, check.stderr);
  assert.match(check.stdout, /error: Tactic `decide` proved that the proposition\s+\(Wasm\.Encoding\.assemble sections bodies data == bytes\.data\.toList\) = true\s+is false/);
  writeFileSync(join(out, 'poly.lean'), 'example : True := True.intro\n');
  const replaced = run('replay', 'poly');
  assert.equal(replaced.status, 1);
  assert.match(replaced.stderr, /unexpected proof source/);
  console.log('Rejected stale report and modified valid Wasm with matching report');
} finally {
  rmSync(root, {recursive: true, force: true});
}
