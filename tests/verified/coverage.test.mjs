// A separate, tiny registry exercises the real audit, including the export table of a Wasm file.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const modules = {
  liblinalg64: 'add axpy dot grid matMul matMulT matVec',
  liblinalg32: 'scale32 axpyArray32 matVec32 add32 linear32',
  libtrees: 'size incr setKey leftChild splitRoot sum height insert',
  burgers: 'burgersCheck burgersCheckBudget',
};

test('coverage requires actual exports and positive unambiguous execution counts', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'coverage-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const registry = join(cwd, 'tests/verified');
  mkdirSync(registry, { recursive: true });
  writeFileSync(join(registry, 'modules.txt'), Object.keys(modules).map(m => 'M:C:' + m).join('\n'));
  writeFileSync(join(registry, 'no-cases.txt'), '');
  writeFileSync(join(registry, 'library-cases.txt'), 'a|f|liblinalg32|matVec32\n');
  const writeModule = (m, names) => {
    const input = '(module ' + names.split(' ').map(f => '(func (export "' + f + '"))').join(' ') + ')';
    const bytes = execFileSync('wasm-tools', ['parse', '-'], { input });
    writeFileSync(join(cwd, m + '.wasm'), bytes);
  };
  const runs = [];
  for (const [module, names] of Object.entries(modules)) {
    writeModule(module, names);
    for (const fn of names.split(' ')) runs.push({ module, export: fn, cases: 2, allocations: 1 });
  }
  function check(rows, diagnostic) {
    writeFileSync(join(cwd, 'results.json'), JSON.stringify(rows));
    const run = spawnSync(process.execPath, [resolve('tests/verified/coverage.mjs'), cwd],
      { cwd, encoding: 'utf8' });
    assert.equal(run.status, diagnostic ? 1 : 0, run.stderr);
    if (diagnostic) assert.match(run.stderr, diagnostic);
  }
  check(runs);
  check([...runs, runs[0]], /liblinalg64\.add: duplicate result/);
  for (const bad of [{ cases: null }, { cases: 0 }, { allocations: 3 }, { allocations: -1 }]) {
    check([{ ...runs[0], ...bad }, ...runs.slice(1)], /liblinalg64\.add: invalid counts/);
  }
  const rest = runs.filter(r => r.export !== 'burgersCheckBudget');
  check(rest, /burgers\.burgersCheckBudget: no cases/);
  writeModule('burgers', 'burgersCheck');
  check(rest, /burgers\.burgersCheckBudget: absent from exports/);
});
