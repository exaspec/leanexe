// Keep the original registry as the sole mapping from artifact names to
// Lean constants. An emitted recipe is an untrusted proof hint. Verification
// reconstructs the theorem input from the registry and reads the actual bytes.
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const grouped = process.argv[2] === '--group-locals';
const [action, level, name, ...extra] = process.argv.slice(grouped ? 3 : 2);
const standard = { O0: 'original', O1: 'localRules', O2: 'reuse', O3: 'aggressive' };
const fixed = {...standard, Oruntime: 'runtime'};
const bySize = new Set([...Object.values(standard), 'compact', 'bounds', 'loops', 'ranges', 'alias', 'specialized']);
if ((level !== 'Os' && !Object.hasOwn(fixed, level)) || extra.length)
  throw Error('expected O0, O1, O2, O3, Os or Oruntime');
const dir = join(grouped ? 'build/grouped' : 'build/optimized', level);
const registry = new Map();
for (const row of readFileSync('tests/verified/modules.txt', 'utf8').trimEnd().split('\n')) {
  const [mod, source, key, ...rest] = row.split(':');
  if (rest.length || ![mod, source].every(x => /^[A-Za-z_][A-Za-z0-9_.]*$/.test(x))
      || !/^[A-Za-z0-9_]+$/.test(key) || registry.has(key)) throw Error('bad registry row ' + row);
  registry.set(key, {mod, source});
}
const input = key => join('build/verified', key + '.wasm');
const output = key => join(dir, key + '.wasm');
const record = key => join(dir, key + '.json');
function info(path) {
  const bytes = readFileSync(path);
  return {bytes: bytes.length, sha256: createHash('sha256').update(bytes).digest('hex')};
}
function describe(key, recipe) {
  if (level === 'Os' ? !bySize.has(recipe) : recipe !== fixed[level])
    throw Error(key + ': invalid recipe for ' + level);
  const before = info(input(key)), after = info(output(key));
  if (level === 'Os' && after.bytes > before.bytes) throw Error(key + ': Os grew');
  return {name: key, level, ...registry.get(key), recipe, before, after,
    ...(grouped ? {locals: 'grouped'} : {})};
}
function read(key) {
  const row = JSON.parse(readFileSync(record(key), 'utf8'));
  if (JSON.stringify(describe(key, row.recipe)) !== JSON.stringify(row))
    throw Error(key + ': stale optimization report, re-emit the module');
  return row;
}
function emit(key) {
  mkdirSync(dir, {recursive: true});
  const temp = mkdtempSync(join(dir, '.emit-'));
  try {
    const path = join(temp, key + '.wasm');
    const recipe = execFileSync('lake', ['env', 'tests/verified/checked-env.sh', 'lean', '-j1',
      '--run', 'tools/Optimize.lean', ...(grouped ? ['--group-locals'] : []), '--record', '-' + level, input(key), path],
      {encoding: 'utf8'}).trim();
    execFileSync('wasm-tools', ['validate', path], {stdio: 'inherit'});
    if (!grouped && level === 'O0' && !readFileSync(path).equals(readFileSync(input(key))))
      throw Error(key + ': O0 changed the file');
    renameSync(path, output(key));
    const row = describe(key, recipe);
    writeFileSync(join(temp, 'record'), JSON.stringify(row) + '\n');
    renameSync(join(temp, 'record'), record(key));
    console.log(level, key, recipe, row.before.bytes, '->', row.after.bytes, 'bytes');
  } finally {
    rmSync(temp, {recursive: true, force: true});
  }
}
function verify(key) {
  const audit = join(dir, key + '.proofs.json');
  rmSync(audit, {force: true});
  const row = read(key);
  const {mod, source, recipe} = row;
  const proof = join(dir, key + '.lean');
  writeFileSync(proof, [
    'import Verified.Memory.Optimized', 'import ' + mod, '',
    'set_option maxRecDepth 100000', 'set_option maxHeartbeats 20000000', '',
    (grouped ? 'grouped_file' : 'optimized_file') + ' optimized ' + source + ' ' + recipe + ' "' + key + '.wasm"', ''
  ].join('\n'));
  const run = spawnSync('tests/axioms.sh', [proof],
    {encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit']});
  if (run.error) throw run.error;
  process.stdout.write(run.stdout);
  if (run.status !== 0) throw Error(key + ': file verification failed');
  const proofs = [...run.stdout.matchAll(/^'optimized\.(.+)' (?:depends on axioms:|does not depend on any axioms)/gm)]
    .map(match => match[1]).sort();
  if (new Set(proofs).size !== proofs.length ||
      !['file', 'equivalent', 'implements'].every(name => proofs.includes(name)))
    throw Error(key + ': incomplete or duplicate axiom reports');
  writeFileSync(audit, JSON.stringify({...row, proofs}, null, 2) + '\n');
}
if (action === 'report' && !name) {
  const rows = [...registry.keys()].map(read);
  const total = field => rows.reduce((sum, row) => sum + row[field].bytes, 0);
  writeFileSync(join(dir, 'report.json'), JSON.stringify(rows, null, 2) + '\n');
  console.log(level, rows.length, 'modules,', total('before'), '->', total('after'), 'bytes');
} else if (registry.has(name) && action === 'emit') emit(name);
else if (registry.has(name) && action === 'verify') verify(name);
else throw Error('usage: optimized.mjs [--group-locals] emit|verify LEVEL REGISTERED_NAME | report LEVEL');
