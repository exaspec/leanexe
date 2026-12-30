// A focused sample that doesn't require building all native case
// generators. Convert the Drone oracle's compact notation to cases.py's
// host format. The full cases-opt target uses the normal generators.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const dir = process.argv[2];
const lines = file => readFileSync(file, 'utf8').trimEnd().split('\n');
const cases = lines('tests/verified/optimized.txt');
const array = s => '[' + (s ? s.split(',').join(', ') : '') + ']';
for (const line of lines('tests/drone/cases.txt')) {
  const fields = line.split('|');
  assert.equal(fields.length, 5);
  if (fields[2] === 'array-u64') fields[4] = array(fields[4]);
  else if (fields[2].startsWith('list:')) fields[4] = fields[4].split(',').join(' ');
  cases.push(fields.join('|'));
}
for (const line of lines('tests/drone/corpus.txt')) {
  const [input, expected] = line.split('|');
  cases.push(['drone', 'compute', 'array-u64', 'array-u64:' + input, array(expected), 2].join('|'));
}

function run(path, report) {
  const output = join(dir, report + '.json');
  execFileSync('uv', ['run', 'tests/verified/cases.py', '--wasm-dir', path,
    '--precompile', '--report', output, '--counters'],
    {input: cases.join('\n') + '\n', stdio: ['pipe', 'inherit', 'inherit']});
  return JSON.parse(readFileSync(output, 'utf8')).map(({sha256, ...row}) => row);
}
assert.deepEqual(run('build/verified', 'smoke-source'), run(dir, 'smoke-optimized'));
