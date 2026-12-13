// Compare executed cases to the function exports in the emitted files. Include all modules in the
// inventory. Enforce complete direct coverage for the audited modules and every shared case mapping.
import { readFileSync, writeFileSync, rmSync } from 'node:fs';
import { join } from 'node:path';

const dir = process.argv[2] ?? 'build/verified';
const readLines = path => readFileSync(path, 'utf8').trim().split('\n');
const required = new Set(['liblinalg64', 'liblinalg32', 'libtrees']);
const delegated = new Map(readLines('tests/verified/no-cases.txt').map(line => {
  const [name, ...reason] = line.split(' ');
  return [name, reason.join(' ')];
}));
const mapped = new Set(readLines('tests/verified/library-cases.txt').map(line =>
  line.split('|').slice(2).join('.')));
const report = join(dir, 'coverage.json');
rmSync(report, { force: true });
const runs = JSON.parse(readFileSync(join(dir, 'results.json'), 'utf8'));
const counts = new Map(runs.map(row => [row.module + '.' + row.export, row]));
const rows = [];
const errors = [];
for (const line of readLines('tests/verified/modules.txt')) {
  const name = line.split(':')[2];
  const wasm = new WebAssembly.Module(readFileSync(join(dir, name + '.wasm')));
  const funcs = WebAssembly.Module.exports(wasm).filter(e =>
    e.kind === 'function' && e.name !== 'alloc' && e.name !== 'release');
  if (!funcs.length && required.has(name)) errors.push(name + ': no application exports');
  for (const f of funcs) {
    const key = name + '.' + f.name;
    const row = counts.get(key) ?? { module: name, export: f.name, cases: 0, allocations: 0 };
    rows.push({ ...row, separateSuite: delegated.get(name) });
    if ((required.has(name) || mapped.has(key)) && row.cases === 0) errors.push(key + ': no cases');
    counts.delete(key);
    mapped.delete(key);
  }
  required.delete(name);
}
for (const key of [...counts.keys(), ...mapped, ...required]) errors.push(key + ': absent from exports');
writeFileSync(report, JSON.stringify(rows, null, 2) + '\n');
console.log('Directly tested ' + rows.filter(row => row.cases > 0).length + ' of ' + rows.length +
            ' application exports. See ' + report + ' for case counts and separate suites.');
if (errors.length) {
  console.error(errors.join('\n'));
  process.exitCode = 1;
}
