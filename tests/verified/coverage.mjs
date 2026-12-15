// Compare executed cases to the function exports in the emitted files. Include all modules in the
// inventory. Enforce complete direct coverage for the audited modules and every shared case mapping.
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync, rmSync } from 'node:fs';
import { join } from 'node:path';

const dir = process.argv[2] ?? 'build/verified';
const report = join(dir, 'coverage.json');
rmSync(report, { force: true });
const readLines = path => readFileSync(path, 'utf8').trim().split('\n');
// Keep a separate inventory so deleting an export, its mapping and its calls together still fails.
const trigHelpers = ['kernelSin', 'kernelCos', 'remSmall', 'remMedium', 'mul64', 'clz64',
  'window', 'mulTop', 'shiftTop', 'remLarge', 'remPio2', 'sinWith', 'cosWith'];
const logHelpers = ['logNear1', 'logCore', 'logWith'];
const audited = {
  trig: [...trigHelpers, 'sin', 'cos'],
  log: [...logHelpers, 'log'],
  bessel: [...trigHelpers, ...logHelpers, 'entry', 'rangeOf', 'pAsym', 'qRatio', 'invsqrtpi',
    'tpi', 'asym0', 'j0With', 'y0With', 'asym1', 'j1With', 'y1With', 'order', 'phaseCos',
    'phaseSin', 'jnBackward', 'jnWith', 'ynWith', 'j0', 'j1', 'y0', 'y1', 'jn', 'yn'],
  liblinalg64: ['add', 'axpy', 'dot', 'grid', 'matMul', 'matMulT', 'matVec'],
  liblinalg32: ['scale32', 'axpyArray32', 'matVec32', 'add32', 'linear32'],
  libtrees: ['size', 'incr', 'setKey', 'leftChild', 'splitRoot', 'sum', 'height', 'insert'],
  burgers: ['burgersCheck', 'burgersCheckBudget'],
  lineratingforecast: ['gate'],
  besselscaled: ['ynScaled'],
  floats: ['piecewise', 'hypot', 'inBand', 'clamp', 'negate', 'least', 'most', 'minSum',
    'harmonic', 'mixed', 'combined', 'mean', 'truncate', 'bits', 'ofBits', 'roundTrip',
    'scaleByPower', 'literals'],
  floats32: ['identity', 'mixed', 'read', 'same', 'replace', 'push', 'borrowedPush', 'duplicate',
    'collect', 'build', 'paired', 'literal', 'count', 'arithmetic', 'piecewise', 'hypot',
    'inBand', 'clamp', 'negate', 'absolute', 'nearest', 'least', 'most', 'convert', 'ofBits',
    'bits', 'truncate', 'signedConvert', 'signedTruncate', 'roundTrip', 'affine', 'total',
    'indexSum', 'guarded', 'tailSign', 'deep'],
};
const required = new Set(Object.keys(audited));
// These generators check the live array count on every return, including rejected inputs.
// A deleted expectation must fail even if the result and the case count still agree.
const allocationRequired = new Set(['burgers.burgersCheck', 'burgers.burgersCheckBudget',
  'lineratingforecast.gate']);
const delegated = new Map();
for (const line of readLines('tests/verified/no-cases.txt').filter(Boolean)) {
  const [name, ...reason] = line.split(' ');
  if (!reason.join(' ').trim() || delegated.has(name)) throw Error(name + ': invalid separate suite');
  delegated.set(name, reason.join(' '));
}
const mapped = new Set(readLines('tests/verified/library-cases.txt').map(line =>
  line.split('|').slice(2).join('.')));
for (const [name, exports] of Object.entries(audited)) {
  for (const fn of exports) mapped.add(name + "." + fn);
}
const runs = JSON.parse(readFileSync(join(dir, 'results.json'), 'utf8'));
const counts = new Map();
const rows = [];
const errors = [];
const registered = new Set();
for (const row of runs) {
  const key = row.module + "." + row.export;
  if (counts.has(key)) errors.push(key + ": duplicate result");
  if (!Number.isSafeInteger(row.cases) || row.cases < 1 ||
      !Number.isSafeInteger(row.allocations) || row.allocations < 0 || row.allocations > row.cases) {
    errors.push(key + ": invalid counts");
  } else if (allocationRequired.has(key) && row.allocations !== row.cases) {
    errors.push(key + ": missing allocation check");
  }
  counts.set(key, row);
}
for (const line of readLines('tests/verified/modules.txt')) {
  const name = line.split(':')[2];
  if (registered.has(name)) errors.push(name + ': duplicate module');
  registered.add(name);
  const bytes = readFileSync(join(dir, name + '.wasm'));
  const sha256 = createHash('sha256').update(bytes).digest('hex');
  const wasm = new WebAssembly.Module(bytes);
  const funcs = WebAssembly.Module.exports(wasm).filter(e =>
    e.kind === 'function' && e.name !== 'alloc' && e.name !== 'release');
  if (!funcs.length && required.has(name)) errors.push(name + ': no application exports');
  if (!delegated.has(name) && !funcs.some(f => counts.has(name + '.' + f.name))) {
    errors.push(name + ': no cases or separate suite');
  }
  for (const f of funcs) {
    const key = name + '.' + f.name;
    const row = counts.get(key) ?? { module: name, export: f.name, cases: 0, allocations: 0, sha256 };
    if (row.sha256 !== sha256) errors.push(key + ': Wasm digest mismatch');
    rows.push({ ...row, separateSuite: delegated.get(name) });
    if ((required.has(name) || mapped.has(key)) && row.cases === 0) errors.push(key + ': no cases');
    counts.delete(key);
    mapped.delete(key);
  }
  required.delete(name);
  delegated.delete(name);
}
for (const name of delegated.keys()) errors.push(name + ': unknown module in separate suites');
for (const key of [...counts.keys(), ...mapped, ...required]) errors.push(key + ': absent from exports');
writeFileSync(report, JSON.stringify(rows, null, 2) + '\n');
console.log('Directly tested ' + rows.filter(row => row.cases > 0).length + ' of ' + rows.length +
            ' application exports. See ' + report + ' for case counts and separate suites.');
if (errors.length) {
  console.error(errors.join('\n'));
  process.exitCode = 1;
}
