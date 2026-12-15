// A separate, tiny registry exercises the real audit, including the export table of a Wasm file.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const trigHelpers = 'kernelSin kernelCos remSmall remMedium mul64 clz64 window mulTop shiftTop ' +
  'remLarge remPio2 sinWith cosWith';
const logHelpers = 'logNear1 logCore logWith';
const modules = {
  trig: trigHelpers + ' sin cos',
  log: logHelpers + ' log',
  liblinalg64: 'add axpy dot grid matMul matMulT matVec',
  liblinalg32: 'scale32 axpyArray32 matVec32 add32 linear32',
  libtrees: 'size incr setKey leftChild splitRoot sum height insert',
  burgers: 'burgersCheck burgersCheckBudget',
  lineratingforecast: 'gate',
  bessel: trigHelpers + ' ' + logHelpers + ' entry rangeOf pAsym qRatio invsqrtpi tpi asym0 ' +
    'j0With y0With asym1 j1With y1With order phaseCos phaseSin jnBackward jnWith ynWith j0 j1 y0 y1 jn yn',
  besselscaled: 'ynScaled',
  floats: 'piecewise hypot inBand clamp negate least most minSum harmonic mixed combined mean ' +
    'truncate bits ofBits roundTrip scaleByPower literals',
  floats32: 'identity mixed read same replace push borrowedPush duplicate collect build paired ' +
    'literal count arithmetic piecewise hypot inBand clamp negate absolute nearest least most ' +
    'convert ofBits bits truncate signedConvert signedTruncate roundTrip affine total indexSum ' +
    'guarded tailSign deep',
};

test('coverage requires actual exports and positive unambiguous execution counts', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'coverage-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const registry = join(cwd, 'tests/verified');
  mkdirSync(registry, { recursive: true });
  const names = [...Object.keys(modules), 'other'];
  writeFileSync(join(registry, 'modules.txt'), names.map(m => 'M:C:' + m).join('\n'));
  const separate = join(registry, 'no-cases.txt');
  writeFileSync(separate, 'other make other runs its own suite\n');
  writeFileSync(join(registry, 'library-cases.txt'), 'a|f|liblinalg32|matVec32\n');
  const writeModule = (m, names) => {
    const input = '(module ' + names.split(' ').map(f => '(func (export "' + f + '"))').join(' ') + ')';
    const bytes = execFileSync('wasm-tools', ['parse', '-'], { input });
    writeFileSync(join(cwd, m + '.wasm'), bytes);
    return createHash('sha256').update(bytes).digest('hex');
  };
  writeModule('other', 'test');
  const runs = [];
  for (const [module, names] of Object.entries(modules)) {
    const sha256 = writeModule(module, names);
    const allocations = ['burgers', 'lineratingforecast'].includes(module) ? 2 : 1;
    for (const fn of names.split(' ')) runs.push({ module, export: fn, cases: 2, allocations, sha256 });
  }
  function check(rows, diagnostic) {
    writeFileSync(join(cwd, 'results.json'), JSON.stringify(rows));
    const run = spawnSync(process.execPath, [resolve('tests/verified/coverage.mjs'), cwd],
      { cwd, encoding: 'utf8' });
    assert.equal(run.status, diagnostic ? 1 : 0, run.stderr);
    if (diagnostic) assert.match(run.stderr, diagnostic);
  }
  check(runs);
  check([{ ...runs[0], sha256: '0'.repeat(64) }, ...runs.slice(1)], /trig\.kernelSin: Wasm digest mismatch/);
  writeFileSync(separate, '');
  check(runs, /other: no cases or separate suite/);
  writeFileSync(separate, 'other\n');
  check(runs, /other: invalid separate suite/);
  writeFileSync(separate, 'other make other\ngone make gone\n');
  check(runs, /gone: unknown module in separate suites/);
  writeFileSync(separate, 'other make other\n');
  for (const fn of ['burgersCheck', 'burgersCheckBudget', 'gate']) {
    check(runs.map(r => r.export === fn ? { ...r, allocations: 1 } : r),
          new RegExp(fn + ': missing allocation check'));
  }
  writeModule('bessel', modules.bessel + ' extraHelper');
  check(runs, /bessel\.extraHelper: no cases/);
  writeModule('bessel', modules.bessel);
  for (const [name, fn] of [['bessel', 'yn'], ['bessel', 'ynWith'], ['besselscaled', 'ynScaled'],
      ['trig', 'remPio2'], ['log', 'logNear1'], ['lineratingforecast', 'gate'],
      ['floats', 'roundTrip'], ['floats32', 'roundTrip']]) {
    check(runs.filter(r => r.module !== name || r.export !== fn),
          new RegExp(name + '\\.' + fn + ': no cases'));
  }
  check([...runs, runs[0]], /trig\.kernelSin: duplicate result/);
  for (const bad of [{ cases: null }, { cases: 0 }, { allocations: 3 }, { allocations: -1 }]) {
    check([{ ...runs[0], ...bad }, ...runs.slice(1)], /trig\.kernelSin: invalid counts/);
  }
  const rest = runs.filter(r => r.export !== 'burgersCheckBudget');
  check(rest, /burgers\.burgersCheckBudget: no cases/);
  writeModule('burgers', 'burgersCheck');
  check(rest, /burgers\.burgersCheckBudget: absent from exports/);
});
