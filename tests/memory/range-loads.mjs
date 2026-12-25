// Count dynamic loads in disposable copies. The kernel and reference tests
// always read the original files. No instrumented binary is saved.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { array, checkArray } from './array.mjs';

const root = process.argv[2];

function meter(demo, stage, name) {
  const file = join(root, 'mem-' + stage, demo + '.wasm');
  const wat = execFileSync('wasm-tools', ['print', file], {encoding: 'utf8'});
  const match = wat.match(new RegExp('\\(export "' + name + '" \\(func (\\d+)\\)\\)'));
  assert(match);
  const start = wat.indexOf('  (func (;' + match[1] + ';)');
  const end = wat.indexOf('\n  )', start);
  assert(start > 0 && end > start);
  // Add a counter after the existing globals. The counter update leaves
  // the load address and all other operands on the stack.
  const body = wat.slice(start, end).replace(/^ +i64\.load\b/gm, load =>
    '  global.get $reads\n  i64.const 1\n  i64.add\n  global.set $reads\n' + load);
  const input = (wat.slice(0, start) + body + wat.slice(end)).replace('  (export ',
    '  (global $reads (export "reads") (mut i64) (i64.const 0))\n  (export ');
  const measured = execFileSync('wasm-tools', ['parse', '-'], {input});
  const instantiate = bytes => new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
  const raw = instantiate(readFileSync(file));
  const counted = instantiate(measured);
  return values => {
    let result;
    counted.reads.value = 0n;
    for (const x of [raw, counted]) {
      const ptr = array(x, values);
      const actual = x[name](ptr);
      if (x === raw) result = actual;
      else assert.equal(actual, result);
      checkArray(x, ptr, values);
      x.release(ptr);
    }
    return {result, reads: counted.reads.value};
  };
}

for (const [demo, name] of [['choice', 'textSize'], ['drone', 'validHeights']]) {
  const before = meter(demo, 'loops', name);
  const after = meter(demo, 'ranges', name);
  const run = values => {
    const a = before(values);
    const b = after(values);
    assert.equal(a.result, b.result);
    const n = BigInt(values.length);
    assert.equal(a.reads, 2n * n + 1n);
    assert.equal(b.reads, n + 1n);
    return [a.reads, b.reads];
  };
  for (const n of [0, 1, 64, 2048]) {
    const [a, b] = run(Array.from({length: n}, (_, i) => BigInt(i)));
    console.log(name, n, 'elements, i64.load executions', a, '->', b);
  }
  if (demo === 'drone') {
    let oldTotal = 0n, newTotal = 0n;
    const terrain = readFileSync('tests/drone/corpus.txt', 'utf8').trimEnd().split('\n');
    for (const line of terrain) {
      const input = line.split('|')[0];
      const [a, b] = run(input ? input.split(',').map(BigInt) : []);
      oldTotal += a;
      newTotal += b;
    }
    console.log(name, terrain.length, 'reference terrains, i64.load executions', oldTotal, '->', newTotal);
  }
}
