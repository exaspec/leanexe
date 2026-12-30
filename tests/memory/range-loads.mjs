import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { array, checkArray } from './array.mjs';
import { meter } from './load-meter.mjs';

const root = process.argv[2];

function measure(demo, stage, name) {
  const {raw, counted} = meter(root, demo, stage, name);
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
  const before = measure(demo, 'loops', name);
  const after = measure(demo, 'ranges', name);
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
