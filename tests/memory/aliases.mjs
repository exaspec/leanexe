// Count loads only in the specified function. Check each instrumented
// copy against its literal file and compare the two stages byte for byte
// in linear memory, including after a trap.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { array, checkArray } from './array.mjs';
import { meter } from './load-meter.mjs';

const root = process.argv[2];
function compare(demo, name, work) {
  let first;
  return ['ranges', 'alias'].map(stage => {
    const {raw, counted} = meter(root, demo, stage, name);
    for (const x of [raw, counted]) {
      const result = work(x);
      const state = [result, x.allocCount.value, x.freeCount.value];
      const memory = Buffer.from(x.memory.buffer);
      if (!first) first = {state, memory};
      assert.deepEqual(state, first.state);
      assert(memory.equals(first.memory), demo + '.' + name + ' memory differs');
    }
    return counted.reads.value;
  });
}

for (const n of [0, 1, 2, 10, 2048]) {
  const values = Array.from({length: n}, (_, i) => BigInt.asUintN(64, BigInt(i * 17 - 31)));
  const bins = Array(10).fill(0n);
  for (const v of values) bins[Number(v % 10n)]++;
  const loads = compare('histogram', 'histogram', x => {
    const src = array(x, values);
    const dst = x.histogram(src);
    checkArray(x, src, values);
    checkArray(x, dst, bins);
    x.release(src);
    x.release(dst);
    return dst;
  });
  assert.deepEqual(loads, [BigInt(2 * n + 1), BigInt(n + 2)]);
  console.log('histogram', n, 'items, caller loads', ...loads);
}

// Seed an unowned input before the next allocation. Force each
// predicate to fail independently as well as testing partial overlaps.
const probe = meter(root, 'histogram', 'ranges', 'histogram').raw;
const next = probe.alloc(88n);
function forged(offset, n, high = 0n) {
  return compare('histogram', 'histogram', x => {
    const src = next + offset;
    new DataView(x.memory.buffer).setBigUint64(Number(src), n, true);
    const dst = x.histogram(src + high);
    assert.equal(dst, next);
    return dst;
  });
}
// Same header, same saved length. A different high half must not
// select the fast loop. The counting loop runs all ten iterations.
for (const high of [0n, 1n << 32n]) assert.deepEqual(forged(0n, 10n, high), [21n, 22n]);
// The allocator rewrites its link word to zero outside the bucket range.
assert.deepEqual(forged(-8n, 3n), [4n, 5n]);
// A bucket can change the length again after the initial clearing.
for (const offset of [1n, 7n, 8n, 9n, 79n, 80n]) {
  const [old, current] = forged(offset, 3n);
  assert.equal(current, old + 1n);
}
// The last byte overlaps, but clearing it leaves the length unchanged.
// The following byte is the first safe header.
assert.deepEqual(forged(87n, 256n), [513n, 514n]);
assert.deepEqual(forged(88n, 256n), [513n, 258n]);

for (const remaining of [7, 8]) {
  compare('histogram', 'histogram', x => {
    const addr = x.memory.buffer.byteLength - remaining;
    if (remaining === 8) new DataView(x.memory.buffer).setBigUint64(addr, 1n, true);
    assert.throws(() => x.histogram(BigInt(addr)), WebAssembly.RuntimeError);
  });
}
console.log('Histogram overlap, changed header, address wrap and trap cases passed');

const floor = compare('drone', 'floorAt', x => {
  const values = Array.from({length: 2048}, (_, i) => BigInt(i));
  const p = array(x, values);
  const results = values.map(i => x.floorAt(p, i));
  checkArray(x, p, values);
  x.release(p);
  return results;
});
assert.deepEqual(floor, [6144n, 4096n]);
console.log('Drone.floorAt, 2048 calls, loads', ...floor);

// Count calls from the planner on complete reference terrains, keeping
// each instance alive across the corpus to exercise reuse of free blocks.
const terrain = readFileSync('tests/drone/corpus.txt', 'utf8').trimEnd().split('\n');
const words = text => text ? text.split(',').map(BigInt) : [];
const planner = compare('drone', 'floorAt', x => {
  for (const line of terrain) {
    const [values, expected] = line.split('|');
    const heights = words(values);
    const input = array(x, heights);
    const result = x.compute(input);
    checkArray(x, result, words(expected));
    checkArray(x, input, heights);
    x.release(result);
    x.release(input);
    assert.equal(x.allocCount.value, x.freeCount.value);
  }
});
assert.deepEqual(planner, [18806130n, 12537420n]);
console.log('Drone.floorAt via compute,', terrain.length, 'reference terrains, loads', ...planner);

for (const demo of ['histogram', 'choice', 'drone']) {
  const loads = compare(demo, 'release', x => {
    const a = x.alloc(16n), b = x.alloc(16n), c = x.alloc(16n);
    x.release(a);
    x.release(c);
    if (x.reads) x.reads.value = 0n;
    x.release(b);
    assert.equal(x.alloc(144n), a);
    return a;
  });
  assert.deepEqual(loads, [13n, 11n]);
  console.log(demo, 'two-sided coalescing loads', ...loads);
}
