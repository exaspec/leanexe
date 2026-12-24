// Compare calls in the same two instances. A fresh instance per call would
// miss a damaged pool or a release that corrupts the next allocation.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const [input, output] = process.argv.slice(2);
if (!input || !output) throw Error('usage: lookup.mjs original.wasm optimized.wasm');

function load(path) {
  const module = new WebAssembly.Module(readFileSync(path));
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  return { exports: WebAssembly.Module.exports(module), api: new WebAssembly.Instance(module).exports };
}

const before = load(input);
const after = load(output);
assert.deepEqual(after.exports, before.exports);
const counters = api => [api.allocCount.value, api.freeCount.value];
assert.deepEqual(counters(before.api), [0n, 0n]);
assert.deepEqual(counters(after.api), [0n, 0n]);
const memory = after.api.memory.buffer;
const initial = new Uint8Array(memory).slice();
const indices = [0n, 1n, 2n, 3n, 4n, 0xffffffffn, 0x100000000n, 0x100000002n, (1n << 64n) - 1n];
for (let bit = 0n; bit < 64n; bit++)
  for (let offset = 0n; offset < 4n; offset++) indices.push((1n << bit) + offset);

let calls = 0n;
for (const i of indices) {
  const expected = i === 0n ? 65n : i === 2n ? 255n : 0n;
  for (const name of ['lookup', 'helper']) {
    assert.equal(before.api[name](i), expected, `original ${name}(${i})`);
    assert.equal(after.api[name](i), expected, `optimized ${name}(${i})`);
    calls++;
    assert.deepEqual(counters(before.api), [calls, calls]);
    assert.deepEqual(counters(after.api), [0n, 0n]);
  }
}
assert.equal(after.api.memory.buffer, memory);
assert.deepEqual(new Uint8Array(memory), initial);
console.log(`${calls} calls agree. Allocation/release pairs reduced from ${calls} to zero.`);
