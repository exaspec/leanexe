// Independent file and arithmetic checks. Only instantiate modules built by
// the test target. Check the whole binary against an independent extractor.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { closeWasm } from '../../tools/close-wasm.mjs';
import { packedOracle } from './packed.mjs';

const u64 = n => BigInt.asUintN(64, n);
const instantiate = bytes => new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;

// Private memories, globals and extra functions need not be exported.
// Check section contents separately from the byte-for-byte comparison.
export function checkLayout(bytes) {
  assert(WebAssembly.validate(bytes));
  let pos = 8;
  function unsigned() {
    let n = 0, scale = 1, byte;
    do {
      byte = bytes[pos++];
      n += (byte & 127) * scale;
      scale *= 128;
    } while (byte & 128);
    return n;
  }
  const expected = [[1, 1], [2, 0], [3, 1], [5, 0], [6, 0], [7, 1], [10, 1]];
  for (const [id, count] of expected) {
    assert.equal(bytes[pos++], id, 'wrong section');
    const size = unsigned(), end = pos + size;
    assert.equal(unsigned(), count, 'section ' + id + ' count');
    pos = end;
  }
  assert.equal(pos, bytes.length, 'unexpected trailing section');
}

export function checkArtifact(name, source, closed) {
  checkLayout(closed);
  assert.deepEqual(closed, closeWasm(source, name), name + ' binary differs');
  const module = new WebAssembly.Module(closed);
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  assert.deepEqual(WebAssembly.Module.exports(module), [{ name, kind: 'function' }]);
  checkValues(name, source, closed);
}

export function checkValues(name, source, closed) {
  const old = instantiate(source);
  const now = instantiate(closed)[name];
  let calls = 0;
  function check(expected, ...args) {
    assert.equal(u64(old[name](...args)), expected);
    assert.equal(u64(now(...args)), expected);
    calls++;
  }
  switch (name) {
    case 'ceilSqrt':
      // Cover every point at which the answer changes in the proved domain.
      check(0n, 0n);
      for (let i = 1n; i <= 65536n; i++) {
        check(i, (i - 1n) ** 2n + 1n);
        check(i, i * i);
        if (i > 1n) check(i, i * i - 1n);
      }
      break;
    case 'gcd': {
      function gcd(a, b) {
        while (b) [a, b] = [b, a % b];
        return a;
      }
      const words = Array.from({ length: 256 }, (_, i) => BigInt(i));
      words.push(1n << 32n, 1n << 63n, u64(-1n), u64(-2n), 12200160415121876738n, 7540113804746346429n);
      for (const a of words) for (const b of words) check(gcd(a, b), a, b);
      break;
    }
    case 'fib': {
      let a = 0n, b = 1n;
      for (let i = 0n; i <= 1024n; i++) {
        check(a, i);
        [a, b] = [b, u64(a + b)];
      }
      break;
    }
    case 'loop':
      for (let i = 0n; i <= 1024n; i++) check(literalSum(i), i);
      break;
    default: throw new Error('no oracle for ' + name);
  }
  if ('allocCount' in old) {
    assert.equal(old.allocCount.value, 0n);
    assert.equal(old.freeCount.value, 0n);
  }
  console.log(name === 'loop' ? 'loop (scalar witness)' : name,
    calls, 'calls,', source.length, '->', closed.length, 'bytes');
}

const literalSum = n => 320n * (n / 3n) + (n % 3n ? 65n : 0n);

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const dir = process.argv[2];
  const file = name => readFileSync(join(dir, name + '.wasm'));
  for (const name of ['ceilSqrt', 'gcd', 'fib', 'loop'])
    checkArtifact(name, file(name + '-source'), file(name));

  // The comparison above uses the specialized scalar witness. Also compare
  // against the original, allocating program and count actual allocator calls.
  const original = file('literals');
  assert.throws(() => closeWasm(original, 'loop'), /unsupported opcode/);
  assert.deepEqual(file('loop'), packedOracle(original, 3), 'unexpected packed output');
  const intermediate = file('packed');
  assert.deepEqual(closeWasm(intermediate, 'loop'), file('loop'));
  const closed = file('loop');
  const old = instantiate(original), packed = instantiate(intermediate), now = instantiate(closed);
  assert.deepEqual(Object.keys(packed), Object.keys(old));
  const initial = Buffer.from(new Uint8Array(packed.memory.buffer));
  let total = 0n;
  for (const n of [0n, 1n, 2n, 3n, 4n, 5n, 17n, 128n, 4096n, 65536n]) {
    assert.equal(old.loop(n), literalSum(n));
    assert.equal(packed.loop(n), literalSum(n));
    assert.equal(now.loop(n), literalSum(n));
    total += n;
    assert.equal(old.allocCount.value, total);
    assert.equal(old.freeCount.value, total);
    assert.equal(packed.allocCount.value, 0n);
    assert.equal(packed.freeCount.value, 0n);
  }
  assert.deepEqual(Buffer.from(packed.memory.buffer), initial);
  assert.equal(packed.helper(2n), 255n);
  assert.equal(packed.allocCount.value, 1n);
  assert.equal(packed.freeCount.value, 1n);
  console.log('Literals.loop', original.length, '->', intermediate.length, '->', closed.length,
    'bytes. Allocation/release pairs:', total.toString(), '-> 0. Closed loop has no memory.');
}
