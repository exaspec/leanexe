// An independent byte-level oracle for Pack.before and Pack.after. Test
// programs only. Instantiating a caller-supplied module here is unsafe.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { closeWasm, readExport } from '../../tools/close-wasm.mjs';

const flat = (...xs) => xs.flat(Infinity);
function leb(n, signed = false) {
  n = BigInt(n);
  const byte = Number(n & 127n);
  const rest = n >> 7n;
  if (rest === 0n && (!signed || byte < 64) || rest === -1n && signed && byte >= 64) return [byte];
  return [byte | 128, ...leb(rest, signed)];
}
const sized = xs => [leb(xs.flat(Infinity).length), xs];
const section = (id, ...xs) => [id, sized(xs)];
const named = (name, kind, index) => [sized([...Buffer.from(name)]), kind, index];
const header = [0, 97, 115, 109, 1, 0, 0, 0];
const unary = [0x60, 1, 126, 1, 126];
const get = i => [32, i], set = i => [33, i];
const word = n => [66, leb(BigInt.asIntN(64, BigInt(n)), true)];
const choose = (yes, no) => [4, 126, yes, 5, no, 11];
const repeat = (i, n, body) => [2, 64, 3, 64, get(i), get(n), 0x5a, 13, 1,
  body, get(i), word(1), 0x7c, set(i), 12, 0, 11, 11];
const residue = (n, a, b) => [get(2), word(n), set(b), set(a), get(b), 0x50,
  choose(get(a), [get(a), get(b), 0x82])];

function sum(read, count) {
  // The LeanExe encoder declares locals individually, even of like type.
  const group = (n, type) => Array(n).fill([1, type]);
  return flat(3 * count + 2, group(count, 126), group(count + 1, 124), group(count + 1, 125),
    get(0), set(1), word(0), set(3), word(0), set(2),
    repeat(2, 1, [word(1), 0x50, 13, 1, get(3), read, 0x7c, set(3)]), get(3), 11);
}

function allocating(length) {
  const address = (base, index) => [get(base), get(index), 0x7c, 0xa7];
  const load = (base, index) => [address(base, index), 0x2d, 0, 0];
  const copy = repeat(9, 7, [address(8, 9), load(6, 9), 0x3a, 0, 0]);
  return sum([word(4096), set(6), word(length), set(7), get(7), word(0), 0x51,
    choose(word(0), [get(7), 16, 0, set(8), word(0), set(9), copy, get(8)]),
    get(7), set(5), set(4), residue(length, 6, 7), set(6), get(6), get(5), 0x54,
    choose([load(4, 6), 0xad], word(0)), get(4), 16, 1], 9);
}

// Read the complete loop, verify its exact bytes, then replace its
// materialize/read/release sequence with a packed word from static data.
export function packedOracle(source, length) {
  assert(length >= 1 && length <= 8);
  const { body, type } = readExport(source, 'loop');
  assert.deepEqual(type, Buffer.from(unary));
  assert.deepEqual(body, Buffer.from(allocating(length)), 'unexpected allocating loop');
  const { memory } = new WebAssembly.Instance(new WebAssembly.Module(source)).exports;
  const bytes = new Uint8Array(memory.buffer, 4096, length);
  let literal = 0n;
  for (let i = 0; i < length; i++) literal |= BigInt(bytes[i]) << BigInt(i * 8);
  const after = sum([word(literal), residue(length, 4, 5), word(8), 0x7e, 0x88, word(255), 0x83], 5);
  return Buffer.from(flat(header, section(1, 1, unary), section(2, 0), section(3, 1, 0),
    section(5, 0), section(6, 0), section(7, 1, named('loop', 0, 0)), section(10, 1, sized(after))));
}

function fixture(bytes) {
  // A single scratch slot. Fail on a double allocation, wrong pointer
  // or double release. A separate pair of globals counts the operations.
  const inc = i => [35, i, word(1), 0x7c, 36, i];
  const trapIf = code => [code, 4, 64, 0, 11];
  const alloc = [0, trapIf([35, 0, word(0), 0x52]), word(1), 36, 0, inc(1), word(8192), 11];
  const release = [0, trapIf([35, 0, 0x50]), trapIf([get(0), word(8192), 0x52]),
    word(0), 36, 0, inc(2), 11];
  return Buffer.from(flat(header, section(1, 3, unary, [0x60, 1, 126, 0], unary),
    section(2, 0), section(3, 3, 0, 1, 2), section(5, 1, 0, 1),
    section(6, 3, Array(3).fill([126, 1, word(0), 11])),
    section(7, 4, named('loop', 0, 2), named('memory', 2, 0),
      named('allocCount', 3, 1), named('freeCount', 3, 2)),
    section(10, 3, sized(alloc), sized(release), sized(allocating(bytes.length))),
    section(11, 1, 0, 65, leb(4096, true), 11, sized(bytes))));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const dir = process.argv[2];
  const data = [65, 0, 255, 67, 128, 0, 123, 255];
  for (let length = 1; length <= 8; length++) {
    const source = dir ? readFileSync(join(dir, length + '-source.wasm')) : fixture(data.slice(0, length));
    assert.throws(() => closeWasm(source, 'loop'), /unsupported opcode/);
    const oracle = packedOracle(source, length);
    const packed = dir ? readFileSync(join(dir, length + '.wasm')) : oracle;
    assert.deepEqual(packed, oracle);
    assert.deepEqual(closeWasm(packed, 'loop'), packed);
    const old = new WebAssembly.Instance(new WebAssembly.Module(source)).exports;
    const now = new WebAssembly.Instance(new WebAssembly.Module(packed)).exports;
    let total = 0n, expected = 0n;
    for (let n = 0; n <= 256; n++) {
      assert.equal(old.loop(BigInt(n)), expected);
      assert.equal(now.loop(BigInt(n)), expected);
      total += BigInt(n);
      expected += BigInt(data[n % length]);
    }
    assert.equal(old.allocCount.value, total);
    assert.equal(old.freeCount.value, total);
    assert.deepEqual(Object.keys(now), ['loop']);
    if (length === 3) console.log(dir ? '3-byte compiled loop:' : '3-byte fixture:', total, 'allocation/release pairs eliminated,',
      source.length, '->', packed.length, 'bytes');
  }
  const changed = fixture(data);
  const { body } = readExport(changed, 'loop');
  const release = body.lastIndexOf(Buffer.of(16, 1));
  assert(release > 0);
  body.set([0x1a, 0x01], release); // valid drop and nop instead of release
  assert.throws(() => packedOracle(changed, 8), /unexpected allocating loop/);
  assert.throws(() => packedOracle(fixture([...data, 1]), 9));
  console.log('Packed-word oracle passed for lengths 1 through 8, including the sign bit.');
}
