// Hand-assembled Wasm fixtures for environments without Lake. These test
// extraction and the arithmetic oracles independently of the Lean compiler.
import assert from 'node:assert/strict';
import { closeWasm } from '../../tools/close-wasm.mjs';
import { checkArtifact, checkLayout } from './closed.mjs';

const u = n => n < 128 ? [n] : [128 | (n & 127), ...u(n >>> 7)];
const s = n => n < 64 ? [n] : [128 | (n & 127), ...s(n >>> 7)];
const sized = xs => [...u(xs.length), ...xs];
const section = (id, contents) => [id, ...sized(contents.flat(Infinity))];
const decl = (name, kind, i) => [sized([...Buffer.from(name)]), kind, i];
const get = i => [0x20, i], set = i => [0x21, i], c = n => [0x42, s(n)];
const repeat = (guard, ...body) =>
  [2, 64, 3, 64, guard, 13, 1, body, 12, 0, 11, 11];

function fixture(name, arity, locals, ...code) {
  const body = [locals ? [1, ...u(locals), 0x7e] : [0], code, 11].flat(Infinity);
  // Two unrelated functions precede the selected entry, with a memory
  // and mutable global that must also disappear from the output.
  return Buffer.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    section(1, [3, 0x60, 1, 126, 1, 126, 0x60, 1, 126, 0,
      0x60, arity, Array(arity).fill(126), 1, 126]),
    section(2, [0]), section(3, [3, 0, 1, 2]), section(5, [1, 0, 1]),
    section(6, [1, 126, 1, c(0), 11]),
    section(7, [2, decl('memory', 2, 0), decl(name, 0, 2)]),
    section(10, [3, sized([0, 32, 0, 11]), sized([0, 11]), sized(body)]),
  ].flat(Infinity));
}

const inputs = {
  ceilSqrt: fixture('ceilSqrt', 1, 3, c(65536), set(2),
    repeat([get(1), get(2), 0x5a],
      get(1), get(2), 0x7c, c(2), 0x80, set(3),
      get(3), get(3), 0x7e, get(0), 0x54, 4, 64,
      get(3), c(1), 0x7c, set(1), 5, get(3), set(2), 11), get(1)),
  gcd: fixture('gcd', 2, 1,
    repeat([get(1), 0x50], get(0), get(1), 0x82, set(2),
      get(1), set(0), get(2), set(1)), get(0)),
  fib: fixture('fib', 1, 3, c(1), set(2),
    repeat([get(0), 0x50], get(1), get(2), 0x7c, set(3),
      get(2), set(1), get(3), set(2), get(0), c(1), 0x7d, set(0)), get(1)),
  loop: fixture('loop', 1, 3,
    repeat([get(1), get(0), 0x5a], get(1), c(3), 0x82, set(3),
      get(2), get(3), 0x50, 4, 126, c(65), 5, get(3), c(1), 0x51, 4, 126,
      c(0), 5, c(255), 11, 11, 0x7c, set(2), get(1), c(1), 0x7c, set(1)), get(2)),
};
for (const [name, source] of Object.entries(inputs))
  checkArtifact(name, source, closeWasm(source, name));

const single = (...code) => closeWasm(fixture('test', 1, 0, ...code), 'test');
assert.throws(() => single(get(0), 0x10, 0), /unsupported opcode 0x10/);
for (const op of [[0x23, 0], [0x41, 0, 0x29, 3, 0], [0x41, 0, 0x40, 0]]) {
  // The else arm is dead, and still needs to be checked.
  assert.throws(() => single(c(0), 0x50, 4, 64, 5, op, 0x1a, 11, get(0)), /unsupported opcode/);
}
assert.throws(() => closeWasm(inputs.gcd.subarray(0, -1), 'gcd'), /invalid Wasm/);
assert.throws(() => closeWasm(inputs.fib, 'absent'), /missing function/);
const closed = closeWasm(inputs.fib, 'fib');
const memory = closed.indexOf(Buffer.of(5, 1, 0));
assert(memory > 0);
const hidden = Buffer.concat([closed.subarray(0, memory), Buffer.of(5, 3, 1, 0, 1),
  closed.subarray(memory + 3)]);
assert(WebAssembly.validate(hidden));
assert.throws(() => checkLayout(hidden), /section 5 count/);
const changed = Buffer.from(closed);
changed[changed.lastIndexOf(0x7c)] = 0x7d; // same types, different arithmetic
assert.throws(() => checkArtifact('fib', inputs.fib, changed), /binary differs/);
assert.doesNotThrow(() => single(c(0x10))); // immediate, not a call
console.log('Standalone Wasm fixtures and rejection tests passed.');
