// Test raw bits against WebAssembly independently of the Talos edge cases.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';

const root = process.argv[2];
const {instance} = await WebAssembly.instantiate(readFileSync(join(root, 'scalar-reference.wasm')));
const word = x => BigInt.asUintN(64, x);
let seed = 0x12748be9c321n;
function next() {
  seed ^= word(seed << 13n);
  seed ^= seed >> 7n;
  seed ^= word(seed << 17n);
  return seed;
}

// WebAssembly permits different NaN payloads for arithmetic. Talos chooses
// positive canonical NaNs. Abs and reinterpret must preserve payload bits.
function expected(op, bits) {
  const m = /^f(32|64)(Add|Sub|Mul|Div|Sqrt|Nearest|DemoteF64|PromoteF32)$/.exec(op);
  if (!m) return bits;
  if (m[1] === '32')
    return (bits & 0x7fffffffn) > 0x7f800000n ? 0x7fc00000n : bits;
  return (bits & 0x7fffffffffffffffn) > 0x7ff0000000000000n ? 0x7ff8000000000000n : bits;
}

const lines = [];
const ops = Object.entries(instance.exports);
assert.equal(ops.length, 61);
for (const [label, fn] of ops) {
  const [name, instr] = label.split(':');
  const op = instr.split('.').at(-1);
  for (let i = 0; i < 2048; i++) {
    let a = next(), b = next();
    // Mix unrestricted bits with subnormals, signaling and quiet NaNs,
    // small divisors, masked shifts and values near powers of two.
    switch (i % 16) {
      case 0: b = 0n; break;
      case 1: b &= 127n; break;
      case 2: b = a; break;
      case 3: a &= 0x800fffffffffffffn; break;
      case 4: a |= 0x7ff000007f800000n; break;
      case 5: a &= 0x807fffffn; break;
      case 6: a = (1n << BigInt(i >> 5)) + (a & 3n) - 1n; break;
    }
    let status = 0, bits = 0n;
    try {
      bits = expected(op, word(fn(a, b)));
    } catch (err) {
      if (!(err instanceof WebAssembly.RuntimeError) ||
          (op !== 'divUI64' && op !== 'remUI64') || b !== 0n) throw err;
      status = 3;
    }
    lines.push([name, a, b, status, bits, instr].join(' '));
  }
}
const r = spawnSync(join(root, 'scalar'), ['V8'], {
  input: lines.join('\n') + '\n', encoding: 'utf8', timeout: 60000,
});
if (r.error) throw r.error;
assert.equal(r.status, 0, r.stderr + r.stdout);
assert.ok(r.stdout.startsWith(lines.length + ' scalar cases '), r.stdout);
process.stdout.write(r.stdout);
