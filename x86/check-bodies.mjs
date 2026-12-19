import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

// Compare actual bytes in each module's .text with the separately tested
// System V function. Its RET is replaced by the module result/exit code.
const root = process.argv[2];
for (const [mod, name] of [['poly', 'poly'], ['calls', 'sq'], ['calls', 'sumSq'], ['select', 'clamp']]) {
  const elf = readFileSync(join(root, 'general', mod + '.o'));
  const fn = readFileSync(join(root, name + '.bin'));
  assert.equal(fn.at(-1), 0xc3);
  assert(fn.length > 1);
  const shdr = Number(elf.readBigUInt64LE(40)) + elf.readUInt16LE(58);
  const start = Number(elf.readBigUInt64LE(shdr + 24));
  const size = Number(elf.readBigUInt64LE(shdr + 32));
  assert(elf.subarray(start, start + size).includes(fn.subarray(0, -1)), name);
}
console.log('all four proved register bodies found in the module text sections');
