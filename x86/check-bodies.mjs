import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const u64 = (b, p) => Number(b.readBigUInt64LE(p));
function section(elf, i) {
  const header = u64(elf, 40) + i * elf.readUInt16LE(58);
  const start = u64(elf, header + 24), size = u64(elf, header + 32);
  assert(start + size <= elf.length);
  return elf.subarray(start, start + size);
}

// Read the function descriptors and exports in Object.describe's v2 layout.
// These four example exports are in modules without imports or active data.
function exportedCode(elf, name) {
  const text = section(elf, 1), data = section(elf, 2);
  assert.equal(u64(data, 0), 2);
  assert.equal(u64(data, 32), 0);
  assert.equal(u64(data, 40), 0);
  const count = u64(data, 48), exports = u64(data, 56);
  const entries = [];
  let p = 64 + 8 * u64(data, 24);
  for (let i = 0; i < count; i++) {
    const offset = u64(data, p), params = u64(data, p+8), results = u64(data, p+16);
    assert(offset < text.length && (!i || entries[i-1].offset < offset));
    entries.push({offset, params, results});
    p += 24 + 8 * Math.ceil((params + results) / 8);
  }
  for (let i = 0; i < exports; i++) {
    const index = u64(data, p), kind = u64(data, p+8), size = u64(data, p+32);
    p += 40;
    if (kind === 0 && data.subarray(p, p+size).equals(Buffer.from(name))) {
      const {offset, params, results} = entries[index];
      assert(params >= 1 && params <= 3 && results === 1, name);
      return {code: text.subarray(offset, entries[index+1]?.offset ?? text.length), params};
    }
    p += 8 * Math.ceil(size / 8);
  }
  assert.fail('missing function export ' + name);
}

// Check the exact sequence between the parameter loads and the result
// store. A copy in another function (e.g. sq inlined in sumSq) cannot count.
const loads = ['488b3c24', '488b742408', '488b542410'];
const root = process.argv[2];
for (const [mod, name] of [['poly', 'poly'], ['calls', 'sq'], ['calls', 'sumSq'], ['select', 'clamp']]) {
  const elf = readFileSync(join(root, 'general', mod + '.o'));
  const fn = readFileSync(join(root, name + '.bin'));
  assert.equal(fn.at(-1), 0xc3);
  assert(fn.length > 1);
  const {code, params} = exportedCode(elf, name);
  const expected = Buffer.concat([Buffer.from(loads.slice(0, params).join(''), 'hex'),
    fn.subarray(0, -1), Buffer.from('48898424', 'hex')]);
  assert(code.includes(expected), 'wrong register body in export ' + name);
}
console.log('all four proved register bodies matched their own module exports');
