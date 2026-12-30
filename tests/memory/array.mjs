import assert from 'node:assert/strict';

export const word = (x, ptr, i) => new DataView(x.memory.buffer).getBigUint64(Number(ptr) + 8 * i, true);
export function array(x, values) {
  const ptr = x.alloc(8n * BigInt(1 + values.length));
  const view = new DataView(x.memory.buffer);
  [BigInt(values.length), ...values].forEach((v, i) =>
    view.setBigUint64(Number(ptr) + 8 * i, v, true));
  return ptr;
}
export function checkArray(x, ptr, values) {
  assert.equal(word(x, ptr, 0), BigInt(values.length));
  values.forEach((v, i) => assert.equal(word(x, ptr, i + 1), v));
}
