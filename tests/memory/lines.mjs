// Run the two pure cores with owned output and a borrowed input. Compare
// both versions with decimal strings, independently of the Lean witnesses.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const dir = process.argv[2];
const max = (1n << 64n) - 1n;
const load = name => {
  const bytes = readFileSync(join(dir, name + '.wasm'));
  const module = new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  return { bytes, x: new WebAssembly.Instance(module).exports };
};
const word = (x, ptr, i) => new DataView(x.memory.buffer).getBigUint64(Number(ptr) + 8 * i, true);
function array(x, values) {
  const ptr = x.alloc(8n * BigInt(1 + values.length));
  const view = new DataView(x.memory.buffer);
  [BigInt(values.length), ...values].forEach((v, i) =>
    view.setBigUint64(Number(ptr) + 8 * i, v, true));
  return ptr;
}
function checkArray(x, ptr, values) {
  assert.equal(word(x, ptr, 0), BigInt(values.length));
  values.forEach((v, i) => assert.equal(word(x, ptr, i + 1), v));
}
function render(x, values, expected, direct, ptr = array(x, values)) {
  const a = x.allocCount.value, f = x.freeCount.value;
  const [root, size] = x.render(ptr);
  const allocations = x.allocCount.value - a, frees = x.freeCount.value - f;
  assert.equal(size, BigInt(expected.length));
  assert.equal(Buffer.from(x.memory.buffer, Number(root), Number(size)).toString('latin1'), expected);
  checkArray(x, ptr, values);
  if (direct) {
    assert.equal(allocations, size === 0n ? 0n : 1n);
    assert.equal(frees, 0n);
  }
  assert.equal(allocations - frees, size === 0n ? 0n : 1n);
  if (size) x.release(root);
  x.release(ptr);
  assert.equal(x.allocCount.value, x.freeCount.value);
  return allocations;
}

// Exercise the public computation feeding the optimized renderer as well
// as standalone calls. Keep this workload separate from the counters below.
function pipeline(x, histogram, direct) {
  const draws = Array.from({ length: 4096 }, (_, i) => (BigInt(i) * 1777n) & max);
  if (histogram) {
    const counts = Array(10).fill(0n);
    for (const v of draws) counts[Number(v % 10n)]++;
    const input = array(x, draws);
    const result = x.histogram(input);
    checkArray(x, input, draws);
    x.release(input);
    render(x, counts, counts.join('\n') + '\n', direct, result);
  } else {
    const picks = draws.map(v => x.pick(10n, v)).filter(v => v !== 0n);
    const expected = draws.filter(v => v >= 6n).map(v => v % 10n + 1n);
    assert.deepEqual(picks, expected);
    render(x, picks, expected.join('\n') + '\n', direct);
  }
}

// The old exported word helper must still accept an array, even though
// the writer at its previous index now takes a byte buffer.
function checkWriter(x, histogram) {
  const digits = [...String(max), '\n'].map(c => BigInt(c.charCodeAt(0)));
  const prefix = [17n, 99n];
  const ptr = array(x, histogram ? prefix : [...prefix, ...digits.map(() => 0n)]);
  const result = histogram ? x.appendLine(ptr, max) : x.putLine(ptr, 2n, max);
  checkArray(x, result, [...prefix, ...digits]);
  x.release(result);
  assert.equal(x.allocCount.value, x.freeCount.value);
}

// The other caller of Choice's shared writer takes a moved output,
// borrowed little-endian draws and a limit on the number of accepted words.
function checkPicks(x) {
  const draws = [0n, 6n, 9n, max, 10n];
  const input = x.alloc(40n);
  for (const size of [4n, 24n]) {
    const out = x.alloc(size);
    const view = new DataView(x.memory.buffer);
    draws.forEach((v, i) => view.setBigUint64(Number(input) + 8 * i, v, true));
    const bytes = Buffer.from(x.memory.buffer, Number(out), Number(size));
    bytes.fill(46);
    const a = x.allocCount.value, f = x.freeCount.value;
    const result = x.putPicks(out, size, 10n, input, 40n, 3n);
    assert.deepEqual(result, [out, size, 7n, 3n]);
    assert.equal(bytes.toString('latin1'), '7\n10\n6\n'.padEnd(Number(size), '.').slice(0, Number(size)));
    draws.forEach((v, i) => assert.equal(word(x, input, i), v));
    assert.equal(x.allocCount.value, a);
    assert.equal(x.freeCount.value, f);
    x.release(out);
  }
  x.release(input);
  assert.equal(x.allocCount.value, x.freeCount.value);
}

for (const profile of ['histogram', 'choice']) {
  const histogram = profile === 'histogram';
  const old = load(profile + '-source'), fast = load(profile);
  assert.deepEqual(Object.keys(old.x).sort(), Object.keys(fast.x).sort());
  for (const name of Object.keys(old.x))
    if (typeof old.x[name] === 'function') assert.equal(old.x[name].length, fast.x[name].length);
  checkWriter(old.x, histogram);
  checkWriter(fast.x, histogram);
  if (!histogram) {
    checkPicks(old.x);
    checkPicks(fast.x);
  }
  pipeline(old.x, histogram, false);
  pipeline(fast.x, histogram, true);
  const cases = [[], [0n], [max], [0n, 9n, 10n, 99n, 100n, 1n << 32n, 1n << 63n, max],
    Array(10).fill(max), Array.from({ length: 11 }, (_, i) => BigInt(i))];
  let seed = 42n;
  function next() {
    seed = (seed * 6364136223846793005n + 1442695040888963407n) & max;
    return seed;
  }
  for (let n = 0; n < 64; ++n) cases.push(Array.from({ length: n }, next));
  if (!histogram) cases.push(Array.from({ length: 8192 }, next));
  let before = 0n, after = 0n;
  for (const values of cases) {
    const lines = histogram ? Array.from({ length: 10 }, (_, i) => values[i] ?? 0n) : values;
    const expected = lines.map(v => v + '\n').join('');
    before += render(old.x, values, expected, false);
    after += render(fast.x, values, expected, true);
  }
  assert(before > after);
  console.log(profile, cases.length, 'renders, allocations', String(before), '->', String(after),
    'module bytes', old.bytes.length, '->', fast.bytes.length);
  if (!histogram) {
    const pages = x => x.memory.buffer.byteLength / 65536;
    assert(pages(fast.x) < pages(old.x));
    console.log('Choice memory after the workload (Wasm pages)', pages(old.x), '->', pages(fast.x));
  }
}
