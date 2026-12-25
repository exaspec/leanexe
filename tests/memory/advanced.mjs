// Check the instructions removed at each stage and execute the changed hot paths.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { array, checkArray } from './array.mjs';

const root = process.argv[2];
const path = (stage, demo) => join(root, 'mem-' + stage, demo + '.wasm');
const file = (stage, demo) => readFileSync(path(stage, demo));
const wat = (stage, demo) => execFileSync('wasm-tools', ['print', path(stage, demo)], {encoding: 'utf8'});
const stages = ['opt', 'bounds', 'loops', 'ranges', 'advanced', 'alias', 'smallest'];
const u64 = n => BigInt.asUintN(64, n);
const max = u64(-1n);

function fn(text, id) {
  const body = text.split('  (func (;' + id + ';)')[1];
  assert(body, 'missing function ' + id);
  return body.split('\n  )')[0];
}
function occurrences(text, re) {
  return [...text.matchAll(re)].length;
}
function checkReads(demo, before, after) {
  const heights = demo === 'drone';
  const id = heights ? 14 : 7;
  const loads = text => occurrences(fn(text, id), /i64\.load\b/g);
  assert.equal(loads(before), 3);
  assert.equal(loads(after), 2);
  assert.match(fn(before, id), /i64\.lt_u/);
  assert.doesNotMatch(fn(after, id), /i64\.lt_u/);
  assert.match(fn(after, id), /i64\.ge_u\s+br_if/);

  for (const stage of ['loops', 'ranges', 'advanced', 'alias']) {
    const x = new WebAssembly.Instance(new WebAssembly.Module(file(stage, demo))).exports;
    const read = heights ? x.validHeights : x.textSize;
    const many = Array.from({length: 2048}, (_, i) => 999999n + BigInt(i & 1));
    for (const values of [[], [0n], [1000000n], [1000001n], [max, 1n, 10n], many, [...many, max]]) {
      const addr = array(x, values);
      const expected = heights ? BigInt(values.every(n => n <= 1000000n))
        : BigInt(values.reduce((n, v) => n + v.toString().length + 1, 0));
      assert.equal(read(addr), expected);
      checkArray(x, addr, values);
      x.release(addr);
      assert.equal(x.allocCount.value, x.freeCount.value);
    }
    // Out-of-bounds header, valid empty header, then a missing element.
    const end = x.memory.buffer.byteLength;
    const view = new DataView(x.memory.buffer);
    assert.throws(() => read(BigInt(end - 7)), WebAssembly.RuntimeError);
    view.setBigUint64(end - 8, 0n, true);
    assert.equal(read(BigInt(end - 8)), heights ? 1n : 0n);
    view.setBigUint64(end - 8, 1n, true);
    assert.throws(() => read(BigInt(end - 8)), WebAssembly.RuntimeError);
  }
}
function parser(x, histogram, data, index) {
  const ptr = x.alloc(BigInt(Math.max(data.length, 1)));
  const input = new Uint8Array(x.memory.buffer, Number(ptr), data.length);
  input.set(data);
  const len = BigInt(data.length);
  const result = histogram ? x.parseN(ptr, len) : x.parseArg(ptr, len, BigInt(index));
  assert.deepEqual(Buffer.from(input), data);
  x.release(ptr);
  assert.equal(x.allocCount.value, x.freeCount.value);
  return u64(result);
}

for (const demo of ['choice', 'histogram', 'drone']) {
  const sizes = stages.map(s => file(s, demo).length);
  console.log(demo, 'local / bounds / loops / ranges / advanced / alias / smallest', sizes);
  assert.equal(sizes.at(-1), Math.min(...sizes));
  assert.deepEqual(file('smallest', demo), file(demo === 'histogram' ? 'ranges' : 'alias', demo));
  const [base, bounds, loops, ranges, final] = stages.slice(0, -1).map(s => wat(s, demo));
  assert(file('ranges', demo).length < file('loops', demo).length);
  const masked = /i64\.and\s+i64\.const 0\s+i64\.ne/g;
  assert.equal(occurrences(fn(loops, 1), masked), 2);
  assert.equal(occurrences(fn(ranges, 1), masked), 0);
  if (demo === 'histogram') {
    // The range-only stage cannot rule out mutation through countWord.
    assert.match(fn(ranges, 5), /i64\.load[^\n]*\n\s+i64\.lt_u/);
    assert.equal(fn(loops, 5), fn(ranges, 5));
  } else {
    checkReads(demo, loops, ranges);
  }
  const guards = s => occurrences(s, /i64\.ge_u\s+if[^\n]*\n\s+unreachable/g);
  assert.equal(guards(base) - guards(bounds), {choice: 0, histogram: 1, drone: 2}[demo]);

  if (demo === 'drone') {
    for (const [id, count] of [[6, 1], [7, 2]]) {
      const guards = /local\.get \d+\s+i64\.eqz\s+if/g;
      assert.equal(occurrences(fn(loops, id), guards), count);
      assert.equal(occurrences(fn(ranges, id), guards), 0);
      assert.match(fn(ranges, id), /i64\.div_u/);
    }
    assert.equal(occurrences(ranges, /\bcall [34]\n/g), 6);
    assert.equal(occurrences(loops, /\bcall [34]\n/g), 6);
    assert.equal(occurrences(final, /\bcall [34]\n/g), 1);
    assert.equal(occurrences(fn(final, 10), /\bcall [34]\n/g), 0);
    assert.equal(occurrences(fn(final, 17), /\bcall 4\n/g), 0);
    continue;
  }

  const histogram = demo === 'histogram';
  assert.equal(occurrences(fn(base, 3), /i64\.lt_u/g) - occurrences(fn(bounds, 3), /i64\.lt_u/g), 1);
  assert.match(fn(bounds, 3), /i32\.load8_u/);
  const digit = histogram ? 7 : 6;
  const oldLoop = fn(bounds, digit).split('loop ;;')[1].split('br 0')[0];
  const newLoop = fn(loops, digit).split('loop ;;')[1].split('br 0')[0];
  assert.match(oldLoop, /i64\.const 10/);
  assert.match(fn(loops, digit).split('loop ;;')[0], /i64\.const 10/);
  assert.doesNotMatch(newLoop, /i64\.const 10|i64\.eqz/);
  assert.match(newLoop, /i64\.div_u/);

  let checks = 0;
  for (const stage of stages.slice(0, -1)) {
    const x = new WebAssembly.Instance(new WebAssembly.Module(file(stage, demo))).exports;
    for (const field of ['', '0', '0009', '42', '1.5', '-1', String(max), String(max + 1n),
      '7'.repeat(8192), '\xff', '12x']) {
      for (const suffix of ['', '\0', '\0extra\0']) {
        const data = Buffer.from('app\0' + field + suffix, 'latin1');
        const parsed = /^[0-9]+$/.test(field) ? BigInt(field) : 0n;
        const expected = suffix && parsed <= max ? parsed : 0n;
        assert.equal(parser(x, histogram, data, 1), expected);
        checks++;
      }
    }
    assert.equal(parser(x, histogram, Buffer.alloc(0), 1), 0n);
    // A nonempty input past the end still traps at the Wasm memory operation.
    const end = BigInt(x.memory.buffer.byteLength);
    const read = len => histogram ? x.parseN(end, len) : x.parseArg(end, len, 1n);
    assert.equal(read(0n), 0n);
    assert.throws(() => read(1n), WebAssembly.RuntimeError);
    for (const v of [0n, 1n, 9n, 10n, 101n, 1n << 63n, max]) {
      for (let i = 0n; i <= 24n; i++) {
        assert.equal(x.digitByte(v, i), 48n + (v / 10n ** i) % 10n);
        checks++;
      }
    }
  }
  console.log(demo, checks, 'parser and digit checks plus empty input and trap boundaries');
}
