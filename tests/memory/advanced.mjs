// Check the instructions removed at each stage and execute the changed hot paths.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

const root = process.argv[2];
const path = (stage, demo) => join(root, 'mem-' + stage, demo + '.wasm');
const file = (stage, demo) => readFileSync(path(stage, demo));
const wat = (stage, demo) => execFileSync('wasm-tools', ['print', path(stage, demo)], {encoding: 'utf8'});
const stages = ['opt', 'bounds', 'loops', 'advanced', 'smallest'];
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
  console.log(demo, 'local / bounds / loops / advanced / smallest', sizes);
  assert.equal(sizes[4], Math.min(...sizes));
  assert.deepEqual(file('smallest', demo), file('loops', demo));
  const [base, bounds, loops, final] = stages.slice(0, 4).map(s => wat(s, demo));
  const guards = s => occurrences(s, /i64\.ge_u\s+if[^\n]*\n\s+unreachable/g);
  assert.equal(guards(base) - guards(bounds), {choice: 0, histogram: 1, drone: 2}[demo]);

  if (demo === 'drone') {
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
  for (const stage of stages.slice(0, 4)) {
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
