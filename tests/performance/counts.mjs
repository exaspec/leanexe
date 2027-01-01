// Measure one call in a fresh instance.  The counters exist only in the in-memory copy.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync, statSync } from 'node:fs';
import { checkArray } from '../memory/array.mjs';

const grouped = process.argv[2] === '--group-locals';
const sample = new Map([['--levels', 'levels'], ['--extra', 'extra']]).get(process.argv[2]);
const numerical = process.argv.length === 3 && process.argv[2] === '--numerical';
const levels = numerical ? ['reference', 'shared', 'reuse'] : process.argv.slice(grouped || sample ? 3 : 2);
if (!numerical && (!levels.length || !levels.every(l => /^O([0123s]|runtime)$/.test(l)) || new Set(levels).size !== levels.length))
  throw Error('expected distinct levels from O0 O1 O2 O3 Os Oruntime');
const tool = (args, input) => execFileSync('wasm-tools', args, {input});
assert.equal(tool(['--version']).toString().split(/\s+/)[1], readFileSync('.wasm-tools-version', 'utf8').trim());

function info(bytes) {
  return {bytes: bytes.length, sha256: createHash('sha256').update(bytes).digest('hex')};
}
function files(level, name, entry) {
  if (numerical) {
    assert.equal(name, 'gpt32');
    const dir = 'build/performance/numerical/';
    const proof = JSON.parse(readFileSync(dir + (level === 'reuse' ? 'reuse.json' : 'checked.json')));
    const path = {reference: 'build/optimized/O3/gpt32', shared: dir + name, reuse: dir + 'reuse'}[level];
    const bytes = readFileSync(path + '.wasm');
    assert.equal(info(bytes).sha256, proof.sha256[level + '.wasm']);
    return [bytes];
  }
  const before = info(readFileSync('build/verified/' + name + '.wasm'));
  let proof;
  const dirs = grouped ? ['optimized', 'grouped'] : ['optimized'];
  return dirs.map(dir => {
    const path = 'build/' + dir + '/' + level + '/' + name;
    const {after, locals, ...receipt} = JSON.parse(readFileSync(path + '.proofs.json'));
    assert.equal(receipt.name, name);
    assert.equal(receipt.level, level);
    assert.deepEqual(receipt.before, before);
    assert.equal(locals, dir === 'grouped' ? 'grouped' : undefined);
    assert(['file', 'equivalent', 'implements', entry + '.trapFree'].every(p => receipt.proofs.includes(p)));
    if (proof) assert.deepEqual(receipt, proof);
    proof = receipt;
    const bytes = readFileSync(path + '.wasm');
    assert.deepEqual(info(bytes), after);
    return bytes;
  });
}

// In the word-array allocator the capacity at ptr - 32 excludes the 48-byte header.
const block = 'i64.const 32 i64.sub i32.wrap_i64 i64.load align=1 i64.const 48 i64.add';
const allocated = `
    global.set $ptr
    global.get $requested local.get 0 i64.add global.set $requested
    global.get $live global.get $ptr ${block} i64.add global.set $live
    global.get $live global.get $peak i64.gt_u
    if global.get $live global.set $peak end
    global.get $ptr`;
const released = `
    local.get 0 i64.eqz
    if
    else
      global.get $live local.get 0 ${block} i64.sub global.set $live
      global.get $frees i64.const 1 i64.add global.set $frees
    end`;

function instrument(wat) {
  assert(wat.includes('(export "alloc" (func 0))') && wat.includes('(export "release" (func 1))'));
  assert(wat.includes('(global (;0;) (mut i64) i64.const 4096)'));
  const ops = new Set();
  let functions = 0;
  const code = wat.replace(/^  \(func \(;(\d+);\)[\s\S]*?\n  \)$/gm, (body, index) => {
    assert.equal(Number(index), functions++);
    if (index === '0') {
      assert(!/\breturn\b|local\.(set|tee) 0\b/.test(body));
      return body.slice(0, -4) + allocated + '\n  )';
    }
    if (index === '1') {
      assert(body.includes('    (local '));
      return body.replace(/^    \(local [^\n]*/m, line => line + released);
    }
    return body.split('\n').map((line, i, lines) => {
      if (i === 0 || i === lines.length - 1 || line.startsWith('    (local ')) return line;
      const match = line.match(/^ +([a-z0-9._]+)(?: |$)/);
      assert(match, line);
      let op = match[1];
      if (op === 'end' || op === 'else') return line;
      if (op === 'call') op += '.' + line.match(/^ +call (\d+)$/)[1];
      ops.add(op);
      return `    global.get $${op} i64.const 1 i64.add global.set $${op}\n${line}`;
    }).join('\n');
  });
  assert.equal(functions, wat.match(/^  \(func /gm).length);
  const globals = ['ptr', 'requested', 'live', 'peak', 'frees', ...ops].map(k =>
    `  (global $${k} (export "count.${k}") (mut i64) (i64.const 0))`);
  globals.push('  (export "count.top" (global 0))');
  const input = code.replace('  (export ', globals.join('\n') + '\n  (export ');
  return {module: new WebAssembly.Module(tool(['parse', '-'], input)), ops};
}

function place(x, arg) {
  const [kind, value] = arg.split(':');
  if (kind === 'i64') return BigInt(value);
  if (kind === 'f32') return new Float32Array(Uint32Array.of(Number(value)).buffer)[0];
  assert.equal(kind, 'file-u64');
  assert.match(value, /^build\/performance\/inputs\/[\w-]+\.bin$/);
  const words = readFileSync(value);
  const ptr = x.alloc(BigInt(words.length + 8));
  const memory = Buffer.from(x.memory.buffer);
  memory.writeBigUInt64LE(BigInt(words.length / 8), Number(ptr));
  assert.equal(words.copy(memory, Number(ptr) + 8), words.length);
  return ptr;
}

function run({module, ops}, name, args, kind, expected) {
  const x = new WebAssembly.Instance(module).exports;
  const count = k => Number(x['count.' + k].value);
  const params = args.map(arg => place(x, arg));
  const reuse = numerical && (name === 'normInto32' || name === 'linearInto32');
  if (reuse) {
    const ptr = x.alloc(BigInt(expected.length * 8 + 8));
    Buffer.from(x.memory.buffer).writeBigUInt64LE(BigInt(expected.length), Number(ptr));
    params.push(ptr);
  }
  const inputs = Number(x.allocCount.value);
  const inputBytes = ops && count('live');
  if (ops) assert.equal(count('top'), 4096 + inputBytes);
  const result = x[name](...params);
  if (kind === 'i64') assert.equal(BigInt.asUintN(64, result), expected);
  else if (kind === 'list:i64,i64,i64') {
    assert.equal(expected.length, 3);
    assert.deepEqual(result.map(v => BigInt.asUintN(64, v)), expected);
  } else {
    assert.equal(kind, 'array-u64');
    checkArray(x, result, expected);
  }
  const memory = Buffer.from(x.memory.buffer);
  const allocations = Number(x.allocCount.value), frees = Number(x.freeCount.value);
  const state = {result, allocations, frees, memory: info(memory)};
  if (!ops) return state;
  const counts = Object.fromEntries([...ops].map(k => [k, count(k)]));
  assert.equal(counts['call.0'] ?? 0, allocations - inputs);
  assert.equal(counts['call.1'] ?? 0, frees);
  assert.equal(count('frees'), frees);
  const live = count('live'), peak = count('peak'), heap = count('top') - 4096;
  const output = kind === 'array-u64' ? Number(memory.readBigUInt64LE(Number(result) - 32)) + 48 : 0;
  if (reuse) assert.equal(result, params.at(-1));
  assert.equal(live, inputBytes + (reuse ? 0 : output));
  assert(live <= peak && peak <= heap && count('top') <= memory.length);
  const stats = {allocations, frees, requested: count('requested'), inputBytes, peak, live,
    heap, growth: heap - inputBytes, pages: memory.length / 65536};
  return {state, stats, counts};
}

const cases = readFileSync(`build/performance/${sample ?? 'cases'}.txt`, 'utf8').trimEnd().split('\n');
const rows = [], columns = new Set();
for (const level of levels) {
  for (const line of cases) {
    const [mod, entry, kind, raw, answer] = line.split('|');
    if (numerical && mod !== 'gpt32') continue;
    const name = level === 'reuse' ? {layerNorm32: 'normInto32', linear32: 'linearInto32'}[entry] : entry;
    const args = raw.split(' ');
    const expected = kind === 'i64' ? BigInt(answer) :
      kind === 'array-u64' ? answer.slice(1, -1).split(', ').map(BigInt) : answer.split(' ').map(BigInt);
    const n = args[0].startsWith('i64:') ? Number(args[0].slice(4)) : statSync(args[0].split(':')[1]).size / 8;
    const variants = files(level, mod, name);
    const wat = tool(['print', '-'], variants[0]);
    if (grouped) assert(wat.equals(tool(['print', '-'], variants[1])));
    const {state, stats, counts} = run(instrument(wat.toString()), name, args, kind, expected);
    for (const bytes of variants)
      assert.deepEqual(run({module: new WebAssembly.Module(bytes)}, name, args, kind, expected), state);
    const row = {level, module: mod, name, n, ...stats, ...counts};
    for (const key of Object.keys(row)) columns.add(key);
    rows.push(row);
  }
}
console.log([...columns].join(','));
for (const row of rows) console.log([...columns].map(k => row[k] ?? 0).join(','));
