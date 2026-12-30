import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { checkArray } from '../memory/array.mjs';

const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const tool = (args, input) => execFileSync('wasm-tools', args, {input});
assert.equal(tool(['--version']).toString().split(/\s+/)[1], readFileSync('.wasm-tools-version', 'utf8').trim());

function countSites(base, output) {
  const original = tool(['print', '-'], base).toString().split('\n');
  const edited = tool(['print', '-'], output).toString().split('\n');
  assert(original.includes('  (global (;0;) (mut i64) i64.const 4096)'));
  const sites = [];
  let j = 0;
  for (let i = 0; i < original.length; i++) {
    if (original[i] === edited[j]) {
      j++;
      continue;
    }
    const local = original[i - 1].trim();
    assert.match(local, /^local\.get \d+$/);
    assert.deepEqual(original.slice(i, i + 2).map(s => s.trim()), ['i64.const 3', 'i64.mul']);
    assert.deepEqual(edited.slice(j, j + 4).map(s => s.trim()),
      ['i64.const 1', 'i64.shl', local, 'i64.add']);
    const k = 'site' + sites.length;
    sites.push(k);
    original[i] = `    global.get $${k} i64.const 1 i64.add global.set $${k}\n` + original[i];
    i++;
    j += 4;
  }
  assert.equal(j, edited.length);
  assert(sites.length > 0);
  const globals = sites.map(k => `  (global $${k} (export "${k}") (mut i64) (i64.const 0))`);
  globals.push('  (export "top" (global 0))');
  const wat = original.join('\n').replace('  (export ', globals.join('\n') + '\n  (export ');
  return {module: new WebAssembly.Module(tool(['parse', '-'], wat)), sites};
}

function argument(arg) {
  const [kind, value] = arg.split(':');
  if (kind === 'i64') return () => BigInt(value);
  assert.equal(kind, 'file-u64');
  assert.match(value, /^build\/performance\/inputs\/[\w-]+\.bin$/);
  const data = readFileSync(value);
  assert.equal(data.length % 8, 0);
  return x => {
    const p = x.alloc(BigInt(data.length + 8));
    const memory = Buffer.from(x.memory.buffer);
    memory.writeBigUInt64LE(BigInt(data.length / 8), Number(p));
    assert.equal(data.copy(memory, Number(p) + 8), data.length);
    return p;
  };
}

function run(module, name, args, expected, calls, limit, sites = []) {
  const x = new WebAssembly.Instance(module).exports;
  const counters = () => [Number(x.allocCount.value), Number(x.freeCount.value)];
  const counts = () => sites.map(k => Number(x[k].value));
  const trace = createHash('sha256');
  let first, perCall;
  for (let i = 0; i <= calls; i++) {
    const result = x[name](...args.map(f => f(x)));
    if (Array.isArray(expected)) checkArray(x, result, expected);
    else assert.equal(BigInt.asUintN(64, result), expected);
    if (i === 0) {
      first = counters();
      perCall = counts();
    }
    assert.deepEqual(counts(), perCall.map(n => (i + 1) * n));
    if (sites.length) assert(Number(x.top.value) <= limit && Number(x.top.value) <= x.memory.buffer.byteLength);
    trace.update(JSON.stringify([String(result), ...counters(), x.memory.buffer.byteLength]));
  }
  const memory = Buffer.from(x.memory.buffer);
  const state = {first, total: counters(), pages: memory.length / 65536,
    trace: trace.digest('hex'), memory: sha(memory)};
  if (sites.length) return {state, perCall, top: Number(x.top.value)};
  return state;
}

const records = JSON.parse(readFileSync(0, 'utf8'));
const rows = {};
for (const [key, {base, output, cases}] of Object.entries(records)) {
  const a = readFileSync(base), b = readFileSync(output);
  const original = new WebAssembly.Module(a), candidate = new WebAssembly.Module(b);
  const {module, sites} = countSites(a, b);
  const report = {base: sha(a), output: sha(b), cases: {}};
  for (const [id, {name, args, answer, calls, limit}] of Object.entries(cases)) {
    const expected = answer[0] === '[' ? answer.slice(1, -1).split(', ').map(BigInt) : BigInt(answer);
    const parameters = [name, args.map(argument), expected, calls, limit];
    const row = run(module, ...parameters, sites);
    for (const target of [original, candidate]) assert.deepEqual(run(target, ...parameters), row.state);
    report.cases[id] = row;
  }
  rows[key] = report;
}
console.log(JSON.stringify(rows));
