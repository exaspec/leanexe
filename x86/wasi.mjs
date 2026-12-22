import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync, statSync,
         symlinkSync, unlinkSync, utimesSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const root = process.argv[2];
const runner = process.env.X86_RUNNER;

function run(name, args = [], status = 0, options = {}) {
  const path = join(root, name);
  const proc = spawnSync(runner || path, runner ? [path, ...args] : args,
    { timeout: 15000, maxBuffer: 4000000, ...options });
  if (proc.error) throw proc.error;
  assert.equal(proc.status, status, [name, proc.status, proc.signal, proc.stderr].join(' '));
  if (name === 'signature') assert.match(proc.stderr.toString(), /failed \(status 5\)/);
  else assert.equal(proc.stderr.length, 0, name);
  return proc.stdout;
}

for (const size of [0, 1, 4095, 4096, 4097, 65536, 1000000, 1000001, 3000000]) {
  const input = Buffer.alloc(size);
  for (let i = 0; i < size; i++) input[i] = i * 137;
  let output;
  if (size <= 1000000) output = run('readall', [], 0, {input});
  else {
    // The command stops at the first chunk past the limit. A pipe writer
    // could still be trying to send the remainder when the reader exits.
    const path = join(root, 'oversize.bin');
    writeFileSync(path, input);
    const fd = openSync(path, 'r');
    unlinkSync(path);
    output = run('readall', [], 1, {stdio: [fd, 'pipe', 'pipe']});
    closeSync(fd);
  }
  if (size <= 1000000) assert.equal(output.length, size);
  else assert(output.length > 1000000 && output.length <= 1004096);
  assert(output.equals(input.subarray(0, output.length)));
}
const full = openSync('/dev/full', 'w');
const folder = openSync(root, 'r');
run('readall', [], 51, {input: Buffer.of(255), stdio: ['pipe', full, 'pipe']});
run('readall', [], 31, {stdio: [folder, 'pipe', 'pipe']});
closeSync(full);
closeSync(folder);

function words(b, positions) {
  return positions.map(p => Number(b.readBigUInt64LE(p)));
}
const clock = run('clockrandom');
assert.equal(clock.length, 5072);
assert.deepEqual(words(clock, [0, 16, 32, 40, 64]), [0, 0, 8, 0, 0]);
assert(Math.abs(Number(clock.readBigUInt64LE(8)) / 1e6 - Date.now()) < 60000);
assert(clock.readBigUInt64LE(24) > 0n);
assert(!clock.subarray(48, 64).equals(run('clockrandom').subarray(48, 64)));
assert(clock.subarray(72).filter(x => !x).length < 64);

const args = ['', 'arg 1', 'αβ'];
const cmd = run('args', ['--', ...args]);
const packed = Buffer.from([join(root, 'args'), ...args, ''].join('\0'));
assert(cmd.subarray(0, packed.length).equals(packed));
assert.deepEqual(words(cmd, [packed.length, packed.length+8]), [args.length+1, packed.length]);
assert.equal(cmd.length, packed.length+48);
assert(run('environ').equals(Buffer.alloc(16)));
const env = run('environ', ['--env', 'X=1', '--env', 'Y=']);
assert.deepEqual(words(env, [0, 8]), [2, 7]);
assert.equal(env.subarray(16).toString(), 'X=1\0Y=\0');

const dir = mkdtempSync(join(root, 'grant-'));
try {
  const grant = ['--dir', dir];
  run('files', [], 8);
  assert.equal(run('files', grant).toString(), 'hi.');
  assert.equal(readFileSync(join(dir, 'f')).toString(), 'hi');
  const record = run('prestat', grant);
  assert.deepEqual(words(record, [0, 8, 16, 24, 32, 41]), [0, 0, 1, 37, 0, 0]);
  assert.equal(record[40], 46);
  assert.deepEqual(record.subarray(49), Buffer.of(46, 0));
  run('close', [], 8);
  run('close', grant);
  run('twice', grant, 8);
  run('invalid', grant, 25);
  run('invalid', [], 25);
  writeFileSync(join(dir, 'αβ𐐀'), '');
  run('utf8', grant);
  run('sync', grant, 58);
  run('badflags', grant, 28);
  assert.deepEqual(run('stat', [], 8), Buffer.alloc(64));
  utimesSync(dir, 1000, 2000);
  const st = statSync(dir, {bigint: true});
  const data = run('stat', grant);
  assert.equal(data.length, 64);
  assert.deepEqual(Array.from({length: 7}, (_, i) => data.readBigUInt64LE(i*8)),
    [1n, st.ino, 3n, st.nlink, st.size, st.atimeNs, st.mtimeNs]);
  const birth = data.readBigUInt64LE(56);
  if (birth) assert.equal(birth, st.birthtimeNs);
  utimesSync(dir, new Date(0), new Date(-1000));
  if (statSync(dir).mtimeMs < 0)
    assert.deepEqual(run('stat', grant, 61), Buffer.alloc(64));
  run('escape', grant, 76);
  unlinkSync(join(dir, 'f'));
  symlinkSync('../f', join(dir, 'f'));
  run('files', grant, 32);
} finally {
  rmSync(dir, {recursive: true, force: true});
}
run('fault', [], 21);
run('signature', [], 126);
console.log('WASI streams, clocks, random, args, environment, file access and error paths passed');
