// Exercise the linked Linux commands via real pipes. Set X86_RUNNER to
// qemu-x86_64 to repeat the same tests under Linux user-mode emulation.
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { once } from 'node:events';
import { closeSync, openSync, readFileSync } from 'node:fs';
import { join } from 'node:path';

const root = process.argv[2];
const runner = process.env.X86_RUNNER;

function executable(name, suffix = '') {
  const path = join(root, name + suffix);
  const elf = readFileSync(path);
  assert.equal(elf.subarray(0, 6).toString('hex'), '7f454c460201', path);
  assert.equal(elf.readUInt16LE(18), 62, path); // EM_X86_64
  assert.ok(WebAssembly.validate(readFileSync(join(root, name + '.wasm'))), name);
  return runner ? [runner, [path]] : [path, []];
}

function check(cmd, label, input, output, status, stdout = 'pipe') {
  const stdin = typeof input === 'number' ? input : 'pipe';
  const r = spawnSync(...cmd, {
    input: stdin === 'pipe' ? input : undefined,
    stdio: [stdin, stdout, 'pipe'], timeout: 30000,
  });
  if (r.error) throw r.error;
  assert.equal(r.status, status, [label, r.status, r.signal, r.stderr].join(' '));
  assert.equal(r.stderr.length, 0, label);
  if (stdout === 'pipe') assert.deepEqual(r.stdout, output, label);
}

// Wait for a complete reply before sending more input. An implementation
// that buffers all output until EOF must fail even if its batch output matches.
async function interactive(cmd, replies) {
  const child = spawn(...cmd, {timeout: 15000, killSignal: 'SIGKILL'});
  const closed = once(child, 'close');
  const errors = [];
  child.stderr.on('data', b => errors.push(b));
  const chunks = child.stdout[Symbol.asyncIterator]();
  async function expect(text) {
    const expected = Buffer.from(text + '\n');
    let got = Buffer.alloc(0);
    while (got.length < expected.length) {
      const {value, done} = await chunks.next();
      assert.ok(!done, 'ended while waiting for ' + text);
      got = Buffer.concat([got, value]);
    }
    assert.deepEqual(got, expected);
  }
  try {
    child.stdin.write('12\n');
    await expect(replies[0]);
    child.stdin.write('-5\n20');
    await expect(replies[1]);
    child.stdin.end();
    await expect(replies[2]);
    assert.ok((await chunks.next()).done);
    assert.deepEqual(await closed, [0, null]);
    assert.equal(Buffer.concat(errors).length, 0);
  } finally {
    if (child.exitCode === null && !child.signalCode) child.kill('SIGKILL');
  }
}

const full = openSync('/dev/full', 'w');
const directory = openSync(root, 'r');
try {
  for (const [name, replies] of [['sum', ['12', '7', '27']], ['sumfp', ['1.2e1', '7e0', '2.7e1']]]) {
    const suffixes = name === 'sum' ? ['', '-short', '-static'] : ['', '-short'];
    const commands = suffixes.map(suffix => [name + suffix, executable(name, suffix)]);
    const dir = join(root, name + '-cases');
    const cases = readFileSync(join(dir, 'cases.tsv'), 'utf8').trim().split('\n');
    assert.ok(cases.length >= (name === 'sum' ? 16 : 29));
    for (const line of cases) {
      const [id, status] = line.split('\t');
      const input = readFileSync(join(dir, id + '.input'));
      const output = readFileSync(join(dir, id + '.expected'));
      for (const [program, cmd] of commands)
        check(cmd, program + '/' + id, input, output, Number(status));
    }
    for (const [program, cmd] of commands) {
      check(cmd, program + '/read-error', directory, Buffer.alloc(0), program === 'sum-static' ? 29 : 31);
      check(cmd, program + '/write-error', '1\n2\n', null, 51, full);
      await interactive(cmd, replies);
      console.log(program + ' passed ' + cases.length + ' cases, read and write errors, and interactive replies');
    }
  }
} finally {
  closeSync(directory);
  closeSync(full);
}

const copy = executable('copy');
const binary = Buffer.alloc(150003);
for (let i = 0; i < binary.length; ++i) binary[i] = i & 255;
check(copy, 'copy/binary', binary, binary, 0);
check(executable('copy', '-short'), 'copy/short', binary, binary, 0);
console.log('copy: binary stream passed with normal and short I/O');
