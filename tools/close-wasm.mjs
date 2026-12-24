// Independent byte-level implementation of Verified.Memory.leaf. It is used
// as an oracle for the file tests and can run without Lean. Never instantiate
// the input. Only numeric types and instructions with no module dependency.
import { readFileSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

function check(condition, why) {
  if (!condition) throw new Error(why);
}

class Reader {
  constructor(bytes) { this.bytes = bytes; this.pos = 0; }
  take(n) {
    const p = this.pos;
    check(n <= this.bytes.length - p, 'truncated section');
    this.pos += n;
    return this.bytes.subarray(p, p + n);
  }
  byte() { return this.take(1)[0]; }
  u32() {
    let n = 0;
    for (let shift = 0; shift < 35; shift += 7) {
      const b = this.byte();
      n += (b & 127) * 2 ** shift;
      if (b < 128 && n <= 0xffffffff) return n;
    }
    throw new Error('invalid u32');
  }
  item() { return this.take(this.u32()); }
  done() { check(this.pos === this.bytes.length, 'trailing bytes'); }
  vector(visit) {
    const n = this.u32();
    for (let i = 0; i < n; i++) visit(i);
    this.done();
  }
}

const header = Buffer.from('0061736d01000000', 'hex');
function u32(n) {
  const out = [];
  do {
    const b = n % 128;
    n = Math.floor(n / 128);
    out.push(n ? b + 128 : b);
  } while (n);
  return Buffer.from(out);
}

const cat = (...args) => Buffer.concat(args.map(x => Buffer.isBuffer(x) ? x : Buffer.from(x)));
const sized = bytes => cat(u32(bytes.length), bytes);
const section = (id, bytes) => cat([id], sized(bytes));
const numeric = new Set([0x7c, 0x7d, 0x7e, 0x7f]);
const simple = new Set([
  0x00, 0x0f, 0x1a, 0x50, 0x51, 0x52, 0x53, 0x54, 0x57, 0x58, 0x5a,
  0x7c, 0x7d, 0x7e, 0x80, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0xa7, 0xad,
]);

// WebAssembly.validate checks types, nesting and LEB bounds. Decode the
// immediates so a byte inside a constant cannot be mistaken for an opcode.
function checkBody(body) {
  const r = new Reader(body);
  for (let i = r.u32(); i; i--) {
    r.u32();
    check(numeric.has(r.byte()), 'reference local');
  }
  let depth = 0;
  for (;;) {
    const op = r.byte();
    if (op === 0x0b) {
      if (depth === 0) return r.done();
      depth--;
    } else if (op === 0x02 || op === 0x03 || op === 0x04) {
      const type = r.byte();
      check(type === 0x40 || numeric.has(type), 'indexed block type');
      check(++depth < 64, 'nesting limit');
    } else if (op === 0x05 || simple.has(op)) {
      continue;
    } else if (op === 0x0c || op === 0x0d || (op >= 0x20 && op <= 0x22)) {
      r.u32();
    } else if (op === 0x41 || op === 0x42) {
      while (r.byte() & 128) { /* signed constant */ }
    } else {
      throw new Error('unsupported opcode 0x' + op.toString(16) + ' at body byte ' + (r.pos - 1));
    }
  }
}

export function readExport(input, name) {
  check(WebAssembly.validate(input), 'invalid Wasm');
  const r = new Reader(input);
  check(r.take(8).equals(header), 'expected Wasm v1');
  const sections = new Map();
  while (r.pos < input.length) {
    const id = r.byte();
    check([1, 2, 3, 5, 6, 7, 10, 11].includes(id), 'unsupported section ' + id);
    sections.set(id, r.item());
  }
  for (const id of [1, 3, 7, 10]) check(sections.has(id), 'missing section ' + id);
  if (sections.has(2)) check(sections.get(2).equals(Buffer.of(0)), 'imports');
  const exp = new Reader(sections.get(7));
  let entry;
  const label = Buffer.from(name, 'utf8');
  exp.vector(() => {
    const key = exp.item(), kind = exp.byte(), idx = exp.u32();
    if (kind === 0 && key.equals(label)) entry = idx;
  });
  check(entry !== undefined, 'missing function export ' + name);

  let typeIdx, type, body;
  const functions = new Reader(sections.get(3));
  functions.vector(i => {
    const idx = functions.u32();
    if (i === entry) typeIdx = idx;
  });
  const types = new Reader(sections.get(1));
  types.vector(i => {
    const start = types.pos;
    check(types.byte() === 0x60, 'expected function types');
    const params = types.item(), results = types.item();
    check(params.every(t => numeric.has(t)) && results.every(t => numeric.has(t)), 'reference type');
    if (i === typeIdx) type = types.bytes.subarray(start, types.pos);
  });
  const code = new Reader(sections.get(10));
  code.vector(i => {
    const b = code.item();
    if (i === entry) body = b;
  });
  check(type && body, 'missing function declaration');
  return { type, body, label };
}

export function closeWasm(input, name) {
  const { type, body, label } = readExport(input, name);
  checkBody(body);
  // Exactly the empty sections and ordering used by Wasm.Encoding.encode.
  const output = cat(header, section(1, cat([1], type)), section(2, [0]),
    section(3, [1, 0]), section(5, [0]), section(6, [0]),
    section(7, cat([1], sized(label), [0, 0])), section(10, cat([1], sized(body))));
  check(WebAssembly.validate(output), 'invalid extracted function');
  return output;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [name, input, output] = process.argv.slice(2);
  check(process.argv.length === 5, 'usage: node tools/close-wasm.mjs EXPORT INPUT.wasm NEW-OUTPUT.wasm');
  const bytes = closeWasm(readFileSync(input), name);
  writeFileSync(output, bytes, { flag: 'wx' });
  console.log(name, bytes.length, 'bytes, one function, no runtime or memory');
}
