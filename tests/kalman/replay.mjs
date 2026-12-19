// Replay native traces on the emitted WebAssembly binaries. The two matrices
// returned by navigate are kept as live Wasm arrays until the next call.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const read = name => readFileSync("build/kalman/" + name);
const rows = name => read(name + ".txt").toString().trim().split("\n").map(s => s.split(" "));
const load = async name => (await WebAssembly.instantiate(read(name + ".wasm"))).instance.exports;
const word = new DataView(new ArrayBuffer(8));
function bits(n) {
  word.setFloat64(0, n, true);
  return word.getBigUint64(0, true);
}
function real(b) {
  word.setBigUint64(0, BigInt(b), true);
  return word.getFloat64(0, true);
}
const words = s => s === "-" ? [] : s.split(",").map(BigInt);

function array(x, values) {
  const p = x.alloc(BigInt(8 + 8 * values.length));
  const view = new DataView(x.memory.buffer);
  view.setBigUint64(Number(p), BigInt(values.length), true);
  values.forEach((v, i) => view.setFloat64(Number(p) + 8 + 8 * i, v, true));
  return p;
}
function matrix(x, p) {
  const view = new DataView(x.memory.buffer);
  assert.equal(view.getBigUint64(Number(p), true), 49n);
  return Array.from({length: 49}, (_, i) => view.getBigUint64(Number(p) + 8 + 8 * i, true));
}

const scalar = await load("libkalman");
const samples = [];
let state = scalar.start(200, 4);
for (const [z, ml, mh, vl, vh] of rows("scalar")) {
  samples.push(Number(z));
  state = scalar.step(...state, 1, 4, Number(z));
  const p = array(scalar, samples);
  const block = scalar.run(200, 4, 1, 4, p);
  scalar.release(p);
  assert.deepEqual(block, state);
  assert.deepEqual(state.map(v => typeof v === "bigint" ? v : bits(v)),
    [0n, 0n, BigInt(ml), BigInt(mh), 0n, BigInt(vl), BigInt(vh)]);
}
assert.equal(samples.length, 8);
assert.equal(scalar.step(...state, 1, 0, 200)[0], 1n);

const nav = await load("navigation");
const x = array(nav, [0, 80, 0, 0, 0, 0]);
let track = nav.initial(x, 100, 0.01);
// initial consumes x. navigate consumes the old track and borrows kick, r and z.
// coordinate borrows its track, so it can be read repeatedly.
const r = array(nav, [4, 1, 0, 1, 4, 0.5, 0, 0.5, 4]);
const frames = rows("navigation");
assert.equal(frames.length, 1000);
for (const [k, dt, impulse, fix, verdict, dl, dh, coords, lower, upper] of frames) {
  const kick = array(nav, words(impulse).map(real));
  const z = array(nav, words(fix).map(real));
  const old = track;
  track = nav.navigate(...old, 0.0011, real(dt), 0.000001, kick, r, z, 16);
  nav.release(kick);
  nav.release(z);
  const [status, decision, lo, hi, ds, a, b] = track;
  assert.deepEqual([status, decision, ds, bits(a), bits(b)],
    [0n, BigInt(verdict), 0n, BigInt(dl), BigInt(dh)], "gate at step " + k);
  assert.deepEqual(matrix(nav, lo), words(lower), "lower at step " + k);
  assert.deepEqual(matrix(nav, hi), words(upper), "upper at step " + k);
  const endpoints = [];
  for (let i = 0n; i < 6n; i++) {
    const [ok, l, h] = nav.coordinate(...track, i);
    assert.equal(ok, 0n);
    endpoints.push(bits(l), bits(h));
  }
  assert.deepEqual(endpoints, words(coords), "coordinates at step " + k);
}
for (const p of [r, track[2], track[3]]) nav.release(p);
console.log("WebAssembly matches native Lean for 8 scalar prefixes and 1000 navigation steps.");
