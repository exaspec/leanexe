// The learned checker's enclosures and report composed from the separate exports of fourierlift,
// spectral, libjets, and libpoissoncmp in Node's WebAssembly engine.  The composition follows the
// driver supplied with the request: liftCoeffs once, then on each cell forcingJet, liftJet, the
// Fourier layer as jetAffine of the skip weights plus the sum from jetConst(0) of the real jets of
// spectralJet over the input channels, jetLayer, and jetAffine, and finally poissonCompare.
// Usage: node separate.mjs DIR < input.json, with the four modules in DIR; the input holds the
// parameter words and rows {n, m, lower, upper} as hexadecimal floats, and the output holds, for
// each row, the six arrays as hexadecimal floats and the comparison's report.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const dir = process.argv[2]
const input = JSON.parse(readFileSync(0, 'utf8'))
const hex = s => {
  const neg = s.startsWith('-')
  const t = (neg ? s.slice(1) : s).slice(2)
  const [frac, ex] = t.slice(2).split('p')
  const mant = BigInt('0x' + (frac + '0'.repeat(13)).slice(0, 13))
  const lead = t[0] === '1'
  const bits = (lead ? (BigInt(Number(ex) + 1023) << 52n) : 0n) | mant | (neg ? 1n << 63n : 0n)
  const view = new DataView(new ArrayBuffer(8))
  view.setBigUint64(0, bits)
  return view.getFloat64(0)
}
const toHex = x => {
  const view = new DataView(new ArrayBuffer(8))
  view.setFloat64(0, x)
  return '0x' + view.getBigUint64(0).toString(16).padStart(16, '0')
}
const params = input.params.map(hex)

function load(name) {
  return new WebAssembly.Instance(new WebAssembly.Module(readFileSync(`${dir}/${name}.wasm`))).exports
}
const lift = load('fourierlift')
const spectral = load('spectral')
const jets = load('libjets')
const cmp = load('libpoissoncmp')

function store(module, values) {
  const ptr = module.alloc(BigInt(8 * values.length + 8))
  const view = new DataView(module.memory.buffer)
  view.setBigUint64(Number(ptr), BigInt(values.length), true)
  values.forEach((x, j) => view.setFloat64(Number(ptr) + 8 + 8 * j, x, true))
  return ptr
}

function read(module, ptr) {
  const view = new DataView(module.memory.buffer)
  const n = Number(view.getBigUint64(Number(ptr), true))
  return Array.from({length: n}, (_, j) => view.getFloat64(Number(ptr) + 8 + 8 * j, true))
}

function call(module, name, arrays, before, after) {
  const ptrs = arrays.map(x => store(module, x))
  const result = module[name](...before, ...ptrs, ...after)
  const outputs = name === 'spectralJet' || name === 'poissonCompare' ? [] : result.slice(1)
  if (name !== 'poissonCompare') assert.equal(result[0], 0n)
  const values = outputs.length ? outputs.map(p => read(module, p)) : result
  for (const p of [...ptrs, ...outputs]) module.release(p)
  assert.equal(module.allocCount.value, module.freeCount.value)
  return values
}

const wave = (a, b, multiplier, boxes) =>
  call(spectral, 'spectralJet', [...multiplier, ...boxes], [1, a, b], []).slice(0, 9)
const vector = rows => [1, 2, 4, 5, 7, 8].map(i => rows.map(row => row[i]))
const row = (v, i) => [0n, v[0][i], v[1][i], 0n, v[2][i], v[3][i], 0n, v[4][i], v[5][i]]

function affine(name, offset, m, z) {
  const n = z[0].length
  const bias = offset + m * n
  return call(jets, name, [params.slice(offset, bias), params.slice(bias, bias + m), ...z], [],
    [BigInt(m), BigInt(n)])
}

function evaluate(a, b, coefficients) {
  const f = lift.forcingJet(a, b)
  assert.equal(f[0], 0n)
  const skip = affine('jetAffine', 52, 4, call(lift, 'liftJet', [params], [], [a, b]))
  const block = []
  for (let c = 0; c < 4; c++) {
    let sum = jets.jetConst(0)
    for (let j = 0; j < 4; j++) {
      const k = 33 * (4 * c + j)
      const multiplier = [params.slice(72 + k, 72 + k + 33), params.slice(600 + k, 600 + k + 33)]
      sum = jets.jetAdd(...sum, ...wave(a, b, multiplier, coefficients[j]))
    }
    block.push(jets.jetAdd(...row(skip, c), ...sum))
  }
  const v = affine('jetAffine', 1168, 1, affine('jetLayer', 1128, 8, vector(block)))
  return [f[1], f[2], v[0][0], v[1][0], v[4][0], v[5][0]]
}

const coefficientsOf = new Map()
const out = []
for (const r of input.rows) {
  if (!coefficientsOf.has(r.n)) {
    const all = call(lift, 'liftCoeffs', [params], [], [BigInt(r.n)])
    coefficientsOf.set(r.n, Array.from({length: 4}, (_, j) => all.map(col => col.slice(33 * j, 33 * (j + 1)))))
  }
  const coefficients = coefficientsOf.get(r.n)
  const m = r.m
  const nodes = Array.from({length: m + 1}, (_, i) => evaluate(i / m, i / m, coefficients))
  const cells = Array.from({length: m}, (_, i) => evaluate(i / m, (i + 1) / m, coefficients))
  const arrays = [0, 1, 4, 5].map(j => cells.map(z => z[j])).concat([2, 3].map(j => nodes.map(z => z[j])))
  const [status, node, b, e, res] = call(cmp, 'poissonCompare',
    [...arrays, r.lower.map(hex), r.upper.map(hex)], [], [])
  out.push({ arrays: arrays.map(xs => xs.map(toHex)),
    reply: [Number(status), Number(node), toHex(b), toHex(e), toHex(res)] })
}
console.log(JSON.stringify(out))
