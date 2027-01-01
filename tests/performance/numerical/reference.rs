use std::slice::{from_raw_parts, from_raw_parts_mut};

fn value(w: u64) -> f32 {
    f32::from_bits(w as u32)
}

// native.c checks the n-word vectors, n*n weights and distinct output allocation.
#[no_mangle]
pub unsafe extern "C" fn linear(n: usize, x: *const u64, w: *const u64, b: *const u64, out: *mut u64) {
    let x = from_raw_parts(x, n);
    let w = from_raw_parts(w, n * n);
    let b = from_raw_parts(b, n);
    let out = from_raw_parts_mut(out, n);
    for c in (0..n).step_by(2) {
        let r = if c + 1 < n { c + 1 } else { c };
        let (mut a, mut d) = (0.0, 0.0);
        for (row, &v) in w.chunks_exact(n).zip(x) {
            let t = value(v);
            a += t * value(row[c]);
            d += t * value(row[r]);
        }
        out[c] = (a + value(b[c])).to_bits().into();
        if r != c {
            out[r] = (d + value(b[r])).to_bits().into();
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn layer_norm(n: usize, x: *const u64, g: *const u64, b: *const u64, out: *mut u64) {
    let x = from_raw_parts(x, n);
    let g = from_raw_parts(g, n);
    let b = from_raw_parts(b, n);
    let out = from_raw_parts_mut(out, n);
    let mean = x.iter().map(|&w| value(w)).fold(0.0, |a, t| a + t) / n as f32;
    let mut squares = 0.0;
    for &w in x {
        let t = value(w) - mean;
        squares += t * t;
    }
    let scale = 1.0 / (squares / n as f32 + 0.00001).sqrt();
    for c in 0..n {
        out[c] = ((value(x[c]) - mean) * scale * value(g[c]) + value(b[c])).to_bits().into();
    }
}
