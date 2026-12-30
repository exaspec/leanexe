use std::slice::{from_raw_parts, from_raw_parts_mut};

#[no_mangle]
pub extern "C" fn lcg(n: usize, mut x: u64) -> u64 {
    for _ in 0..n {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    }
    x
}

#[no_mangle]
pub extern "C" fn xorshift(n: usize, mut x: u64) -> u64 {
    for _ in 0..n {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
    }
    x
}

// The driver supplies distinct, initialized n-word arrays and n*n words for w.
#[no_mangle]
pub unsafe extern "C" fn sort_insert(n: usize, x: *const u64, out: *mut u64) {
    let x = from_raw_parts(x, n);
    let out = from_raw_parts_mut(out, n);
    for (i, &v) in x.iter().enumerate() {
        let k = out[..i].iter().filter(|&&a| a < v).count();
        out.copy_within(k..i, k + 1);
        out[k] = v;
    }
}

fn value(w: u64) -> f32 {
    f32::from_bits(w as u32)
}

#[no_mangle]
pub unsafe extern "C" fn linear(n: usize, x: *const u64, w: *const u64, b: *const u64, out: *mut u64) {
    let x = from_raw_parts(x, n);
    let w = from_raw_parts(w, n * n);
    let b = from_raw_parts(b, n);
    let out = from_raw_parts_mut(out, n);
    for c in 0..n {
        let mut sum = 0.0;
        for i in 0..n {
            sum += value(x[i]) * value(w[i * n + c]);
        }
        out[c] = (sum + value(b[c])).to_bits().into();
    }
}

#[no_mangle]
pub unsafe extern "C" fn layer_norm(n: usize, x: *const u64, g: *const u64, b: *const u64, out: *mut u64) {
    let x = from_raw_parts(x, n);
    let g = from_raw_parts(g, n);
    let b = from_raw_parts(b, n);
    let out = from_raw_parts_mut(out, n);
    for c in 0..n {
        let mean = x.iter().map(|&w| value(w)).fold(0.0, |a, t| a + t) / n as f32;
        let mut squares = 0.0;
        for &w in x {
            let t = value(w) - mean;
            squares += t * t;
        }
        let scale = 1.0 / (squares / n as f32 + 0.00001).sqrt();
        out[c] = ((value(x[c]) - mean) * scale * value(g[c]) + value(b[c])).to_bits().into();
    }
}
