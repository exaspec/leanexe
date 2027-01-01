#[no_mangle]
pub extern "C" fn rust_loop(mut x: u64, n: u64, a: u64, c: u64) -> u64 {
    for _ in 0..n {
        x = a.wrapping_mul(x).wrapping_add(c);
    }
    x
}
