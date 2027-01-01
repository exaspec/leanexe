use rustfft::{num_complex::Complex, FftPlanner};
use std::{env, error::Error, fs, io::Write, time::Instant};

fn main() -> Result<(), Box<dyn Error>> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let [size, calls, data, result, direction, options @ ..] = args.as_slice() else {
        return Err("expected N CALLS DATA RESULT fft|ifft [--single]".into());
    };
    let rows = match options {
        [] => 2,
        [option] if option == "--single" => 1,
        _ => return Err("expected --single".into()),
    };
    let n: usize = size.parse()?;
    let count: usize = calls.parse()?;
    let bytes = fs::read(data)?;
    if !(1..=1048576).contains(&n) || bytes.len() != 16 * rows * n || count == 0 {
        return Err("invalid input or call count".into());
    }
    let input: Vec<Complex<f64>> = bytes
        .chunks_exact(16)
        .map(|b| {
            Complex::new(
                f64::from_le_bytes(b[..8].try_into().unwrap()),
                f64::from_le_bytes(b[8..].try_into().unwrap()),
            )
        })
        .collect();
    let mut values = vec![Complex::default(); rows * n];
    let mut first = values.clone();
    let start = Instant::now();
    let mut planner = FftPlanner::new();
    let fft = match direction.as_str() {
        "fft" => planner.plan_fft_forward(n),
        "ifft" => planner.plan_fft_inverse(n),
        _ => return Err("invalid direction".into()),
    };
    let mut scratch = vec![Complex::default(); fft.get_inplace_scratch_len()];
    let plan = start.elapsed().as_nanos();
    let mut reset = 0;
    let mut total = 0;
    for i in 0..=count {
        let start = Instant::now();
        values.copy_from_slice(&input);
        let loaded = Instant::now();
        fft.process_with_scratch(&mut values, &mut scratch);
        if direction == "ifft" {
            for z in &mut values {
                *z /= n as f64;
            }
        }
        let stop = Instant::now();
        if i == 0 {
            first.copy_from_slice(&values);
        } else {
            reset += (loaded - start).as_nanos();
            total += (stop - loaded).as_nanos();
            if !values
                .iter()
                .zip(&first)
                .all(|(v, w)| v.re.to_bits() == w.re.to_bits() && v.im.to_bits() == w.im.to_bits())
            {
                return Err("result changed between calls".into());
            }
        }
    }
    let mut file = fs::File::create_new(result)?;
    let mut output = Vec::with_capacity(16 * rows * n);
    for z in values {
        output.extend_from_slice(&z.re.to_le_bytes());
        output.extend_from_slice(&z.im.to_le_bytes());
    }
    file.write_all(&output)?;
    let extra = std::mem::size_of_val(scratch.as_slice());
    println!("rustfft {count} {plan} {extra} {reset} {total}");
    Ok(())
}
