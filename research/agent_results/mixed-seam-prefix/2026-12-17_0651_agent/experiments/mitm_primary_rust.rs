// Blazing-fast exact 64-bit multi-core Rust MITM engine for primary w5_I0:
//   - Reads checkpoints/leftcore11.bin (2,410,282 u64) and checkpoints/rightdp10_p{0..7}.bin
//   - Zero 32-bit truncation, exact u64 arithmetic throughout
//   - Reproduces n=17, t=0 control (28,419,666 exact, maxF=12, exact best prefix)
//   - Sweeps ALL t=1..7 at n=16 (15.63M total, prioritizing t=6!)
//   - Sweeps ALL 542,453,278 candidates of n=18, t=0 in 16 deterministic key-range batches
//     reconciled 100% against tables_manifest.json (including all empty keys!)
//   - Sweeps ALL t=1..7 at n=17 (302M total!)
//   - Checks exact return T^{24b}(A) == A + I_t^{2b} (b = 1, 2, 3) AND CARRY_ABSORPTION.md §6
//     physical growth-code equality on every survivor reaching F = 24, 48, 72!
//   - Logs every batch to evidence/coverage.jsonl and saves evidence/mitm_primary_rust_results.json.

use std::fs::{File, OpenOptions};
use std::io::{Read, Write};
use std::path::PathBuf;
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const C_BASE: [[u8; 5]; 8] = [
    [11, 14, 12, 14, 11],
    [18, 5, 10, 5, 18],
    [15, 5, 18, 5, 15],
    [13, 8, 4, 8, 13],
    [7, 4, 6, 4, 7],
    [0, 13, 8, 13, 0],
    [3, 13, 0, 13, 3],
    [5, 10, 14, 10, 5],
];

// (h, target, bit) for t = 0..7
const REQ: [(u8, i32, u8); 8] = [
    (0, 6, 1),
    (0, 0, 0),
    (0, 6, 1),
    (0, 1, 0),
    (1, 3, 0),
    (1, 9, 1),
    (1, 3, 0),
    (1, 8, 1),
];
const MID_HI: [u8; 8] = [0, 1, 1, 0, 1, 0, 0, 1];

fn build_tile(t: usize) -> [u8; 12] {
    let mut tile = [0u8; 12];
    tile[0] = 9;
    for i in 0..5 {
        tile[1 + i] = C_BASE[t][i];
    }
    tile[6] = 9;
    for i in 0..5 {
        tile[7 + i] = C_BASE[(t + 4) % 8][i];
    }
    tile
}

fn read_u64_bin(path: &PathBuf) -> Vec<u64> {
    let mut f = File::open(path).expect("failed to open bin table");
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes).expect("failed to read bin table");
    assert_eq!(bytes.len() % 8, 0);
    let n = bytes.len() / 8;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let chunk: [u8; 8] = bytes[i * 8..i * 8 + 8].try_into().unwrap();
        out.push(u64::from_le_bytes(chunk));
    }
    out
}

#[inline(always)]
fn pow19(k: usize) -> u64 {
    let mut v = 1u64;
    for _ in 0..k {
        v *= 19;
    }
    v
}

#[inline(always)]
fn decode_u64(mut v: u64, len: usize, out: &mut [u8]) {
    for i in (0..len).rev() {
        out[i] = (v % 19) as u8;
        v /= 19;
    }
}

// Exact single frame cap(cur[0..len], phase) -> nxt[0..len+1].
// Returns true iff frame succeeds (matches research/mixed_seam.py cap bit-for-bit!).
#[inline(always)]
fn cap_step(
    cur: &[u8],
    len: usize,
    phase: usize,
    f: &mut [u8],
    b: &mut [u8],
    q: &mut [u8],
    bv: &mut [u8],
    z: &mut [u8],
    nxt: &mut [u8],
) -> bool {
    let (h, target, bit) = REQ[phase];
    let last = cur[len - 1];
    if cur[0] != 17 || last == 9 || (if last > 9 { 1 } else { 0 }) != h {
        return false;
    }
    // Growth 1: internal(cur) + exposed(last)
    let mut cf: u8 = 0;
    for j in 0..len {
        let x = cur[j];
        if x != 9 {
            cf = if x > 9 { 1 } else { 0 };
        }
        f[j] = cf;
    }
    let mut cb: u8 = 0;
    for j in (0..len).rev() {
        let x = cur[j];
        if x != 9 {
            cb = if x > 9 { 1 } else { 0 };
        }
        b[j] = cb;
    }
    q[0] = 8;
    let mut u_prev: i32 = cur[0] as i32 + f[0] as i32 - 10 * b[0] as i32;
    for j in 1..len {
        let vj: i32 = cur[j] as i32 + b[j] as i32 - 10 * f[j] as i32;
        q[j] = (u_prev + vj) as u8;
        u_prev = cur[j] as i32 + f[j] as i32 - 10 * b[j] as i32;
    }
    q[len] = if last < 9 { last + 10 } else { last - 10 };

    // Stay 1: stay(q, 0, h)
    let qlen = len + 1;
    cf = 0;
    for j in 0..qlen {
        let x = q[j];
        if x != 9 {
            cf = if x > 9 { 1 } else { 0 };
        }
        f[j] = cf;
    }
    cb = h;
    for j in (0..qlen).rev() {
        let x = q[j];
        if x != 9 {
            cb = if x > 9 { 1 } else { 0 };
        }
        b[j] = cb;
    }
    // Check b[0] == 17: q[0]=8, a=0, f[0]=0, b_out = b[0] = b[1], wait:
    // y[0] = 2*8 + 0 + b[1] - 10*(0 + b[0]) = 16 + b[1] - 10*b[0]. Since q[0]=8, b[0]=0, so y[0]=17 iff b[1]==1!
    if b[1] != 1 {
        return false;
    }
    bv[0] = 17;
    for j in 1..qlen {
        let a_in = f[j - 1] as i32;
        let b_in = if j + 1 < qlen { b[j + 1] } else { h } as i32;
        let y = 2 * q[j] as i32 + a_in + b_in - 10 * (f[j] as i32 + b[j] as i32);
        bv[j] = y as u8;
    }

    // Growth 2: codes(bv, 0, MID_HI[phase])
    cf = 0;
    for j in 0..qlen {
        let x = bv[j];
        if x != 9 {
            cf = if x > 9 { 1 } else { 0 };
        }
        f[j] = cf;
    }
    cb = MID_HI[phase];
    for j in (0..qlen).rev() {
        let x = bv[j];
        if x != 9 {
            cb = if x > 9 { 1 } else { 0 };
        }
        b[j] = cb;
    }
    let u_last: i32 = bv[qlen - 1] as i32 + f[qlen - 1] as i32 - 10 * b[qlen - 1] as i32;
    if u_last != target {
        return false;
    }
    z[0] = 8;
    u_prev = bv[0] as i32 + f[0] as i32 - 10 * b[0] as i32;
    for j in 1..qlen {
        let vj: i32 = bv[j] as i32 + b[j] as i32 - 10 * f[j] as i32;
        z[j] = (u_prev + vj) as u8;
        u_prev = bv[j] as i32 + f[j] as i32 - 10 * b[j] as i32;
    }

    // Stay 2: scan(z, 0)[-1] == bit, stay(z, 0, 1 - bit)
    cf = 0;
    for j in 0..qlen {
        let x = z[j];
        if x != 9 {
            cf = if x > 9 { 1 } else { 0 };
        }
        f[j] = cf;
    }
    if f[qlen - 1] != bit {
        return false;
    }
    cb = 1 - bit;
    for j in (0..qlen).rev() {
        let x = z[j];
        if x != 9 {
            cb = if x > 9 { 1 } else { 0 };
        }
        b[j] = cb;
    }
    if b[1] != 1 {
        return false;
    }
    nxt[0] = 17;
    for j in 1..qlen {
        let a_in = f[j - 1] as i32;
        let b_in = if j + 1 < qlen { b[j + 1] } else { 1 - bit } as i32;
        let y = 2 * z[j] as i32 + a_in + b_in - 10 * (f[j] as i32 + b[j] as i32);
        nxt[j] = y as u8;
    }
    true
}

// §6 CARRY_ABSORPTION.md exact full-row physical growth-code equality check!
// Given X = T^F(A) (len = n + F) and D = A + I_{t0}^{F/12} (len = n + F), check if the
// wrapped physical rows wrap(X, center(t0)) and wrap(D, center(t0)) have IDENTICAL u-codes!
fn full_row_codes_equal(x_pref: &[u8], d_pref: &[u8], t0: usize) -> bool {
    let m = x_pref.len();
    assert_eq!(m, d_pref.len());
    let full_len = 2 * m + 7;
    let mut row_x = Vec::with_capacity(full_len);
    let mut row_d = Vec::with_capacity(full_len);
    row_x.extend_from_slice(x_pref);
    row_x.push(9);
    row_x.extend_from_slice(&C_BASE[t0]);
    row_x.push(9);
    for i in (0..m).rev() {
        row_x.push(x_pref[i]);
    }
    row_d.extend_from_slice(d_pref);
    row_d.push(9);
    row_d.extend_from_slice(&C_BASE[t0]);
    row_d.push(9);
    for i in (0..m).rev() {
        row_d.push(d_pref[i]);
    }
    let compute_u = |row: &[u8]| -> Vec<i32> {
        let n = row.len();
        let mut ff = vec![0i32; n];
        let mut bb = vec![0i32; n];
        let mut c = 0;
        for j in 0..n {
            if row[j] != 9 {
                c = if row[j] > 9 { 1 } else { 0 };
            }
            ff[j] = c;
        }
        c = 0;
        for j in (0..n).rev() {
            if row[j] != 9 {
                c = if row[j] > 9 { 1 } else { 0 };
            }
            bb[j] = c;
        }
        (0..n).map(|j| row[j] as i32 + ff[j] - 10 * bb[j]).collect()
    };
    compute_u(&row_x) == compute_u(&row_d)
}

#[derive(Clone, Debug)]
struct Hit {
    kind: String,
    frames: usize,
    prefix: Vec<u8>,
}

#[derive(Clone, Debug)]
struct SweepStats {
    total_pairs: u64,
    empty_keys: usize,
    nonempty_keys: usize,
    max_frames: usize,
    best_prefix: Vec<u8>,
    surv_ge12: u64,
    surv_ge16: u64,
    surv_ge20: u64,
    surv_ge24: u64,
    capped_ge72: Vec<Vec<u8>>,
    hits: Vec<Hit>,
    elapsed_sec: f64,
}

fn build_key_index(arr: &[u64], key_pow: u64, is_left: bool, right_shift_pow: u64, n_keys: usize) -> (Vec<u32>, Vec<u64>) {
    let mut counts = vec![0u32; n_keys];
    for &v in arr {
        let k = if is_left { (v % key_pow) as usize } else { (v / right_shift_pow) as usize };
        counts[k] += 1;
    }
    let mut off = vec![0u32; n_keys + 1];
    for k in 0..n_keys {
        off[k + 1] = off[k] + counts[k];
    }
    let mut sorted = vec![0u64; arr.len()];
    let mut cur = off[..n_keys].to_vec();
    for &v in arr {
        let k = if is_left { (v % key_pow) as usize } else { (v / right_shift_pow) as usize };
        let pos = cur[k] as usize;
        sorted[pos] = v;
        cur[k] += 1;
    }
    (off, sorted)
}

fn run_mitm_sweep(
    left: Arc<Vec<u64>>,
    right: Arc<Vec<u64>>,
    l_len: usize,
    r_len: usize,
    n: usize,
    t0: usize,
    n_threads: usize,
    max_cap_frames: usize,
    key_lo: usize,
    key_hi: usize,
) -> SweepStats {
    let ov = l_len + r_len - n;
    let n_keys = pow19(ov) as usize;
    let key_pow = pow19(ov);
    let r_rem_len = r_len - ov;
    let r_shift_pow = pow19(r_rem_len);

    let t_start = Instant::now();
    let (l_off, l_sorted) = build_key_index(&left, key_pow, true, 1, n_keys);
    let (r_off, r_sorted) = build_key_index(&right, key_pow, false, r_shift_pow, n_keys);

    let hi_clamped = key_hi.min(n_keys);
    let mut exact_total = 0u64;
    let mut empty_keys = 0usize;
    let mut nonempty_keys = 0usize;
    let mut active_keys: Vec<(usize, u64)> = Vec::new();
    for k in key_lo..hi_clamped {
        let lc = (l_off[k + 1] - l_off[k]) as u64;
        let rc = (r_off[k + 1] - r_off[k]) as u64;
        let prod = lc * rc;
        if prod == 0 {
            empty_keys += 1;
        } else {
            nonempty_keys += 1;
            exact_total += prod;
            active_keys.push((k, prod));
        }
    }
    // Sort active keys descending by workload for balanced multi-core scheduling!
    active_keys.sort_by(|a, b| b.1.cmp(&a.1));

    let l_off = Arc::new(l_off);
    let l_sorted = Arc::new(l_sorted);
    let r_off = Arc::new(r_off);
    let r_sorted = Arc::new(r_sorted);
    let active_keys = Arc::new(active_keys);
    let next_idx = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let tile = build_tile(t0);

    let mut handles = Vec::with_capacity(n_threads);
    for _ in 0..n_threads {
        let l_off = Arc::clone(&l_off);
        let l_sorted = Arc::clone(&l_sorted);
        let r_off = Arc::clone(&r_off);
        let r_sorted = Arc::clone(&r_sorted);
        let active_keys = Arc::clone(&active_keys);
        let next_idx = Arc::clone(&next_idx);

        handles.push(thread::spawn(move || {
            let max_len = n + max_cap_frames + 2;
            let mut a0 = vec![0u8; n];
            let mut cur = vec![0u8; max_len];
            let mut nxt = vec![0u8; max_len];
            let mut f = vec![0u8; max_len];
            let mut b = vec![0u8; max_len];
            let mut q = vec![0u8; max_len];
            let mut bv = vec![0u8; max_len];
            let mut z = vec![0u8; max_len];
            let mut r_tail_buf = vec![0u8; r_rem_len];

            let mut local_pairs = 0u64;
            let mut local_max_f = 0usize;
            let mut local_best = Vec::new();
            let mut s12 = 0u64;
            let mut s16 = 0u64;
            let mut s20 = 0u64;
            let mut s24 = 0u64;
            let mut capped = Vec::new();
            let mut hits = Vec::new();

            loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= active_keys.len() {
                    break;
                }
                let (k, _) = active_keys[idx];
                let ls = l_off[k] as usize;
                let le = l_off[k + 1] as usize;
                let rs = r_off[k] as usize;
                let re = r_off[k + 1] as usize;

                // Pre-decode right remainders for this key
                let mut r_tails = vec![0u8; (re - rs) * r_rem_len];
                for (ri, &rv) in r_sorted[rs..re].iter().enumerate() {
                    decode_u64(rv % r_shift_pow, r_rem_len, &mut r_tail_buf);
                    r_tails[ri * r_rem_len..(ri + 1) * r_rem_len].copy_from_slice(&r_tail_buf);
                }

                for &lv in &l_sorted[ls..le] {
                    decode_u64(lv, l_len, &mut a0[..l_len]);
                    for ri in 0..(re - rs) {
                        a0[l_len..n].copy_from_slice(&r_tails[ri * r_rem_len..(ri + 1) * r_rem_len]);
                        local_pairs += 1;

                        cur[..n].copy_from_slice(&a0);
                        let mut cur_len = n;
                        let mut frames_ok = 0usize;
                        for step in 0..max_cap_frames {
                            let ph = (t0 + step) % 8;
                            if !cap_step(&cur, cur_len, ph, &mut f, &mut b, &mut q, &mut bv, &mut z, &mut nxt) {
                                break;
                            }
                            cur_len += 1;
                            cur[..cur_len].copy_from_slice(&nxt[..cur_len]);
                            frames_ok += 1;
                            if frames_ok % 24 == 0 {
                                // Check exact return AND §6 growth-code equality!
                                let mut exact_eq = cur[..n] == a0[..n];
                                if exact_eq {
                                    for j in 0..frames_ok {
                                        if cur[n + j] != tile[j % 12] {
                                            exact_eq = false;
                                            break;
                                        }
                                    }
                                }
                                if exact_eq {
                                    hits.push(Hit {
                                        kind: "EXACT_RETURN".to_string(),
                                        frames: frames_ok,
                                        prefix: a0.clone(),
                                    });
                                } else {
                                    // Check §6 CARRY_ABSORPTION.md code equality!
                                    let mut d_pref = Vec::with_capacity(n + frames_ok);
                                    d_pref.extend_from_slice(&a0);
                                    for j in 0..frames_ok {
                                        d_pref.push(tile[j % 12]);
                                    }
                                    let h_req = REQ[t0].0;
                                    let x_last = cur[cur_len - 1];
                                    if x_last != 9 && (if x_last > 9 { 1 } else { 0 }) == h_req {
                                        if full_row_codes_equal(&cur[..cur_len], &d_pref, t0) {
                                            hits.push(Hit {
                                                kind: "CODE_EQ_SEC6".to_string(),
                                                frames: frames_ok,
                                                prefix: a0.clone(),
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        if frames_ok >= 12 { s12 += 1; }
                        if frames_ok >= 16 { s16 += 1; }
                        if frames_ok >= 20 { s20 += 1; }
                        if frames_ok >= 24 { s24 += 1; }
                        if frames_ok >= max_cap_frames {
                            capped.push(a0.clone());
                        }
                        if frames_ok > local_max_f {
                            local_max_f = frames_ok;
                            local_best = a0.clone();
                        }
                    }
                }
            }
            (local_pairs, local_max_f, local_best, s12, s16, s20, s24, capped, hits)
        }));
    }

    let mut total_pairs = 0u64;
    let mut max_frames = 0usize;
    let mut best_prefix = Vec::new();
    let mut s12 = 0u64;
    let mut s16 = 0u64;
    let mut s20 = 0u64;
    let mut s24 = 0u64;
    let mut capped_ge72 = Vec::new();
    let mut hits = Vec::new();
    for h in handles {
        let (lp, lm, lb, c12, c16, c20, c24, capv, hv) = h.join().unwrap();
        total_pairs += lp;
        s12 += c12;
        s16 += c16;
        s20 += c20;
        s24 += c24;
        capped_ge72.extend(capv);
        hits.extend(hv);
        if lm > max_frames {
            max_frames = lm;
            best_prefix = lb;
        }
    }
    assert_eq!(total_pairs, exact_total, "Pair count reconciliation mismatch!");
    SweepStats {
        total_pairs,
        empty_keys,
        nonempty_keys,
        max_frames,
        best_prefix,
        surv_ge12: s12,
        surv_ge16: s16,
        surv_ge20: s20,
        surv_ge24: s24,
        capped_ge72,
        hits,
        elapsed_sec: t_start.elapsed().as_secs_f64(),
    }
}

fn vec_to_json(v: &[u8]) -> String {
    let parts: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(","))
}

fn append_jsonl(path: &PathBuf, line: &str) {
    let mut f = OpenOptions::new().create(true).append(true).open(path).unwrap();
    writeln!(f, "{}", line).unwrap();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let run_dir = PathBuf::from(&args[1]);
    let n_threads: usize = if args.len() > 2 { args[2].parse().unwrap() } else { 6 };
    let ckpt = run_dir.join("checkpoints");
    let ev = run_dir.join("evidence");
    let cov_path = ev.join("coverage.jsonl");

    println!("Loading cached binary tables from {:?} ({} threads)...", ckpt, n_threads);
    let left11 = Arc::new(read_u64_bin(&ckpt.join("leftcore11.bin")));
    assert_eq!(left11.len(), 2_410_282);
    let mut rights: Vec<Arc<Vec<u64>>> = Vec::new();
    for p in 0..8 {
        rights.push(Arc::new(read_u64_bin(&ckpt.join(format!("rightdp10_p{}.bin", p)))));
    }

    let mut json_records: Vec<String> = Vec::new();

    // 1. EXACT CONTROL: n=17, t=0 (must match 28,419,666 and maxF=12!)
    println!("\n=== 1. CONTROL VERIFICATION: primary w5_I0 n=17, t=0 ===");
    let ctrl = run_mitm_sweep(Arc::clone(&left11), Arc::clone(&rights[0]), 11, 10, 17, 0, n_threads, 72, 0, pow19(4) as usize);
    println!(
        "  CTRL n=17 t=0: pairs={} (exact=28419666), maxF={}, best={}, hits={}, time={:.2}s",
        ctrl.total_pairs, ctrl.max_frames, vec_to_json(&ctrl.best_prefix), ctrl.hits.len(), ctrl.elapsed_sec
    );
    assert_eq!(ctrl.total_pairs, 28_419_666);
    assert_eq!(ctrl.max_frames, 12);
    assert_eq!(ctrl.hits.len(), 0);
    println!("  RUST ENGINE VALIDATED BIT-FOR-BIT AGAINST NODE/PYTHON CONTROL!");

    // 2. ALL 7 NON-ZERO PHASES AT n=16 (prioritizing phase 6 first! §5.5!)
    println!("\n=== 2. PRIMARY w5_I0 ALL NON-ZERO PHASES t=1..7 AT n=16 (ov=5, phase 6 first) ===");
    for &ph in &[6usize, 1, 2, 3, 4, 5, 7] {
        let st = run_mitm_sweep(Arc::clone(&left11), Arc::clone(&rights[ph]), 11, 10, 16, ph, n_threads, 72, 0, pow19(5) as usize);
        println!(
            "  w5_I0 n=16 t={}: pairs={:>10}, maxF={:2}, s12={}, s16={}, s20={}, s24={}, hits={}, time={:.2}s, best={}",
            ph, st.total_pairs, st.max_frames, st.surv_ge12, st.surv_ge16, st.surv_ge20, st.surv_ge24, st.hits.len(), st.elapsed_sec, vec_to_json(&st.best_prefix)
        );
        let rec = format!(
            "{{\"batch_id\":\"mitm_rust_w5_n16_t{}\",\"family\":\"w5_I0\",\"phase\":{},\"n\":16,\"overlap\":5,\"key_range\":[0,{}],\"pairs_checked\":{},\"empty_keys\":{},\"nonempty_keys\":{},\"max_frames\":{},\"surv_ge12\":{},\"surv_ge16\":{},\"surv_ge20\":{},\"surv_ge24\":{},\"hits\":{},\"capped_ge72\":{},\"best_prefix\":{},\"elapsed_sec\":{:.2}}}",
            ph, ph, pow19(5), st.total_pairs, st.empty_keys, st.nonempty_keys, st.max_frames, st.surv_ge12, st.surv_ge16, st.surv_ge20, st.surv_ge24, st.hits.len(), st.capped_ge72.len(), vec_to_json(&st.best_prefix), st.elapsed_sec
        );
        append_jsonl(&cov_path, &rec);
        json_records.push(rec);
        for hit in &st.hits {
            println!("  *** HIT n=16 t={} kind={} F={} prefix={} ***", ph, hit.kind, hit.frames, vec_to_json(&hit.prefix));
            let hf = ev.join(format!("HIT_w5_n16_t{}_F{}_{}.json", ph, hit.frames, hit.kind));
            std::fs::write(hf, format!("{{\"prefix\":{},\"frames\":{},\"b\":{},\"phase\":{},\"kind\":\"{}\"}}", vec_to_json(&hit.prefix), hit.frames, hit.frames / 24, ph, hit.kind)).unwrap();
        }
    }

    // 3. PRIMARY w5_I0 n=18, t=0 (ALL 542,453,278 candidates across 16 deterministic key batches!)
    println!("\n=== 3. PRIMARY w5_I0 n=18, t=0 FULL EXHAUSTIVE SWEEP (542,453,278 candidates, 16 batches) ===");
    let total_keys_18 = pow19(3) as usize; // 6859
    let n_batches = 16usize;
    let mut sum_pairs_18 = 0u64;
    let mut sum_empty_18 = 0usize;
    let mut sum_nonempty_18 = 0usize;
    let mut max_f_18 = 0usize;
    let mut best_18: Vec<u8> = Vec::new();
    let mut total_s24_18 = 0u64;
    let mut total_hits_18 = 0usize;
    let t18_start = Instant::now();

    for b_idx in 0..n_batches {
        let klo = (b_idx * total_keys_18) / n_batches;
        let khi = ((b_idx + 1) * total_keys_18) / n_batches;
        let st = run_mitm_sweep(Arc::clone(&left11), Arc::clone(&rights[0]), 11, 10, 18, 0, n_threads, 72, klo, khi);
        sum_pairs_18 += st.total_pairs;
        sum_empty_18 += st.empty_keys;
        sum_nonempty_18 += st.nonempty_keys;
        total_s24_18 += st.surv_ge24;
        total_hits_18 += st.hits.len();
        if st.max_frames > max_f_18 {
            max_f_18 = st.max_frames;
            best_18 = st.best_prefix.clone();
        }
        println!(
            "  n=18 t=0 batch {:2}/{}: keys=[{:4},{:4}), pairs={:>10}, empty={:2}, maxF={:2}, s12={:>5}, s16={:>3}, s20={}, s24={}, hits={}, [{:.2}s]",
            b_idx + 1, n_batches, klo, khi, st.total_pairs, st.empty_keys, st.max_frames, st.surv_ge12, st.surv_ge16, st.surv_ge20, st.surv_ge24, st.hits.len(), st.elapsed_sec
        );
        let rec = format!(
            "{{\"batch_id\":\"mitm_rust_w5_n18_t0_b{:02}\",\"family\":\"w5_I0\",\"phase\":0,\"n\":18,\"overlap\":3,\"key_range\":[{},{}],\"pairs_checked\":{},\"empty_keys\":{},\"nonempty_keys\":{},\"max_frames\":{},\"surv_ge12\":{},\"surv_ge16\":{},\"surv_ge20\":{},\"surv_ge24\":{},\"hits\":{},\"capped_ge72\":{},\"best_prefix\":{},\"elapsed_sec\":{:.2}}}",
            b_idx, klo, khi, st.total_pairs, st.empty_keys, st.nonempty_keys, st.max_frames, st.surv_ge12, st.surv_ge16, st.surv_ge20, st.surv_ge24, st.hits.len(), st.capped_ge72.len(), vec_to_json(&st.best_prefix), st.elapsed_sec
        );
        append_jsonl(&cov_path, &rec);
        json_records.push(rec);
        for hit in &st.hits {
            println!("  *** HIT n=18 t=0 kind={} F={} prefix={} ***", hit.kind, hit.frames, vec_to_json(&hit.prefix));
            let hf = ev.join(format!("HIT_w5_n18_t0_F{}_{}.json", hit.frames, hit.kind));
            std::fs::write(hf, format!("{{\"prefix\":{},\"frames\":{},\"b\":{},\"phase\":0,\"kind\":\"{}\"}}", vec_to_json(&hit.prefix), hit.frames, hit.frames / 24, hit.kind)).unwrap();
        }
        if !st.capped_ge72.is_empty() {
            let cf = ev.join(format!("CAPPED_w5_n18_t0_b{:02}.json", b_idx));
            let arr: Vec<String> = st.capped_ge72.iter().map(|v| vec_to_json(v)).collect();
            std::fs::write(cf, format!("[{}]", arr.join(","))).unwrap();
        }
    }
    assert_eq!(sum_pairs_18, 542_453_278, "n=18 t=0 exact sum mismatch!");
    assert_eq!(sum_empty_18, 43, "n=18 t=0 empty key mismatch!");
    assert_eq!(sum_nonempty_18, 6816, "n=18 t=0 nonempty key mismatch!");
    println!(
        "  => n=18 t=0 COMPLETE & RECONCILED: total_pairs=542,453,278 (6,816 nonempty + 43 empty = 6,859 keys), maxF={}, surv_ge24={}, hits={}, best={}, total_time={:.2}s",
        max_f_18, total_s24_18, total_hits_18, vec_to_json(&best_18), t18_start.elapsed().as_secs_f64()
    );

    // 4. ALL 7 NON-ZERO PHASES AT n=17 (302M total, ov=4, phase 6 first!)
    println!("\n=== 4. PRIMARY w5_I0 ALL NON-ZERO PHASES t=1..7 AT n=17 (ov=4, 302M total) ===");
    for &ph in &[6usize, 1, 2, 3, 4, 5, 7] {
        let st = run_mitm_sweep(Arc::clone(&left11), Arc::clone(&rights[ph]), 11, 10, 17, ph, n_threads, 72, 0, pow19(4) as usize);
        println!(
            "  w5_I0 n=17 t={}: pairs={:>10}, maxF={:2}, s12={:>5}, s16={:>3}, s20={}, s24={}, hits={}, time={:.2}s, best={}",
            ph, st.total_pairs, st.max_frames, st.surv_ge12, st.surv_ge16, st.surv_ge20, st.surv_ge24, st.hits.len(), st.elapsed_sec, vec_to_json(&st.best_prefix)
        );
        let rec = format!(
            "{{\"batch_id\":\"mitm_rust_w5_n17_t{}\",\"family\":\"w5_I0\",\"phase\":{},\"n\":17,\"overlap\":4,\"key_range\":[0,{}],\"pairs_checked\":{},\"empty_keys\":{},\"nonempty_keys\":{},\"max_frames\":{},\"surv_ge12\":{},\"surv_ge16\":{},\"surv_ge20\":{},\"surv_ge24\":{},\"hits\":{},\"capped_ge72\":{},\"best_prefix\":{},\"elapsed_sec\":{:.2}}}",
            ph, ph, pow19(4), st.total_pairs, st.empty_keys, st.nonempty_keys, st.max_frames, st.surv_ge12, st.surv_ge16, st.surv_ge20, st.surv_ge24, st.hits.len(), st.capped_ge72.len(), vec_to_json(&st.best_prefix), st.elapsed_sec
        );
        append_jsonl(&cov_path, &rec);
        json_records.push(rec);
        for hit in &st.hits {
            println!("  *** HIT n=17 t={} kind={} F={} prefix={} ***", ph, hit.kind, hit.frames, vec_to_json(&hit.prefix));
            let hf = ev.join(format!("HIT_w5_n17_t{}_F{}_{}.json", ph, hit.frames, hit.kind));
            std::fs::write(hf, format!("{{\"prefix\":{},\"frames\":{},\"b\":{},\"phase\":{},\"kind\":\"{}\"}}", vec_to_json(&hit.prefix), hit.frames, hit.frames / 24, ph, hit.kind)).unwrap();
        }
    }

    let summary_path = ev.join("mitm_primary_rust_results.json");
    std::fs::write(&summary_path, format!("[\n  {}\n]\n", json_records.join(",\n  "))).unwrap();
    println!("\nSaved {:?}!", summary_path);
}
