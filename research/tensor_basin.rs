// Usage: tensor_basin <prefix-file>. Each line is a p0 p1 p2 p3.
// This verifies first-entry times only. Closure requires a separate proof.
use std::{env, fs, thread};
const W: [u8; 9] = [5, 18, 4, 8, 1, 15, 4, 0, 5];
const F: [u8; 9] = [2, 1, 3, 5, 5, 5, 6, 1, 0];
const H: [u8; 9] = [1, 3, 5, 5, 6, 6, 1, 2, 2];
const LIMIT: usize = 80;
const SIZE: usize = 10 + 13 * LIMIT + 19;

fn trap(path: &str) -> Vec<u8> {
    let mut table = vec![0; 9 * 19usize.pow(4)];
    for line in fs::read_to_string(path).unwrap().lines() {
        let row: Vec<usize> = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        assert!(row.len() == 5 && row[0] < 9 && row.iter().all(|&x| x < 19));
        let key = row.iter().fold(0, |k, &x| k * 19 + x);
        assert_eq!(table[key], 0);
        table[key] = 1;
    }
    assert_eq!(table.iter().filter(|&&x| x == 1).count(), 6504);
    table
}

fn entry(mut a: usize, p: &[u8], tab: &[u8], x: &mut [u8; SIZE]) -> usize {
    let mut n = p.len();
    x[9..9 + n].copy_from_slice(p);
    for t in 0..=LIMIT {
        if n >= 8 && tab[x[9..13].iter().fold(a, |k, &v| k * 19 + v as usize)] != 0 {
            return t;
        }
        if t == LIMIT {
            break;
        }
        let mut m = n + 18;
        for i in 0..9 {
            x[i] = W[(i + a) % 9];
            x[m - 1 - i] = x[i]
        }
        for j in 0..4 {
            let mut f = if j == 0 {
                (W[(a + 8) % 9] > 9) as u8
            } else {
                (F[a] >> (j - 1)) & 1
            };
            for v in &mut x[..m] {
                *v += f;
                f = (*v >= 10) as u8;
                *v -= 10 * f;
            }
            if j == 0 {
                x[m] = (W[(a + 8) % 9] + f) % 10;
                m += 1
            } else {
                assert_eq!(f, (H[a] >> (j - 1)) & 1)
            }
            for i in 0..(m + 1) / 2 {
                x[i] += x[m - 1 - i];
                x[m - 1 - i] = x[i];
            }
        }
        let mut k = 0;
        while 2 * (k + 1) <= m && x[k] == W[(a + 3 + k) % 9] {
            k += 1;
        }
        assert!(k >= 3);
        n = m - 2 * k;
        a = (a + 3 + k) % 9;
        x.copy_within(k..k + n, 9);
    }
    LIMIT + 1
}

fn census(a: usize, n: usize, tab: &[u8]) -> ([u64; LIMIT + 2], [u8; 10]) {
    let mut hist = [0; LIMIT + 2];
    let mut x = [0; SIZE];
    let mut longest = 0;
    let mut example = [0; 10];
    let mx = 19usize.pow((n / 2) as u32) * if n % 2 == 0 { 1 } else { 10 };
    for mut r in 0..mx {
        let mut p = [0; 10];
        for i in 0..n / 2 {
            p[i] = (r % 19) as u8;
            p[n - 1 - i] = p[i];
            r /= 19;
        }
        if n % 2 != 0 {
            p[n / 2] = 2 * r as u8
        }
        if n >= 2 && p[0] == W[a] {
            continue;
        }
        let t = entry(a, &p[..n], tab, &mut x);
        if t > longest || hist[t] == 0 && t == longest {
            longest = t;
            example = p
        }
        hist[t] += 1;
    }
    (hist, example)
}

fn main() {
    let tab = &trap(&env::args().nth(1).expect("Supply prefix file"));
    let mut counts = [0u64; LIMIT + 2];
    let mut latest = 0;
    let mut sample = (0, Vec::new());
    for n in 0..=10 {
        let mut total = 0;
        let mut longest = 0;
        let rows = thread::scope(|s| {
            let jobs = (0..9)
                .map(|a| s.spawn(move || census(a, n, tab)))
                .collect::<Vec<_>>();
            jobs.into_iter()
                .map(|j| j.join().unwrap())
                .collect::<Vec<_>>()
        });
        for (a, (h, p)) in rows.into_iter().enumerate() {
            for (t, &count) in h.iter().enumerate() {
                counts[t] += count;
                total += count;
                if count != 0 {
                    longest = longest.max(t);
                    if t > latest {
                        latest = t;
                        sample = (a, p[..n].to_vec());
                    }
                }
            }
        }
        println!("width {n}    states {total}    latest {longest}");
    }
    assert_eq!(counts.iter().sum::<u64>(), 34_013_781);
    println!(
        "First entries from time zero {:?}",
        &counts[..=latest.min(LIMIT)]
    );
    println!("Unresolved at {LIMIT} rounds {}", counts[LIMIT + 1]);
    println!(
        "Example at {latest} ({} denotes unresolved) {sample:?}",
        LIMIT + 1
    );
}
