// Generate exact gap permutation covers. The Python replay is independent.
use std::cmp::Reverse;

type Word = Vec<u8>;

fn step(w: &[u8], out: &mut [u8; 72]) -> usize {
    let m = w.len() - 1;
    let width = 2 * m + usize::from(w[m] != 19);
    assert!(width + 1 < 144);
    let mut y = [0u8; 145];
    let mut c = 0;
    for i in 0..width {
        let j = i.min(width - 1 - i);
        let v = if j == m { 2 * (w[m] - 20) } else { w[j] };
        let a = v + c;
        y[i] = a % 10;
        c = a / 10;
    }
    y[width] = c;
    let h = width + c as usize;
    for i in 0..h / 2 {
        out[i] = y[i] + y[h - 1 - i];
    }
    out[h / 2] = if h % 2 == 0 { 19 } else { 20 + y[h / 2] };
    h / 2 + 1
}
fn delay(w: &[u8], d: usize) -> Option<usize> {
    let (mut a, mut b) = ([0u8; 72], [0u8; 72]);
    let mut n = w.len();
    a[..n].copy_from_slice(w);
    for t in 0..=d {
        if a[n - 1] < 25 && a[..n - 1].iter().all(|&s| s < 10) {
            return Some(t);
        }
        n = step(&a[..n], &mut b);
        std::mem::swap(&mut a, &mut b);
    }
    None
}
fn volume(w: &[u8], marks: &[usize]) -> u128 {
    let mut out = 1u128;
    let mut j = 0;
    for &i in marks {
        let mut hist = [0; 19];
        for (k, &a) in w[j..i].iter().enumerate() {
            hist[a as usize] += 1;
            out = out * (k as u128 + 1) / hist[a as usize];
        }
        j = i + 1;
    }
    out
}
fn same(w: &[u8], v: &[u8], marks: &[usize]) -> bool {
    let mut j = 0;
    for &i in marks {
        if w[i] != v[i] {
            return false;
        }
        let mut hist = [0i8; 19];
        for k in j..i {
            hist[w[k] as usize] += 1;
            hist[v[k] as usize] -= 1;
        }
        if hist.iter().any(|&n| n != 0) {
            return false;
        }
        j = i + 1;
    }
    true
}
fn next(a: &mut [u8]) -> bool {
    if a.len() < 2 {
        return false;
    }
    if let Some(j) = (0..a.len() - 1).rev().find(|&i| a[i] < a[i + 1]) {
        let k = (j + 1..a.len()).rev().find(|&i| a[i] > a[j]).unwrap();
        a.swap(j, k);
        a[j + 1..].reverse();
        true
    } else {
        a.reverse();
        false
    }
}
fn cover(t: usize, w: &[u8], limit: usize, d: usize) {
    let n = w.len() - 1;
    let mut todo = vec![];
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                let m = [i, j, k, n];
                todo.push((volume(w, &m), m));
            }
        }
    }
    todo.sort_by_key(|x| Reverse(*x));
    let mut proof = vec![];
    let mut visits = 0;
    while let Some((vol, m)) = todo.pop() {
        let mut v = w.to_vec();
        let mut gaps = vec![];
        let mut j = 0;
        for &i in &m {
            gaps.push((j, i));
            v[j..i].sort_unstable();
            j = i + 1;
        }
        // Keep searching in the smaller gaps for coverage by a short change.
        gaps.sort_by_key(|(a, b)| b - a);
        let mut seen = 0;
        loop {
            if seen >= limit || seen as u128 >= vol || visits >= 2_000_000 {
                panic!(
                    "miss t={t} remaining={} tested={visits} gap={m:?} vol={vol}",
                    todo.len() + 1
                );
            }
            seen += 1;
            visits += 1;
            if v[0] != 0 && v != w {
                if let Some(h) = delay(&v, d).filter(|&h| t == 61 || h >= 10) {
                    todo.retain(|(_, marks)| !same(w, &v, marks));
                    proof.push((v.clone(), h));
                    break;
                }
            }
            for &(a, b) in &gaps {
                if next(&mut v[a..b]) {
                    break;
                }
            }
        }
    }
    eprintln!(
        "success t={t} tested={visits} witnesses={} w={w:?}",
        proof.len()
    );
    for (v, h) in &proof {
        print!("{h}");
        for a in v {
            print!(" {a}");
        }
        println!();
    }
}
fn main() {
    let mut w: Word = vec![7, 29];
    let target: usize = std::env::args()
        .nth(1)
        .expect("Choose 61 or 79")
        .parse()
        .unwrap();
    assert!(matches!(target, 61 | 79));
    for t in 0..=target {
        if t == target {
            cover(t, &w, if t == 61 { 80000 } else { 250000 }, 25);
            break;
        }
        let mut y = [0u8; 72];
        let n = step(&w, &mut y);
        w = y[..n].to_vec();
    }
}
