// Finite census for TENSOR_WAVE.md. F and H are derived in tensor_wave.py.
// The physical prefix is factored out. Each state retains the full short middle.
const W: [u8; 9] = [5, 18, 4, 8, 1, 15, 4, 0, 5];
const F: [u8; 9] = [2, 1, 3, 5, 5, 5, 6, 1, 0];
const H: [u8; 9] = [1, 3, 5, 5, 6, 6, 1, 2, 2];
const N: usize = 10;
const D: usize = 9;
const L: usize = 2 * D + N + 1;

#[derive(Clone, Copy, Debug)]
struct State {
    a: usize,
    n: usize,
    p: [u8; N],
}

// Return None exactly when the trimmed middle escapes the width bound.
fn step(s: State) -> Option<State> {
    let State { a, n, p } = s;
    let mut m = n + 2 * D;
    let mut x = [0u8; L];
    for i in 0..D {
        x[i] = W[(i + a) % 9];
        x[m - 1 - i] = x[i]
    }
    x[D..D + n].copy_from_slice(&p[..n]);
    for j in 0..4 {
        let mut f = if j == 0 {
            (W[(a + 8) % 9] > 9) as u8
        } else {
            (F[a] >> (j - 1)) & 1
        };
        for v in &mut x[0..m] {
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
    while (k + 1) * 2 <= m && x[k] == W[(a + 3 + k) % 9] {
        k += 1
    }
    assert!(k >= 3);
    let mut p = [0u8; N];
    let n = m - 2 * k;
    if n > N {
        return None;
    }
    p[..n].copy_from_slice(&x[k..k + n]);
    let a = (a + 3 + k) % 9;
    Some(State { a, n, p })
}

fn main() {
    let mut total = 0u64;
    let mut exits = [0u64; 8];
    for n in 0..=N {
        let mx = 19usize.pow((n / 2) as u32) * (if n % 2 == 0 { 1 } else { 10 });
        let mut nv = 0;
        let mut longest = 0;
        for a in 0..9 {
            for mut r in 0..mx {
                let mut p = [0; N];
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
                let s = State { a, n, p };
                nv += 1;
                total += 1;
                let mut q = Some(s);
                let mut t = 0;
                while let Some(state) = q {
                    assert!(t < 8, "Still inside after 8 rounds from {:?}", s);
                    q = step(state);
                    t += 1;
                }
                longest = longest.max(t);
                exits[t - 1] += 1;
            }
        }
        println!("width {n}    states {nv}    latest exit {longest}");
    }
    println!("total {total}    counts by exit time {exits:?}");
    assert_eq!(total, 34_013_781);
    assert_eq!(exits.iter().sum::<u64>(), total);
    assert!(exits[7] > 0);
}
