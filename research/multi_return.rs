//! Exact candidate joins for the phase-zero 24-frame problem.
//! One worker. Inputs are fixed snapshots. No writes to the independent run.
use std::time::Instant;
const TILE: [u8; 12] = [9, 11, 14, 12, 14, 11, 9, 7, 4, 6, 4, 7];
const REQ: [[u8; 3]; 8] = [
    [0, 6, 1],
    [0, 0, 0],
    [0, 6, 1],
    [0, 1, 0],
    [1, 3, 0],
    [1, 9, 1],
    [1, 3, 0],
    [1, 8, 1],
];
const MID: [u8; 8] = [0, 1, 1, 0, 1, 0, 0, 1];
const N: usize = 2410282;
type Row = [u8; 56];
fn code(a: &[u8]) -> u64 {
    a.iter().fold(0, |v, &x| 19 * v + x as u64)
}
fn digits(mut k: u64, a: &mut [u8]) {
    for v in a.iter_mut().rev() {
        *v = (k % 19) as u8;
        k /= 19;
    }
}
fn state(u: i32, f: u8, h: u8) -> usize {
    ((u + 1) * 4 + 2 * f as i32 + h as i32) as usize
}
fn bits(mut m: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if m == 0 {
            return None;
        }
        let k = m.trailing_zeros() as usize;
        m &= m - 1;
        Some(k)
    })
}
type Inverse = [[u64; 19]; 48];
type Front = [u64; 48]; // relation between last two inverse states
fn inverse() -> Inverse {
    let mut tab = [[0; 19]; 48];
    for (s, row) in tab.iter_mut().enumerate() {
        let u = (s / 4) as i32 - 1;
        let v = if u == 10 || u == -1 { 9 - u } else { u };
        for l in 0..=1u8 {
            for q in 0..=18u8 {
                let r = (s % 2) as u8;
                if (q + l) / 10 != (s / 2 % 2) as u8 {
                    continue;
                }
                let y = (q + l) % 10 + (q + r) % 10;
                let w = q as i32 - v;
                if (-1..=10).contains(&w) {
                    row[y as usize] |= 1 << state(w, l, (q + r) / 10);
                }
            }
        }
    }
    tab
}
// A mixed 9 has u=-1 or 10. Otherwise u equals the raw sum or the raw sum minus 9.
fn lifts(s: usize) -> u32 {
    let u = (s / 4) as i32 - 1;
    if !(0..=9).contains(&u) {
        1 << 9
    } else {
        (1 << u) | (1 << (u + 9))
    }
}
fn extend(tab: &Inverse, b: &Front, y: u8) -> Front {
    let mut a = [0; 48];
    for (z, &ws) in b.iter().enumerate() {
        if ws == 0 {
            continue;
        }
        let zs = tab[z][y as usize];
        if zs == 0 {
            continue;
        }
        let mut mask = 0;
        for raw in bits(lifts(z) as u64) {
            for w in bits(ws) {
                mask |= tab[w][raw];
            }
        }
        for k in bits(zs) {
            a[k] |= mask;
        }
    }
    a
}
fn end(tab: &Inverse) -> Front {
    // Last growth has terminal u=8. The stay bits are (1,0).
    // The previous growth exposes x-10, x in 10..18. Its stay takes
    // reverse bit 1 and has final output 8 or 17. Infer all possibilities.
    let z = state(8, 1, 0);
    let mut a = [0; 48];
    for x in 10..=18u8 {
        for l in 0..=1u8 {
            let q = x - 10;
            let y = (q + l) % 10 + (q + 1) % 10;
            if lifts(z) & (1 << y) == 0 {
                continue;
            }
            for prev in bits(tab[z][7]) {
                a[prev] |= 1 << state(x as i32 - 9, l, (q + 1) / 10);
            }
        }
    }
    for j in (0..23).rev() {
        a = extend(tab, &a, TILE[j % 12]);
    }
    assert!(a[state(8, 1, 0)] != 0);
    a
}
struct Layer {
    b: Vec<u64>,
}
impl Layer {
    fn new(a: &[u64]) -> Self {
        let mut t = Self {
            b: vec![u64::MAX; (a.len() * 2).next_power_of_two()],
        };
        for &k in a {
            let i = t.find(k);
            t.b[i] = k;
        }
        t
    }
    fn find(&self, k: u64) -> usize {
        let m = self.b.len() - 1;
        let mut i = ((k.wrapping_mul(0x9e3779b97f4a7c15) >> 24) as usize) & m;
        while self.b[i] != u64::MAX && self.b[i] != k {
            i = (i + 1) & m;
        }
        i
    }
    fn has(&self, k: u64) -> bool {
        self.b[self.find(k)] == k
    }
}
fn load() -> (Vec<u64>, Vec<Vec<u64>>) {
    let raw = std::fs::read(".tmp/multi_input.bin").unwrap();
    let mut r = &raw[..];
    fn read(r: &mut &[u8], n: usize) -> Vec<u64> {
        let a = r[..8 * n]
            .chunks_exact(8)
            .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
            .collect();
        *r = &r[8 * n..];
        a
    }
    let left = read(&mut r, N);
    let mut layers = vec![];
    for _ in 0..25 {
        let n = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
        r = &r[4..];
        layers.push(read(&mut r, n));
    }
    assert!(r.is_empty() && left.windows(2).all(|w| w[0] < w[1]));
    (left, layers)
}
#[inline]
fn pair(x: &[u8], q: &mut [u8], y: &mut [u8], rev: u8, stay: u8, extra: bool) -> (u8, u8) {
    let n = x.len();
    let mut b;
    // x[n-1] sets b for the digit immediately to its left.
    let mut f = 0;
    b = (x[n - 1] + rev) / 10;
    for j in (0..n - 1).rev() {
        let v = x[j] + b;
        q[j + 1] = v % 10;
        b = v / 10;
    }
    q[0] = 8;
    for j in 0..n {
        let v = x[j] + f;
        if j > 0 {
            q[j] += v % 10;
        }
        f = v / 10;
    }
    let m = n + extra as usize;
    if extra {
        q[n] = if x[n - 1] < 9 {
            x[n - 1] + 10
        } else {
            x[n - 1] - 10
        };
    }
    let mut h = stay;
    for j in (0..m).rev() {
        let v = q[j] + h;
        y[j] = v % 10;
        h = v / 10;
    }
    let mut g = 0;
    for j in 0..m {
        let v = q[j] + g;
        y[j] += v % 10;
        g = v / 10;
    }
    (f, g)
}
#[inline]
fn outer(x: &[u8; 11], b: u8, h: u8) -> (u64, usize) {
    let mut q = [0; 11];
    let mut y = [0; 11];
    let (f, g) = pair(x, &mut q, &mut y, b, h, false);
    let u = x[10] as i32 + f as i32 - 10 * ((x[10] + b) / 10) as i32;
    (code(&y), state(u, g, h))
}
struct Index {
    words: Vec<[u8; 11]>,
    lists: Vec<Vec<u32>>,
    single: Vec<Vec<u32>>,
    grouped: Vec<Vec<(u16, u32, u32)>>,
}
fn index(left: &[u64]) -> Index {
    let mut words = Vec::with_capacity(N);
    // Packed hash index for membership of the NEXT raw left word.
    let mut slots = vec![u32::MAX; 1 << 22];
    let locate = |k: u64| (k.wrapping_mul(0x9e3779b97f4a7c15) >> 42) as usize;
    for (i, &k) in left.iter().enumerate() {
        let mut a = [0; 11];
        digits(k, &mut a);
        words.push(a);
        let mut j = locate(k);
        while slots[j] != u32::MAX {
            j = (j + 1) & (slots.len() - 1);
        }
        slots[j] = i as u32;
    }
    let mut incoming = vec![0u64; N];
    let mut edges = Vec::with_capacity(2 * N);
    for (i, x) in words.iter().enumerate() {
        for b in 0..=(x[10] == 9) as u8 {
            for h in 0..=1u8 {
                let (k, z) = outer(x, b, h);
                let mut j = locate(k);
                while slots[j] != u32::MAX && left[slots[j] as usize] != k {
                    j = (j + 1) & (slots.len() - 1);
                }
                if slots[j] == u32::MAX {
                    continue;
                }
                let dest = slots[j];
                incoming[dest as usize] |= 1u64 << z;
                edges.push((i as u32, dest, z as u8));
            }
        }
    }
    drop(slots);
    let mut lists = vec![Vec::new(); 48 * 48];
    let mut single = vec![Vec::new(); 48];
    for &(i, d, z) in &edges {
        single[z as usize].push(d);
        for w in bits(incoming[i as usize]) {
            lists[48 * z as usize + w].push(d);
        }
    }
    for v in lists.iter_mut().chain(single.iter_mut()) {
        v.sort_unstable();
        v.dedup();
    }
    eprintln!(
        "left graph vertices {} edges {} paired entries {}",
        N,
        edges.len(),
        lists.iter().map(|v| v.len()).sum::<usize>()
    );
    assert!(incoming.iter().all(|&x| x != 0));
    // Sort into contiguous ranges sharing the last two raw sums.
    let mut grouped = vec![vec![]; 48 * 48];
    for (j, v) in lists.iter_mut().enumerate() {
        let key = |i: u32| {
            let a = &words[i as usize];
            a[10] as u16 * 19 + a[9] as u16
        };
        let mut bins = [0usize; 361];
        for &i in v.iter() {
            bins[key(i) as usize] += 1;
        }
        let mut pos = 0;
        for (d, c) in bins.iter_mut().enumerate() {
            let e = pos + *c;
            if e > pos {
                grouped[j].push((d as u16, pos as u32, e as u32));
            }
            *c = pos;
            pos = e;
        }
        let mut out = vec![0u32; v.len()];
        for &i in v.iter() {
            let b = &mut bins[key(i) as usize];
            out[*b] = i;
            *b += 1;
        }
        *v = out;
    }
    Index {
        grouped,
        words,
        lists,
        single,
    }
}

fn replay(a: &[u8], layers: &[Layer], hist: &mut [u64; 25]) {
    let mut x = [0; 56];
    let mut q = [0; 56];
    let mut b = [0; 56];
    x[..a.len()].copy_from_slice(a);
    hist[0] += 1;
    for r in 0..24 {
        let n = a.len() + r;
        let p = r % 8;
        let [h, g, bit] = REQ[p];
        if x[0] != 17 || x[n - 1] == 9 || (x[n - 1] > 9) as u8 != h {
            return;
        }
        pair(&x[..n], &mut q, &mut b, 0, h, true);
        if b[0] != 17 {
            return;
        }
        let (f, l) = pair(&b[..n + 1], &mut q, &mut x, MID[p], 1 - bit, false);
        if b[n] + f != g + 10 * ((b[n] + MID[p]) / 10) || l != bit || x[0] != 17 {
            return;
        }
        if !layers[r + 1].has(code(&x[n - 9..=n])) {
            return;
        }
        hist[r + 1] += 1;
    }
    if &x[..a.len()] == a
        && x[a.len()..a.len() + 24]
            .iter()
            .enumerate()
            .all(|(j, &v)| v == TILE[j % 12])
    {
        println!("{{\"prefix\":{:?},\"frames\":24,\"b\":1}}", a);
        panic!("candidate needs independent replay");
    }
}

struct Search<'a> {
    n: usize,
    index: &'a Index,
    layers: &'a [Layer],
    tab: &'a Inverse,
    mark: Vec<u64>,
    seq: u64,
    hist: [u64; 25],
    tested: u64,
    single: bool,
    fast: bool,
    wave: bool,
    skipped: u64,
}
impl Search<'_> {
    fn join(&mut self, a: &mut Row, b: &Front) {
        self.seq += 1;
        let mut gate = [0i8; 361];
        let mut coarse = [0i8; 19];
        for (z, &mask) in b.iter().enumerate() {
            if mask == 0 {
                continue;
            }
            for w in bits(if self.single { 1 } else { mask }) {
                let list = if self.single {
                    &self.index.single[z]
                } else {
                    &self.index.lists[z * 48 + w]
                };
                let one = [(0u16, 0u32, list.len() as u32)];
                let groups = if self.fast {
                    &self.index.grouped[48 * z + w][..]
                } else {
                    &one[..]
                };
                for &(key, start, stop) in groups {
                    if self.fast {
                        let t = key as usize;
                        let d = t / 19;
                        a[10] = d as u8;
                        a[9] = (t % 19) as u8;
                        if coarse[d] == 0 {
                            coarse[d] = if possible(&a[10..self.n], 0, self.layers) {
                                1
                            } else {
                                -1
                            };
                        }
                        if gate[t] == 0 {
                            gate[t] = if coarse[d] > 0 && possible(&a[9..self.n], 0, self.layers) {
                                1
                            } else {
                                -1
                            };
                        }
                        if gate[t] < 0 {
                            self.skipped += (stop - start) as u64;
                            continue;
                        }
                    }
                    for &i in &list[start as usize..stop as usize] {
                        let j = i as usize;
                        let x = &self.index.words[j];
                        if self.mark[j] == self.seq {
                            continue;
                        }
                        self.mark[j] = self.seq;
                        if self.n < 21 && x[self.n - 10..] != a[self.n - 10..11] {
                            continue;
                        }
                        a[..11].copy_from_slice(x);
                        replay(&a[..self.n], self.layers, &mut self.hist);
                    }
                }
            }
        }
    }
    fn visit(&mut self, a: &mut Row, j: usize, f: &Front) {
        if j == 11 {
            self.join(a, f);
            return;
        }
        for v in 0..19u8 {
            let g = extend(self.tab, f, v);
            if g.iter().all(|&w| w == 0) {
                continue;
            }
            a[j - 1] = v;
            self.tested += 1;
            if possible(&a[j - 1..self.n], 0, self.layers) {
                self.visit(a, j - 1, &g);
            }
        }
    }
    fn run(&mut self, ds: &[u64], start: usize, stop: usize) {
        let begin = Instant::now();
        let mut a = [0; 56];
        let last = end(self.tab);
        let first = (self.n - 10).max(11);
        for &k in &ds[start..stop] {
            if self.wave && k != code(&TILE[2..]) {
                continue;
            }
            digits(k, &mut a[self.n - 10..self.n]);
            let mut f = last;
            for &v in a[first..self.n].iter().rev() {
                f = extend(self.tab, &f, v);
            }
            if self.single {
                let mut s = 1u64 << state(8, 1, 0);
                for &v in a[first..self.n].iter().rev() {
                    s = bits(s).fold(0, |m, i| m | self.tab[i][v as usize]);
                }
                f = [0; 48];
                for z in bits(s) {
                    f[z] = 1;
                }
            }
            self.visit(&mut a, first, &f);
        }
        println!("{{\"n\":{},\"start\":{},\"stop\":{},\"single\":{},\"fast\":{},\"wave\":{},\"skipped_entries\":{},\"extensions\":{},\"joins\":{},\"hist\":{:?},\"seconds\":{:.3}}}",
                    self.n,start,stop,self.single,self.fast,self.wave,self.skipped,self.tested,self.seq,self.hist,begin.elapsed().as_secs_f64());
    }
}
// Internal joins on a free suffix. Omit the leftmost growth join.
fn joins(x: &[u8], q: &mut Row, mut l: u8, mut b: u8) -> u8 {
    let n = x.len();
    for j in (1..n).rev() {
        b = (x[j] + b) / 10;
        q[j - 1] = (x[j - 1] + b) % 10;
    }
    for j in 0..n {
        let v = x[j] + l;
        if j > 0 {
            q[j - 1] += v % 10;
        }
        l = v / 10;
    }
    l
}
fn stay(q: &[u8], y: &mut Row, mut l: u8, mut h: u8) -> u8 {
    for j in (0..q.len()).rev() {
        let v = q[j] + h;
        y[j] = v % 10;
        h = v / 10;
    }
    for j in 0..q.len() {
        let v = q[j] + l;
        y[j] += v % 10;
        l = v / 10;
    }
    l
}
fn possible(x: &[u8], r: usize, layers: &[Layer]) -> bool {
    let n = x.len();
    if n <= 10 {
        return true;
    }
    let [h, g, bit] = REQ[r % 8];
    let v = x[n - 1];
    if v == 9 || (v > 9) as u8 != h {
        return false;
    }
    let (mut q, mut b, mut z, mut y) = ([0; 56], [0; 56], [0; 56], [0; 56]);
    for l in 0..=(x[0] == 9) as u8 {
        joins(x, &mut q, l, 0);
        q[n - 1] = if h == 1 { v - 10 } else { v + 10 };
        for ll in 0..=1 {
            stay(&q[..n], &mut b, ll, h);
            for m in 0..=(b[0] == 9) as u8 {
                let f = joins(&b[..n], &mut z, m, MID[r % 8]);
                if b[n - 1] + f != g + 10 * ((b[n - 1] + MID[r % 8]) / 10) {
                    continue;
                }
                for mm in 0..=1 {
                    if stay(&z[..n - 1], &mut y, mm, 1 - bit) != bit {
                        continue;
                    }
                    if layers[r + 1].has(code(&y[n - 11..n - 1]))
                        && possible(&y[..n - 1], r + 1, layers)
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverse_relation() {
        let tab = inverse();
        for z in 0..48 {
            let u = (z / 4) as i32 - 1;
            let v = if u == 10 {
                -1
            } else if u == -1 {
                10
            } else {
                u
            };
            for y in 0..19usize {
                let mut ok = 0u64;
                for prev in 0..48 {
                    let q = (prev / 4) as i32 - 1 + v;
                    if !(0..=18).contains(&q) {
                        continue;
                    }
                    let a = q as usize + prev / 2 % 2;
                    let b = q as usize + z % 2;
                    if a / 10 == z / 2 % 2 && b / 10 == prev % 2 && a % 10 + b % 10 == y {
                        ok |= 1u64 << prev;
                    }
                }
                assert_eq!(tab[z][y], ok);
            }
        }
    }

    // Obtain a cut directly from the decimal input and joins on its right.
    fn cut(x: &[u8], q: &[u8], rev: u8, hi: u8, k: usize) -> usize {
        let f = x[..=k].iter().fold(0, |c, v| (c + v) / 10);
        let b = x[k..].iter().rev().fold(rev, |c, v| (c + v) / 10);
        let g = q[..=k].iter().fold(0, |c, v| (c + v) / 10);
        let h = q[k + 1..].iter().rev().fold(hi, |c, v| (c + v) / 10);
        state(x[k] as i32 + f as i32 - 10 * b as i32, g, h)
    }

    #[test]
    fn actual_trajectory() {
        let raw = std::fs::read(".tmp/multi_control.bin").unwrap();
        let mut x = raw[..183].to_vec();
        let mut pos = 183;
        let mut last = vec![];
        let (left, d) = load();
        let layers: Vec<_> = d.iter().map(|a| Layer::new(a)).collect();
        for r in 0..24 {
            let n = x.len();
            let (mut q, mut z, mut b, mut y) = (
                vec![0; n + 1],
                vec![0; n + 1],
                vec![0; n + 1],
                vec![0; n + 1],
            );
            let [h, _, bit] = REQ[r % 8];
            pair(&x, &mut q, &mut b, 0, h, true);
            pair(&b, &mut z, &mut y, MID[r % 8], 1 - bit, false);
            assert_eq!(b, raw[pos..pos + n + 1]);
            pos += n + 1;
            assert_eq!(y, raw[pos..pos + n + 1]);
            pos += n + 1;
            assert!(layers[r].has(code(&x[n - 10..])));
            for len in 11..=(24 - r + 10).min(18) {
                assert!(possible(&x[n - len..], r, &layers));
            }
            if r == 23 {
                for v in [&x, &b, &y] {
                    assert!(left.binary_search(&code(&v[..11])).is_ok());
                }
                assert_eq!(y[183..], [TILE, TILE].concat());
                let inv = inverse();
                let mut states = end(&inv);
                for k in (0..183).rev() {
                    let w = cut(&x, &q, 0, h, k);
                    let a = cut(&b, &z, MID[7], 1 - bit, k);
                    assert_ne!(states[a] & (1 << w), 0, "cut {k}");
                    if k == 10 {
                        for (input, output, lab) in [(&x, &b, w), (&b, &y, a)] {
                            let strip: [u8; 11] = input[..11].try_into().unwrap();
                            assert!((0..=1).any(|r| (0..=1)
                                .any(|h| outer(&strip, r, h) == (code(&output[..11]), lab))));
                        }
                    }
                    states = extend(&inv, &states, y[k]);
                }
                last = y.clone();
            }
            x = y;
        }
        assert_eq!(pos, raw.len());
        assert_eq!(
            last[..183]
                .iter()
                .zip(&raw[..183])
                .filter(|(a, b)| a != b)
                .count(),
            72
        );
    }
}
// A word which has no extension at a given depth is excluded at every
// greater depth too. Stop at the first admissible branch at the target.
fn reach(tab: &Inverse, d: &[Layer], a: &mut Row, j: usize, b: &Front, visits: &mut u64) -> usize {
    if j == 0 {
        return 6;
    }
    let mut best = 6 - j;
    for v in 0..19u8 {
        let g = extend(tab, b, v);
        if g.iter().all(|&x| x == 0) {
            continue;
        }
        *visits += 1;
        a[j - 1] = v;
        if possible(&a[j - 1..16], 0, d) {
            best = best.max(reach(tab, d, a, j - 1, &g, visits));
            if best == 6 {
                return best;
            }
        }
    }
    best
}
fn census(ds: &[u64], tab: &Inverse, d: &[Layer]) {
    let last = end(tab);
    let mut depth = vec![];
    let mut count = [0; 7];
    let mut visits = 0;
    for (i, &k) in ds.iter().enumerate() {
        let mut a = [0; 56];
        digits(k, &mut a[6..16]);
        let mut f = last;
        for &v in a[6..16].iter().rev() {
            f = extend(tab, &f, v);
        }
        if f.iter().all(|&x| x == 0) {
            depth.push(-1);
            continue;
        }
        let level = reach(tab, d, &mut a, 6, &f, &mut visits);
        depth.push(level as i32);
        for c in &mut count[..=level] {
            *c += 1;
        }
        if i % 512 == 511 {
            eprintln!("completed {} suffixes, {visits} extensions", i + 1);
        }
    }
    println!("{{\"surviving\":{count:?},\"visits\":{visits},\"depth\":{depth:?}}}");
}
// Sample complete exterior words, stratified by the ten terminal entries.
// This pass does not give exclusions where it reaches the quota.
struct Sweep<'a> {
    idx: &'a Index,
    layers: &'a [Layer],
    tab: &'a Inverse,
    seen: Vec<u64>,
    serial: u64,
    hist: [[u64; 25]; 7],
    reached: [usize; 7],
    complete: [usize; 7],
    best: [Row; 7],
    max: [usize; 7],
    quota: usize,
    ranges: Vec<[usize; 7]>,
}
impl Sweep<'_> {
    fn walk(&mut self, tail: &mut Row, j: usize, front: &Front, got: &mut [usize; 7]) {
        let d = 6 - j;
        if d >= 2 && got[d] < self.quota {
            self.serial += 1;
            let mut x = [0; 56];
            let n = 21 + d;
            x[11..n].copy_from_slice(&tail[j..16]);
            let mut lists = vec![];
            let mut size = 0;
            for (z, &ws) in front.iter().enumerate() {
                for w in bits(ws) {
                    let list = &self.idx.lists[48 * z + w];
                    if list.is_empty() {
                        continue;
                    }
                    size += list.len();
                    lists.push((size, list));
                }
            }
            // Coprime stride covers every index if a block runs out of words.
            if size > 0 {
                let mut k = code(&tail[6..16]) as usize % size;
                let mut stride = (size * 61803 / 100000).max(1);
                while gcd(stride, size) != 1 {
                    stride += 1;
                }
                for _ in 0..size {
                    let (end, list) = lists[lists.partition_point(|(e, _)| *e <= k)];
                    let i = list[k + list.len() - end] as usize;
                    k = (k + stride) % size;
                    if self.seen[i] == self.serial {
                        continue;
                    }
                    self.seen[i] = self.serial;
                    x[..11].copy_from_slice(&self.idx.words[i]);
                    let old = self.hist[d];
                    replay(&x[..n], self.layers, &mut self.hist[d]);
                    if self.max[d] < 24 && self.hist[d][self.max[d] + 1] != old[self.max[d] + 1] {
                        self.max[d] = (0..=24).rev().find(|&r| old[r] != self.hist[d][r]).unwrap();
                        self.best[d] = x;
                    }
                    got[d] += 1;
                    if got[d] == self.quota {
                        break;
                    }
                }
            }
        }
        if j == 0 {
            return;
        }
        let start = if d == 0 { TILE[1] } else { TILE[(49 - d) % 12] };
        for t in 0..19 {
            if got[(d + 1).max(2)..].iter().all(|&k| k == self.quota) {
                return;
            }
            let v = (t + start) % 19;
            let next = extend(self.tab, front, v);
            if next.iter().all(|&v| v == 0) {
                continue;
            }
            tail[j - 1] = v;
            if possible(&tail[j - 1..16], 0, self.layers) {
                self.walk(tail, j - 1, &next, got);
            }
        }
    }
    fn run(&mut self, ds: &[u64]) {
        let last = end(self.tab);
        for (i, &k) in ds.iter().enumerate() {
            let mut a = [0; 56];
            digits(k, &mut a[6..16]);
            let mut b = last;
            for &v in a[6..16].iter().rev() {
                b = extend(self.tab, &b, v);
            }
            let mut got = [0; 7];
            if b.iter().any(|&m| m != 0) {
                self.walk(&mut a, 6, &b, &mut got);
            }
            for d in 2..=6 {
                self.reached[d] += (got[d] > 0) as usize;
                self.complete[d] += (got[d] < self.quota) as usize;
            }
            self.ranges.push(got);
            if i % 512 == 511 {
                eprintln!("sampled {} suffixes", i + 1);
            }
        }
        for d in 2..=6 {
            println!("{{\"n\":{},\"quota\":{},\"reached\":{},\"exhausted_suffixes\":{},\"hist\":{:?},\"max\":{},\"example\":{:?}}}",
                21+d,self.quota,self.reached[d],self.complete[d],self.hist[d],self.max[d],&self.best[d][..21+d]);
        }
    }
}
fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn main() {
    let (left, d) = load();
    let layers: Vec<_> = d.iter().map(|a| Layer::new(a)).collect();
    let tab = inverse();
    if std::env::args().nth(1).as_deref() == Some("census") {
        census(&d[0], &tab, &layers);
        return;
    }
    let f = end(&tab);
    eprintln!(
        "two-pair boundary {:?}",
        f.iter()
            .enumerate()
            .filter(|(_, x)| **x != 0)
            .collect::<Vec<_>>()
    );
    let idx = index(&left);
    drop(left);
    if std::env::args().nth(1).as_deref() == Some("sweep") {
        let quota = std::env::args().nth(2).unwrap().parse().unwrap();
        assert!(quota > 0);
        let mut sweep = Sweep {
            idx: &idx,
            layers: &layers,
            tab: &tab,
            seen: vec![0; N],
            serial: 0,
            hist: [[0; 25]; 7],
            reached: [0; 7],
            complete: [0; 7],
            best: [[0; 56]; 7],
            max: [0; 7],
            quota,
            ranges: vec![],
        };
        sweep.run(&d[0]);
        if let Some(f) = std::env::args().nth(3) {
            std::fs::write(f, format!("{:?}", sweep.ranges)).unwrap();
        }
        return;
    }
    for arg in std::env::args().skip(1) {
        let single = arg.starts_with('s');
        let wave = arg.starts_with('w');
        let fast = arg.starts_with('f') || wave;
        let parts: Vec<usize> = arg
            .trim_start_matches(['s', 'w', 'f'])
            .split(':')
            .map(|t| t.parse().unwrap())
            .collect();
        let n = parts[0];
        assert!((11..=27).contains(&n));
        assert!(!fast || n >= 21);
        let mut s = Search {
            n,
            index: &idx,
            layers: &layers,
            tab: &tab,
            mark: vec![0; N],
            seq: 0,
            hist: [0; 25],
            tested: 0,
            single,
            fast,
            wave,
            skipped: 0,
        };
        let start = parts.get(1).copied().unwrap_or(0);
        let stop = parts.get(2).copied().unwrap_or(d[0].len());
        assert!(start < stop && stop <= d[0].len());
        s.run(&d[0], start, stop);
    }
}
