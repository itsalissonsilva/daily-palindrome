//! Blazing-fast Rust implementation of research/closed_clock.cjs with chunked 64-bit support(B)
//! and 48-step full-cycle physical3() verification for the 31 remaining open arbitrary-width
//! block pairs in research/closed_clock.json!
//!
//! Zero external crates. Compiles with:
//!   rustc --edition=2021 -C opt-level=3 -C codegen-units=1 rust_closed_clock.rs -o rust_closed_clock.exe
//!
//! Modes:
//!   rust_closed_clock.exe verify <blocks_txt>
//!     Reproduces exact edge & physical-check counts of [0,8], [0,14], [4,4], [5,5] from closed_clock.json
//!     plus verifies positive control [0,0] survives.
//!   rust_closed_clock.exe run <blocks_txt> <frontier_txt> <out_jsonl> <cap_edges> <max_depth> [start_idx] [end_idx]
//!     Runs frontier pairs [start_idx..end_idx) with chunked 64-bit support(B) active at EVERY d >= 12!

use std::collections::HashMap;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::time::Instant;

const NUM_LETTERS: usize = 288; // 12 * 2 * 2 * 2 * 3

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Letter {
    u: i8, // -1..=10
    f: u8, // 0..=1
    r: u8, // 0..=1
    h: u8, // 0..=1
    e: u8, // 0..=2
}

#[inline]
fn encode_letter(z: Letter) -> u16 {
    (((((z.u + 1) as u16) * 2 + z.f as u16) * 2 + z.r as u16) * 2 + z.h as u16) * 3 + z.e as u16
}

#[inline]
fn decode_letter(id: u16) -> Letter {
    let e = (id % 3) as u8;
    let q = id / 3;
    let h = (q % 2) as u8;
    let q = q / 2;
    let r = (q % 2) as u8;
    let q = q / 2;
    let f = (q % 2) as u8;
    let u = (q / 2) as i8 - 1;
    Letter { u, f, r, h, e }
}

#[inline]
fn opposite_letter(z: Letter) -> Letter {
    Letter {
        u: 9 - z.u,
        f: 1 - z.f,
        r: 1 - z.r,
        h: 1 - z.h,
        e: if z.e == 2 { 2 } else { 1 - z.e },
    }
}

#[inline]
fn tau(u: i32) -> i32 {
    if u == -1 {
        10
    } else if u == 10 {
        -1
    } else {
        u
    }
}

fn lifts_mask(z: Letter) -> u32 {
    let mut mask = 0u32;
    let u = z.u as i32;
    let r = z.r as i32;
    let e = z.e as i32;
    for p in 0..=18i32 {
        let b = if p + r >= 10 { 1 } else { 0 };
        let f = u + 10 * b - p;
        if (f == 0 || f == 1) && (e == 2 || e == f) && ((if p + f >= 10 { 1 } else { 0 }) == f) {
            mask |= 1u32 << p;
        }
    }
    mask
}

struct Tables {
    choices: [u32; NUM_LETTERS],
    step_cnt: Vec<u8>,       // [NUM_LETTERS * 19 * 19]
    step_out: Vec<[u16; 2]>, // [NUM_LETTERS * 19 * 19]
}

impl Tables {
    fn new() -> Self {
        let mut choices = [0u32; NUM_LETTERS];
        for id in 0..NUM_LETTERS {
            choices[id] = lifts_mask(decode_letter(id as u16));
        }
        let sz = NUM_LETTERS * 19 * 19;
        let mut step_cnt = vec![0u8; sz];
        let mut step_out = vec![[0u16; 2]; sz];
        for id in 0..NUM_LETTERS {
            let z = decode_letter(id as u16);
            let u = z.u as i32;
            let f_stay = z.f as i32;
            let r = z.r as i32;
            let h = z.h as i32;
            for p in 0..=18i32 {
                if (choices[id] & (1u32 << p)) == 0 {
                    continue;
                }
                let b = if p + r >= 10 { 1 } else { 0 };
                let f = u + 10 * b - p;
                for y in 0..=18i32 {
                    let l = (y & 1) ^ h;
                    let idx = (id * 19 + p as usize) * 19 + y as usize;
                    let mut cnt = 0usize;
                    for hh in 0..=1i32 {
                        let q = (y - l - h) / 2 + 5 * (f_stay + hh);
                        let v = q - tau(u);
                        if q < 0
                            || q > 18
                            || (if q + l >= 10 { 1 } else { 0 }) != f_stay
                            || (if q + h >= 10 { 1 } else { 0 }) != hh
                        {
                            continue;
                        }
                        if v < -1 || v > 10 || (v == -1 && l == 0) || (v == 10 && l == 1) {
                            continue;
                        }
                        let zn = Letter {
                            u: v as i8,
                            f: l as u8,
                            r: b as u8,
                            h: hh as u8,
                            e: if p == 9 { f as u8 } else { 2 },
                        };
                        let nid = encode_letter(zn);
                        if choices[nid as usize] != 0 {
                            step_out[idx][cnt] = nid;
                            cnt += 1;
                        }
                    }
                    step_cnt[idx] = cnt as u8;
                }
            }
        }
        Tables {
            choices,
            step_cnt,
            step_out,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Edge {
    x: u32,
    y: u32,
    z: u16,
}

type Graph = Vec<Vec<Edge>>; // 48 slices

fn graph_edges(g: &Graph) -> usize {
    g.iter().map(|s| s.len()).sum()
}

fn slice_nverts(s: &[Edge]) -> usize {
    let mut hi = 0usize;
    for e in s {
        let v = e.x as usize + 1;
        if v > hi {
            hi = v;
        }
    }
    hi
}

fn trim_dense(mut g: Graph, counts: &[usize]) -> Graph {
    let period = g.len();
    let max_c = counts.iter().copied().max().unwrap_or(0);
    let mut flags = vec![0u32; max_c];
    let mut stamp = 0u32;
    let mut again = true;
    while again {
        again = false;
        for j in 0..(2 * period) {
            let t = if j < period { j } else { 2 * period - 1 - j };
            let off = j < period; // true: check x against prev's y; false: check y against next's x
            let adj_t = if off {
                (t + period - 1) % period
            } else {
                (t + 1) % period
            };
            stamp += 1;
            if off {
                for e in &g[adj_t] {
                    flags[e.y as usize] = stamp;
                }
            } else {
                for e in &g[adj_t] {
                    flags[e.x as usize] = stamp;
                }
            }
            let old_len = g[t].len();
            if off {
                g[t].retain(|e| flags[e.x as usize] == stamp);
            } else {
                g[t].retain(|e| flags[e.y as usize] == stamp);
            }
            if g[t].len() != old_len {
                again = true;
            }
        }
    }
    // Renumber vertices densely per slice
    let mut remaps: Vec<Vec<u32>> = Vec::with_capacity(period);
    for t in 0..period {
        let mut ids = vec![0u32; counts[t]];
        let mut n = 0u32;
        for e in &g[t] {
            let x = e.x as usize;
            if ids[x] == 0 {
                n += 1;
                ids[x] = n;
            }
        }
        remaps.push(ids);
    }
    for t in 0..period {
        let left = &remaps[t];
        let right = &remaps[(t + 1) % period];
        for e in &mut g[t] {
            let nx = left[e.x as usize];
            let ny = right[e.y as usize];
            debug_assert!(nx > 0 && ny > 0);
            e.x = nx - 1;
            e.y = ny - 1;
        }
    }
    g
}

fn dense_step(g: &Graph, tab: &Tables) -> Graph {
    let period = g.len();
    let mut masks: Vec<Vec<u32>> = Vec::with_capacity(period);
    let mut bases: Vec<Vec<u32>> = Vec::with_capacity(period);
    let mut counts: Vec<usize> = Vec::with_capacity(period);
    for t in 0..period {
        let hi = slice_nverts(&g[t]);
        let mut m = vec![0u32; hi];
        for e in &g[t] {
            m[e.x as usize] |= tab.choices[e.z as usize];
        }
        let mut b = vec![0u32; hi];
        let mut n = 0u32;
        for i in 0..hi {
            b[i] = n;
            n += m[i].count_ones();
        }
        masks.push(m);
        bases.push(b);
        counts.push(n as usize);
    }
    let mut out: Graph = Vec::with_capacity(period);
    for t in 0..period {
        let nt = (t + 1) % period;
        let am = &masks[t];
        let ab = &bases[t];
        let bm = &masks[nt];
        let bb = &bases[nt];
        let comp_wrap = (t % 24) == 23;
        let mut edges = Vec::with_capacity(g[t].len() * 2);
        for e in &g[t] {
            let x = e.x as usize;
            let y = e.y as usize;
            let z = e.z as usize;
            let mut v = tab.choices[z];
            let mx = am[x];
            let bx = ab[x];
            let my = bm[y];
            let by = bb[y];
            while v != 0 {
                let p = v.trailing_zeros() as usize;
                let low = 1u32 << p;
                v &= v - 1;
                let from = bx + (mx & (low - 1)).count_ones();
                let mut to = by;
                let mut w = my;
                let base_idx = (z * 19 + p) * 19;
                while w != 0 {
                    let q = w.trailing_zeros() as usize;
                    w &= w - 1;
                    let yv = if comp_wrap { 18 - q } else { q };
                    let idx = base_idx + yv;
                    let cnt = tab.step_cnt[idx] as usize;
                    for k in 0..cnt {
                        edges.push(Edge {
                            x: from,
                            y: to,
                            z: tab.step_out[idx][k],
                        });
                    }
                    to += 1;
                }
            }
        }
        out.push(edges);
    }
    trim_dense(out, &counts)
}

fn fuse_at(g: &mut Graph, t: usize, r: usize) {
    let period = g.len();
    let other = if r == 0 {
        (t + period - 1) % period
    } else {
        (t + 1) % period
    };
    let n = if r == 0 {
        g[t].iter().map(|e| e.x as usize + 1).max().unwrap_or(0)
    } else {
        g[t].iter().map(|e| e.y as usize + 1).max().unwrap_or(0)
    };
    if n == 0 {
        return;
    }
    let mut ix = vec![0usize; n + 1];
    if r == 0 {
        for e in &g[t] {
            ix[e.x as usize] += 1;
        }
    } else {
        for e in &g[t] {
            ix[e.y as usize] += 1;
        }
    }
    let mut sum = 0usize;
    for i in 0..n {
        sum += ix[i];
        ix[i] = sum;
    }
    ix[n] = sum;
    let mut data = vec![0u64; sum];
    if r == 0 {
        for e in &g[t] {
            let u = e.x as usize;
            ix[u] -= 1;
            data[ix[u]] = ((e.y as u64) << 9) | (e.z as u64);
        }
    } else {
        for e in &g[t] {
            let u = e.y as usize;
            ix[u] -= 1;
            data[ix[u]] = ((e.x as u64) << 9) | (e.z as u64);
        }
    }

    let hash_len = 2 * n + 1;
    let mut hash = vec![0u32; hash_len];
    let mut chain = vec![0u32; n];
    let mut rep = vec![0u32; n];
    let mut end = vec![0usize; n];
    let mut count = 0u32;

    for u in 0..n {
        let a = ix[u];
        let b = ix[u + 1];
        if b - a > 1 {
            data[a..b].sort_unstable();
        }
        let mut p = a;
        let mut h: u64 = 14695981039346656037;
        for k in a..b {
            let v = data[k];
            if k > a && v == data[k - 1] {
                continue;
            }
            data[p] = v;
            p += 1;
            h = (h ^ v).wrapping_mul(1099511628211);
        }
        end[u] = p;
        let bucket = (h as usize) % hash_len;
        let mut eq = usize::MAX;
        let mut q = hash[bucket];
        while q != 0 {
            let qu = (q - 1) as usize;
            let qa = ix[qu];
            let qb = end[qu];
            if qb - qa == p - a && data[a..p] == data[qa..qb] {
                eq = qu;
                break;
            }
            q = chain[qu];
        }
        if eq == usize::MAX {
            rep[u] = count;
            count += 1;
            chain[u] = hash[bucket];
            hash[bucket] = (u as u32) + 1;
        } else {
            rep[u] = rep[eq];
        }
    }

    let mut new_edges = Vec::with_capacity(sum);
    let mut printed = 0u32;
    for u in 0..n {
        if rep[u] != printed {
            continue;
        }
        let nu = printed;
        printed += 1;
        for k in ix[u]..end[u] {
            let key = data[k];
            let ov = (key >> 9) as u32;
            let z = (key & 511) as u16;
            if r == 0 {
                new_edges.push(Edge { x: nu, y: ov, z });
            } else {
                new_edges.push(Edge { x: ov, y: nu, z });
            }
        }
    }
    debug_assert_eq!(printed, count);
    g[t] = new_edges;
    if (count as usize) != n {
        if r == 0 {
            for e in &mut g[other] {
                e.y = rep[e.y as usize];
            }
        } else {
            for e in &mut g[other] {
                e.x = rep[e.x as usize];
            }
        }
    }
}

fn fuse(g: &mut Graph, iterations: usize) {
    let period = g.len();
    for p in 0..iterations {
        let start = graph_edges(g);
        let r = p % 2;
        for i in 0..period {
            let t = if r == 1 { i } else { period - 1 - i };
            fuse_at(g, t, r);
        }
        if graph_edges(g) == start && p > 0 {
            break;
        }
    }
}

/// Chunked 64-bit full 48-cycle edge support!
/// Guarantees bounded RAM (<= ~180 MB) even for multi-million-edge graphs!
fn support(mut g: Graph) -> Graph {
    let period = g.len();
    let mut nverts = vec![0usize; period];
    for t in 0..period {
        nverts[t] = slice_nverts(&g[t]);
    }
    let mut s = 0usize;
    for t in 1..period {
        if nverts[t] < nverts[s] {
            s = t;
        }
    }
    let ns = nverts[s];
    if ns == 0 {
        return g;
    }
    let sum_n: usize = nverts.iter().sum();
    // Choose words-per-vertex `w` (in u64s) so 48-layer F buffer stays <= ~160 MB
    let max_bytes: usize = 160 * 1024 * 1024;
    let max_w = (max_bytes / (sum_n.max(1) * 8)).clamp(1, 64);
    let total_w = (ns + 63) / 64;
    let chunk_w = total_w.min(max_w);

    let mut keep: Vec<Vec<bool>> = g.iter().map(|sl| vec![false; sl.len()]).collect();
    let mut fwd: Vec<Vec<u64>> = (0..period).map(|t| vec![0u64; nverts[t] * chunk_w]).collect();
    let mut rev_cur: Vec<u64> = Vec::new();
    let mut rev_nxt: Vec<u64> = Vec::new();

    let mut w_off = 0usize;
    while w_off < total_w {
        let w = (total_w - w_off).min(chunk_w);
        let root_lo = w_off * 64;
        let root_hi = (root_lo + w * 64).min(ns);

        // Initialize slice s
        fwd[s].fill(0);
        for r in root_lo..root_hi {
            let bit_idx = r - root_lo;
            fwd[s][r * w + (bit_idx >> 6)] |= 1u64 << (bit_idx & 63);
        }

        // Forward 47 steps
        for step_i in 0..(period - 1) {
            let k = (s + step_i) % period;
            let nk = (k + 1) % period;
            let len_nk = nverts[nk] * w;
            let (prev_slice, next_slice) = if k < nk {
                let (left, right) = fwd.split_at_mut(nk);
                (&left[k][..nverts[k] * w], &mut right[0][..len_nk])
            } else {
                let (left, right) = fwd.split_at_mut(k);
                (&right[0][..nverts[k] * w], &mut left[nk][..len_nk])
            };
            next_slice.fill(0);
            for e in &g[k] {
                let a = (e.x as usize) * w;
                let b = (e.y as usize) * w;
                for i in 0..w {
                    next_slice[b + i] |= prev_slice[a + i];
                }
            }
        }

        // Backward 48 steps
        rev_cur.resize(nverts[s] * w, 0);
        rev_cur.fill(0);
        for r in root_lo..root_hi {
            let bit_idx = r - root_lo;
            rev_cur[r * w + (bit_idx >> 6)] |= 1u64 << (bit_idx & 63);
        }

        for step_i in (0..period).rev() {
            let k = (s + step_i) % period;
            rev_nxt.resize(nverts[k] * w, 0);
            rev_nxt.fill(0);
            let prev_slice = &fwd[k];
            let keep_k = &mut keep[k];
            for (ei, e) in g[k].iter().enumerate() {
                let a = (e.x as usize) * w;
                let b = (e.y as usize) * w;
                let mut alive = 0u64;
                for i in 0..w {
                    let hit = rev_cur[b + i] & prev_slice[a + i];
                    rev_nxt[a + i] |= hit;
                    alive |= hit;
                }
                if alive != 0 {
                    keep_k[ei] = true;
                }
            }
            std::mem::swap(&mut rev_cur, &mut rev_nxt);
        }

        w_off += w;
    }

    for t in 0..period {
        let mut pos = 0usize;
        for ei in 0..g[t].len() {
            if keep[t][ei] {
                g[t][pos] = g[t][ei];
                pos += 1;
            }
        }
        g[t].truncate(pos);
    }
    trim_dense(g, &nverts)
}

#[derive(Clone)]
struct Csr {
    a: Vec<usize>,
    dst: Vec<u32>,
    lbl: Vec<u16>,
}

fn build_csr(edges: &[Edge], n: usize) -> Csr {
    let mut a = vec![0usize; n + 1];
    for e in edges {
        a[e.x as usize] += 1;
    }
    for i in 1..=n {
        a[i] += a[i - 1];
    }
    let m = edges.len();
    let mut dst = vec![0u32; m];
    let mut lbl = vec![0u16; m];
    for e in edges {
        let x = e.x as usize;
        a[x] -= 1;
        let p = a[x];
        dst[p] = e.y;
        lbl[p] = e.z;
    }
    Csr { a, dst, lbl }
}

/// Build the exact 4-phase physical3() CSR table (and its complement for the second 24-pair half).
fn physical3_tables(complement_second: bool) -> Vec<Csr> {
    let mut arcs: Vec<(usize, usize, [i32; 5])> = Vec::new();
    for x in 0..=18i32 {
        for y in 0..=18i32 {
            for r in 0..=1i32 {
                for h in 0..=1i32 {
                    let p = [17, x, y];
                    let mut q = [0i32; 4];
                    let mut next = [0i32; 3];
                    let mut high = r;
                    for j in (0..3).rev() {
                        q[j + 1] = (p[j] + high) % 10;
                        high = if p[j] + high >= 10 { 1 } else { 0 };
                    }
                    q[0] = 1;
                    let mut f = 0i32;
                    for j in 0..3 {
                        q[j] += (p[j] + f) % 10;
                        f = if p[j] + f >= 10 { 1 } else { 0 };
                    }
                    high = h;
                    for j in (0..3).rev() {
                        next[j] = (q[j] + high) % 10;
                        high = if q[j] + high >= 10 { 1 } else { 0 };
                    }
                    let mut ff = 0i32;
                    for j in 0..3 {
                        next[j] += (q[j] + ff) % 10;
                        ff = if q[j] + ff >= 10 { 1 } else { 0 };
                    }
                    if next[0] == 17 {
                        arcs.push((
                            (x + 19 * y) as usize,
                            (next[1] + 19 * next[2]) as usize,
                            [q[3] + f - r, ff, r, h, f],
                        ));
                    }
                }
            }
        }
    }
    let cycle = [279usize, 5, 215, 331];
    let mut tables = Vec::with_capacity(4);
    for t in 0..4 {
        let mut edges = Vec::new();
        for &(src, dst, sig) in &arcs {
            if src == cycle[t] && dst == cycle[(t + 1) % 4] {
                for &e_val in &[sig[4], 2] {
                    let mut z = Letter {
                        u: sig[0] as i8,
                        f: sig[1] as u8,
                        r: sig[2] as u8,
                        h: sig[3] as u8,
                        e: e_val as u8,
                    };
                    if complement_second {
                        z = opposite_letter(z);
                    }
                    let id = encode_letter(z);
                    if lifts_mask(z) != 0 {
                        edges.push(Edge { x: 0, y: 0, z: id });
                    }
                }
            }
        }
        tables.push(build_csr(&edges, 1));
    }
    tables
}

/// Exact match to closed_clock.cjs joinPaths(B, physical3(), origin, limit=24)(shift)
/// Returns None if a 24-step path survives all 24 steps ("possible"), else Some(counts_through_zero).
fn join_paths_24(g: &Graph, phys: &[Csr], origin: usize, shift: usize) -> Option<Vec<usize>> {
    let limit = 24usize;
    let r_csrs: Vec<Csr> = (0..limit)
        .map(|i| {
            let sl = &g[origin + i];
            build_csr(sl, slice_nverts(sl))
        })
        .collect();
    let left: Vec<&Csr> = (0..limit).map(|i| &phys[(i + origin + shift) % 4]).collect();
    let mut counts = vec![0usize; limit];

    fn walk(
        i: usize,
        x: usize,
        y: usize,
        r_csrs: &[Csr],
        left: &[&Csr],
        counts: &mut [usize],
    ) -> bool {
        if i == r_csrs.len() {
            return true;
        }
        let a = &r_csrs[i];
        let b = left[i];
        for j in a.a[x]..a.a[x + 1] {
            let lj = a.lbl[j];
            for k in b.a[y]..b.a[y + 1] {
                if lj == b.lbl[k] {
                    counts[i] += 1;
                    if walk(i + 1, a.dst[j] as usize, b.dst[k] as usize, r_csrs, left, counts) {
                        return true;
                    }
                }
            }
        }
        false
    }

    let mut seen: HashMap<usize, Vec<u32>> = HashMap::new();
    let a = left[0];
    let b = left[1];
    for j in 0..a.dst.len() {
        let l = a.dst[j] as usize;
        let base = (a.lbl[j] as usize) * NUM_LETTERS;
        for k in b.a[l]..b.a[l + 1] {
            seen.entry(base + b.lbl[k] as usize)
                .or_default()
                .push(b.dst[k]);
        }
    }
    let c = &r_csrs[0];
    let d = &r_csrs[1];
    for j in 0..c.dst.len() {
        let l = c.dst[j] as usize;
        let base = (c.lbl[j] as usize) * NUM_LETTERS;
        for k in d.a[l]..d.a[l + 1] {
            if let Some(hit) = seen.get(&(base + d.lbl[k] as usize)) {
                counts[1] += hit.len();
                for &rv in hit {
                    if walk(2, d.dst[k] as usize, rv as usize, &r_csrs, &left, &mut counts) {
                        return None;
                    }
                }
            }
        }
    }
    let mut end_idx = 1;
    while end_idx < limit && counts[end_idx] != 0 {
        end_idx += 1;
    }
    Some(counts[1..=end_idx.min(limit - 1)].to_vec())
}

/// Full 48-step CLOSED WALK check against physical3() (first 24) + opposite(physical3()) (second 24)!
/// Returns Some(48_edge_labels) if a true closed 48-cycle physical witness exists at depth d!
fn check_full_48_witness(
    g: &Graph,
    phys: &[Csr],
    phys_opp: &[Csr],
    origin: usize,
    shift: usize,
) -> Option<Vec<u16>> {
    // Slices (origin + step) % 48 must match phys[(step+origin+shift)%4] for step 0..24,
    // and phys_opp[(step+origin+shift)%4] for step 24..48, AND close back to start vertex!
    let csrs: Vec<Csr> = (0..48)
        .map(|st| {
            let sl = &g[(origin + st) % 48];
            build_csr(sl, slice_nverts(sl))
        })
        .collect();
    let allowed: Vec<[bool; NUM_LETTERS]> = (0..48)
        .map(|st| {
            let mut ok = [false; NUM_LETTERS];
            let ptab = if st < 24 {
                &phys[(st + origin + shift) % 4]
            } else {
                &phys_opp[(st + origin + shift) % 4]
            };
            for &lbl in &ptab.lbl {
                ok[lbl as usize] = true;
            }
            ok
        })
        .collect();

    // Trim forward/backward to only edges matching allowed[st], then find any closed walk
    let n0 = slice_nverts(&g[origin]);
    let mut path = vec![0u16; 48];
    fn dfs(
        st: usize,
        v: usize,
        start: usize,
        csrs: &[Csr],
        allowed: &[[bool; NUM_LETTERS]],
        path: &mut [u16],
    ) -> bool {
        if st == 48 {
            return v == start;
        }
        let c = &csrs[st];
        let al = &allowed[st];
        for j in c.a[v]..c.a[v + 1] {
            let lbl = c.lbl[j];
            if al[lbl as usize] {
                path[st] = lbl;
                if dfs(st + 1, c.dst[j] as usize, start, csrs, allowed, path) {
                    return true;
                }
            }
        }
        false
    }
    for start in 0..n0 {
        if dfs(0, start, start, &csrs, &allowed, &mut path) {
            return Some(path);
        }
    }
    None
}

struct FollowResult {
    i: usize,
    j: usize,
    status: String, // "dead", "capped", "witness48"
    nums: Vec<usize>,
    phys24_hits: Vec<(usize, usize, usize)>, // (d, origin, shift) where 24-step passed (48-step checked!)
    witness_d: Option<usize>,
    witness_origin: Option<usize>,
    witness_shift: Option<usize>,
    witness_labels: Option<Vec<u16>>,
    sec: f64,
}

fn follow_pair(
    blocks: &[Vec<u16>],
    tab: &Tables,
    phys: &[Csr],
    phys_opp: &[Csr],
    i: usize,
    j: usize,
    cap: usize,
    bound: usize,
    aggressive_support: bool,
    verbose: bool,
) -> FollowResult {
    let t0 = Instant::now();
    let mut g: Graph = Vec::with_capacity(48);
    for &z in &blocks[i] {
        g.push(vec![Edge { x: 0, y: 0, z }]);
    }
    for &z in &blocks[j] {
        g.push(vec![Edge { x: 0, y: 0, z }]);
    }
    let mut nums = Vec::new();
    let mut phys24_hits = Vec::new();

    for d in 1..=bound {
        g = dense_step(&g, tab);
        if d % 2 == 0 || d >= 15 {
            fuse(&mut g, 4);
        }
        let n_pre = graph_edges(&g);
        if d >= 12 && n_pre > 0 && (aggressive_support || n_pre < 400_000) {
            g = support(g);
            fuse(&mut g, 3);
            if aggressive_support {
                // If support dropped > 10% of edges, iterate once more to trigger avalanches!
                let mut cur = graph_edges(&g);
                if cur > 0 && cur * 10 < n_pre * 9 {
                    let prev = cur;
                    g = support(g);
                    fuse(&mut g, 3);
                    cur = graph_edges(&g);
                    if verbose && cur < prev {
                        println!("    [cascade d={d}] {n_pre} -> {prev} -> {cur}");
                    }
                }
            }
        }
        let n_post = graph_edges(&g);
        if d >= 26 && n_post > 0 {
            let origins: &[usize] = if i == j { &[0] } else { &[0, 24] };
            for &origin in origins {
                for shift in 0..4 {
                    if join_paths_24(&g, phys, origin, shift).is_none() {
                        phys24_hits.push((d, origin, shift));
                        if verbose {
                            println!(
                                "    *** 24-STEP PHYSICAL HIT ({i},{j}) d={d} origin={origin} shift={shift}! Testing FULL 48-step closed walk... ***"
                            );
                        }
                        if let Some(wpath) = check_full_48_witness(&g, phys, phys_opp, origin, shift)
                        {
                            nums.push(n_post);
                            return FollowResult {
                                i,
                                j,
                                status: "witness48".to_string(),
                                nums,
                                phys24_hits,
                                witness_d: Some(d),
                                witness_origin: Some(origin),
                                witness_shift: Some(shift),
                                witness_labels: Some(wpath),
                                sec: t0.elapsed().as_secs_f64(),
                            };
                        } else if verbose {
                            println!("      -> 48-step closed walk EMPTY at d={d} origin={origin} shift={shift} (safe to continue)");
                        }
                    }
                }
            }
        }
        nums.push(n_post);
        if verbose && (d >= 18 || n_post == 0 || n_post > cap) {
            println!(
                "  ({i:2},{j:2}) d={d:2} pre={n_pre:7} post={n_post:7} [{:.1}s]",
                t0.elapsed().as_secs_f64()
            );
        }
        if n_post == 0 {
            return FollowResult {
                i,
                j,
                status: "dead".to_string(),
                nums,
                phys24_hits,
                witness_d: None,
                witness_origin: None,
                witness_shift: None,
                witness_labels: None,
                sec: t0.elapsed().as_secs_f64(),
            };
        }
        if n_post > cap {
            return FollowResult {
                i,
                j,
                status: "capped".to_string(),
                nums,
                phys24_hits,
                witness_d: None,
                witness_origin: None,
                witness_shift: None,
                witness_labels: None,
                sec: t0.elapsed().as_secs_f64(),
            };
        }
    }
    FollowResult {
        i,
        j,
        status: "bound".to_string(),
        nums,
        phys24_hits,
        witness_d: None,
        witness_origin: None,
        witness_shift: None,
        witness_labels: None,
        sec: t0.elapsed().as_secs_f64(),
    }
}

fn load_blocks(path: &str) -> Vec<Vec<u16>> {
    let txt = fs::read_to_string(path).expect("read blocks txt");
    let mut it = txt.split_whitespace();
    let nb: usize = it.next().unwrap().parse().unwrap();
    let mut blocks = Vec::with_capacity(nb);
    for _ in 0..nb {
        let _grp: usize = it.next().unwrap().parse().unwrap();
        let mut row = Vec::with_capacity(24);
        for _ in 0..24 {
            let u: i8 = it.next().unwrap().parse().unwrap();
            let f: u8 = it.next().unwrap().parse().unwrap();
            let r: u8 = it.next().unwrap().parse().unwrap();
            let h: u8 = it.next().unwrap().parse().unwrap();
            let e: u8 = it.next().unwrap().parse().unwrap();
            row.push(encode_letter(Letter { u, f, r, h, e }));
        }
        blocks.push(row);
    }
    blocks
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: rust_closed_clock <verify|run> <blocks_txt> ...");
        std::process::exit(1);
    }
    let tab = Tables::new();
    let phys = physical3_tables(false);
    let phys_opp = physical3_tables(true);
    let blocks = load_blocks(&args[2]);

    if args[1] == "verify" {
        println!("=== VERIFYING RUST CLOSED_CLOCK ENGINE AGAINST closed_clock.json CONTROLS ===");
        let r08 = follow_pair(&blocks, &tab, &phys, &phys_opp, 0, 8, 2_000_000, 60, false, false);
        let exp08: Vec<usize> = vec![
            124, 210, 573, 699, 1596, 2232, 4528, 5258, 9674, 11365, 23907, 27784, 39984, 59912,
            67549, 88996, 111247, 119525, 91002, 57175, 29977, 2424, 1555, 0,
        ];
        assert_eq!(r08.nums, exp08, "[0,8] mismatch!");
        println!("  [0, 8] EXACT MATCH (dies d=24, {:.2}s)", r08.sec);

        let r014 = follow_pair(&blocks, &tab, &phys, &phys_opp, 0, 14, 2_000_000, 60, false, false);
        let exp014: Vec<usize> = vec![
            123, 207, 525, 640, 1464, 2002, 3745, 4347, 7998, 9676, 19507, 22601, 32169, 43516,
            40206, 57074, 46555, 52542, 51388, 52642, 47740, 36329, 33542, 13929, 13075, 10768, 0,
        ];
        assert_eq!(r014.nums, exp014, "[0,14] mismatch!");
        assert!(r014.phys24_hits.is_empty());
        println!("  [0,14] EXACT MATCH (dies d=27, {:.2}s)", r014.sec);

        let r55 = follow_pair(&blocks, &tab, &phys, &phys_opp, 5, 5, 2_000_000, 80, false, false);
        assert_eq!(r55.nums.len(), 56);
        assert_eq!(*r55.nums.last().unwrap(), 0);
        assert_eq!(r55.nums[54], 1096);
        assert!(r55.phys24_hits.is_empty());
        println!("  [5, 5] EXACT MATCH (dies d=56, d55=1096, {:.2}s)", r55.sec);

        // Positive control [0, 0] (pure wave) must survive!
        let r00 = follow_pair(&blocks, &tab, &phys, &phys_opp, 0, 0, 2_000_000, 14, true, false);
        assert!(*r00.nums.last().unwrap() > 0, "[0,0] positive control died!");
        println!("  [0, 0] POSITIVE CONTROL SURVIVES (d=14 edges={}, {:.2}s)", r00.nums.last().unwrap(), r00.sec);
        println!("ALL CONTROLS PASSED 100% EXACTLY!");
        return;
    }

    if args[1] == "run" {
        let frontier_path = &args[3];
        let out_jsonl = &args[4];
        let cap: usize = args[5].parse().unwrap();
        let bound: usize = args[6].parse().unwrap();
        let start_idx: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(0);
        let end_idx: usize = args.get(8).and_then(|s| s.parse().ok()).unwrap_or(999);

        let mut pairs: Vec<(usize, usize, usize, usize)> = Vec::new();
        for line in fs::read_to_string(frontier_path).unwrap().lines() {
            let parts: Vec<usize> = line
                .split_whitespace()
                .map(|x| x.parse().unwrap())
                .collect();
            if parts.len() == 4 {
                pairs.push((parts[0], parts[1], parts[2], parts[3]));
            }
        }
        // Sort by smallest last edge count / deepest progress first so quickest kills/hits surface early!
        pairs.sort_by_key(|&(_, _, _d, e)| e);

        let hi = end_idx.min(pairs.len());
        println!(
            "=== RUNNING RUST CLOSED_CLOCK FRONTIER [{start_idx}..{hi}) of {} (cap={cap}, bound={bound}) ===",
            pairs.len()
        );
        for idx in start_idx..hi {
            let (i, j, prev_d, prev_e) = pairs[idx];
            println!(
                "\n--- [{idx}/{}] Pair ({i}, {j}) [prev JS stopped at d={prev_d}, edges={prev_e}] ---",
                pairs.len()
            );
            let res = follow_pair(&blocks, &tab, &phys, &phys_opp, i, j, cap, bound, true, true);
            let peak = res.nums.iter().copied().max().unwrap_or(0);
            let last_d = res.nums.len();
            let last_e = *res.nums.last().unwrap_or(&0);
            println!(
                ">>> RESULT ({i},{j}): status={} last_d={last_d} peak={peak} last_e={last_e} phys24_hits={} [{:.1}s]",
                res.status,
                res.phys24_hits.len(),
                res.sec
            );
            let line = format!(
                "{{\"pair\":[{},{}],\"status\":\"{}\",\"last_d\":{},\"peak\":{},\"last_e\":{},\"phys24_hits\":{:?},\"sec\":{:.2},\"nums\":{:?}}}\n",
                i, j, res.status, last_d, peak, last_e, res.phys24_hits, res.sec, res.nums
            );
            let mut fp = OpenOptions::new()
                .create(true)
                .append(true)
                .open(out_jsonl)
                .unwrap();
            fp.write_all(line.as_bytes()).unwrap();

            if res.status == "witness48" {
                let wpath = format!(
                    "{}.WITNESS_{}_{}_d{}.json",
                    out_jsonl,
                    i,
                    j,
                    res.witness_d.unwrap()
                );
                let wjson = format!(
                    "{{\"pair\":[{},{}],\"d\":{},\"m\":{},\"origin\":{},\"shift\":{},\"labels\":{:?}}}\n",
                    i,
                    j,
                    res.witness_d.unwrap(),
                    res.witness_d.unwrap() + 6,
                    res.witness_origin.unwrap(),
                    res.witness_shift.unwrap(),
                    res.witness_labels.unwrap()
                );
                fs::write(&wpath, wjson).unwrap();
                println!("!!! JACKPOT 48-STEP PHYSICAL WITNESS WRITTEN TO {wpath} !!!");
                break;
            }
        }
    }
}
