use std::env;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

const SLICE_COUNT: usize = 48;
const MAX_VERTS: usize = (1 << 28) - 1;

#[inline(always)]
fn pack_edge(src: u32, dst: u32, lbl: u32) -> u64 {
    ((src as u64) << 35) | ((dst as u64) << 7) | (lbl as u64)
}

#[inline(always)]
fn edge_src(e: u64) -> usize {
    (e >> 35) as usize
}

#[inline(always)]
fn edge_dst(e: u64) -> usize {
    ((e >> 7) & 0x0FFF_FFFF) as usize
}

#[inline(always)]
fn edge_lbl(e: u64) -> usize {
    (e & 0x7F) as usize
}

struct Model {
    mask: [u32; 128],
    ok: [u8; 128],
    ok_opp: [u8; 128],
    _opp_class: [u8; 128],
    trans: Vec<u32>, // 128 * 64
    blocks: Vec<[u8; 24]>,
    wave_control: Vec<[u8; 48]>,
}

impl Model {
    fn load(path: &str) -> Self {
        let text = fs::read_to_string(path).expect("failed to read model_data.txt");
        let mut lines = text.lines();
        let parse_u32s = |s: &str| -> Vec<u32> {
            s.split_whitespace().map(|x| x.parse::<u32>().unwrap()).collect()
        };

        let mask_v = parse_u32s(lines.next().unwrap());
        let ok_v = parse_u32s(lines.next().unwrap());
        let ok_opp_v = parse_u32s(lines.next().unwrap());
        let opp_v = parse_u32s(lines.next().unwrap());
        let trans = parse_u32s(lines.next().unwrap());
        assert_eq!(mask_v.len(), 128);
        assert_eq!(ok_v.len(), 128);
        assert_eq!(ok_opp_v.len(), 128);
        assert_eq!(opp_v.len(), 128);
        assert_eq!(trans.len(), 128 * 64);

        let mut mask = [0u32; 128];
        let mut ok = [0u8; 128];
        let mut ok_opp = [0u8; 128];
        let mut opp_class = [0u8; 128];
        for i in 0..128 {
            mask[i] = mask_v[i];
            ok[i] = ok_v[i] as u8;
            ok_opp[i] = ok_opp_v[i] as u8;
            opp_class[i] = opp_v[i] as u8;
        }

        let n_blocks: usize = lines.next().unwrap().trim().parse().unwrap();
        let mut blocks = Vec::with_capacity(n_blocks);
        for _ in 0..n_blocks {
            let row = parse_u32s(lines.next().unwrap());
            assert_eq!(row.len(), 24);
            let mut arr = [0u8; 24];
            for t in 0..24 {
                arr[t] = row[t] as u8;
            }
            blocks.push(arr);
        }

        let n_wave: usize = lines.next().unwrap().trim().parse().unwrap();
        let mut wave_control = Vec::with_capacity(n_wave);
        for _ in 0..n_wave {
            let row = parse_u32s(lines.next().unwrap());
            assert_eq!(row.len(), 48);
            let mut arr = [0u8; 48];
            for t in 0..48 {
                arr[t] = row[t] as u8;
            }
            wave_control.push(arr);
        }

        Model {
            mask,
            ok,
            ok_opp,
            _opp_class: opp_class,
            trans,
            blocks,
            wave_control,
        }
    }
}

type Graph = Vec<Vec<u64>>; // length 48

fn empty_graph() -> Graph {
    vec![Vec::new(); SLICE_COUNT]
}

fn graph_edges(g: &Graph) -> usize {
    g.iter().map(|s| s.len()).sum()
}

fn slice_vert_counts(g: &Graph) -> [usize; SLICE_COUNT] {
    let mut n = [0usize; SLICE_COUNT];
    for t in 0..SLICE_COUNT {
        let mut m = 0usize;
        for &e in &g[t] {
            let s = edge_src(e) + 1;
            if s > m {
                m = s;
            }
        }
        n[t] = m;
    }
    n
}

fn init_pair(model: &Model, i: usize, j: usize) -> Graph {
    let mut g = Vec::with_capacity(SLICE_COUNT);
    for t in 0..24 {
        g.push(vec![pack_edge(0, 0, model.blocks[i][t] as u32)]);
    }
    for t in 0..24 {
        g.push(vec![pack_edge(0, 0, model.blocks[j][t] as u32)]);
    }
    g
}

fn save_graph(g: &Graph, path: &str) {
    if let Some(parent) = Path::new(path).parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let f = File::create(path).expect("failed to create checkpoint");
    let mut w = BufWriter::new(f);
    for t in 0..SLICE_COUNT {
        let len = g[t].len() as u64;
        w.write_all(&len.to_le_bytes()).unwrap();
        for &e in &g[t] {
            w.write_all(&e.to_le_bytes()).unwrap();
        }
    }
    w.flush().unwrap();
}

fn load_graph(path: &str) -> Graph {
    let f = File::open(path).expect("failed to open checkpoint");
    let mut r = BufReader::new(f);
    let mut g = Vec::with_capacity(SLICE_COUNT);
    let mut buf = [0u8; 8];
    for _ in 0..SLICE_COUNT {
        r.read_exact(&mut buf).unwrap();
        let len = u64::from_le_bytes(buf) as usize;
        let mut s = Vec::with_capacity(len);
        for _ in 0..len {
            r.read_exact(&mut buf).unwrap();
            s.push(u64::from_le_bytes(buf));
        }
        g.push(s);
    }
    g
}

fn prune_clock(mut g: Graph, counts: &[usize; SLICE_COUNT]) -> Graph {
    let max_c = *counts.iter().max().unwrap_or(&0);
    if max_c == 0 || g.iter().any(|s| s.is_empty()) {
        return empty_graph();
    }
    let mut flags = vec![0u32; max_c];
    let mut stamp: u32 = 0;
    let mut again = true;
    while again {
        again = false;
        for j in 0..(2 * SLICE_COUNT) {
            let forward = j < SLICE_COUNT;
            let t = if forward { j } else { 2 * SLICE_COUNT - 1 - j };
            let prev_idx = if forward {
                (t + SLICE_COUNT - 1) % SLICE_COUNT
            } else {
                (t + 1) % SLICE_COUNT
            };
            stamp += 1;
            if stamp == u32::MAX {
                flags.fill(0);
                stamp = 1;
            }
            if forward {
                for &e in &g[prev_idx] {
                    flags[edge_dst(e)] = stamp;
                }
            } else {
                for &e in &g[prev_idx] {
                    flags[edge_src(e)] = stamp;
                }
            }
            let old_len = g[t].len();
            if forward {
                g[t].retain(|&e| flags[edge_src(e)] == stamp);
            } else {
                g[t].retain(|&e| flags[edge_dst(e)] == stamp);
            }
            if g[t].len() != old_len {
                if g[t].is_empty() {
                    return empty_graph();
                }
                again = true;
            }
        }
    }
    let mut remaps: Vec<Vec<u32>> = Vec::with_capacity(SLICE_COUNT);
    for t in 0..SLICE_COUNT {
        let mut ids = vec![0u32; counts[t]];
        let mut n = 0u32;
        for &e in &g[t] {
            let x = edge_src(e);
            if ids[x] == 0 {
                n += 1;
                ids[x] = n;
            }
        }
        assert!((n as usize) <= MAX_VERTS);
        remaps.push(ids);
    }
    for t in 0..SLICE_COUNT {
        let left = &remaps[t];
        let right = &remaps[(t + 1) % SLICE_COUNT];
        for e in &mut g[t] {
            let s = left[edge_src(*e)];
            let d = right[edge_dst(*e)];
            debug_assert!(s > 0 && d > 0);
            *e = pack_edge(s - 1, d - 1, edge_lbl(*e) as u32);
        }
    }
    g
}

fn fast_step(model: &Model, mut g: Graph) -> Graph {
    if g.iter().any(|s| s.is_empty()) {
        return empty_graph();
    }
    struct SliceVerts {
        p: Vec<u32>,
        base: Vec<u32>,
        _n: usize,
    }
    let mut verts: Vec<SliceVerts> = Vec::with_capacity(SLICE_COUNT);
    let mut new_counts = [0usize; SLICE_COUNT];
    for t in 0..SLICE_COUNT {
        let slice = &g[t];
        let mut m = 0usize;
        for &e in slice {
            let s = edge_src(e) + 1;
            if s > m {
                m = s;
            }
        }
        let mut p = vec![0u32; m];
        for &e in slice {
            p[edge_src(e)] |= model.mask[edge_lbl(e)];
        }
        let mut base = vec![0u32; m];
        let mut n = 0u32;
        for i in 0..m {
            base[i] = n;
            n += p[i].count_ones();
        }
        assert!((n as usize) <= MAX_VERTS, "vertex overflow in fast_step: {}", n);
        new_counts[t] = n as usize;
        verts.push(SliceVerts {
            p,
            base,
            _n: n as usize,
        });
    }

    let mut out: Graph = Vec::with_capacity(SLICE_COUNT);
    for t in 0..SLICE_COUNT {
        let a = &verts[t];
        let b = &verts[(t + 1) % SLICE_COUNT];
        let flip = (t % 24) == 23;
        let slice = std::mem::take(&mut g[t]);
        let mut dst = Vec::with_capacity(slice.len() * 2);
        for &e in &slice {
            let x = edge_src(e);
            let y = edge_dst(e);
            let z = edge_lbl(e);
            let mut key = z << 6;
            let mut w = model.mask[z];
            let ax_p = a.p[x];
            let ax_base = a.base[x];
            let by_p = b.p[y];
            let by_base = b.base[y];
            while w != 0 {
                let low = w & w.wrapping_neg();
                let src = ax_base + (ax_p & (low - 1)).count_ones();
                let mut to = by_base;
                let mut bb = by_p;
                while bb != 0 {
                    let q = bb.trailing_zeros() as usize;
                    let idx = key + if flip { 18 - q } else { q };
                    let mut v = model.trans[idx];
                    while v != 0 {
                        dst.push(pack_edge(src, to, (v & 255) - 1));
                        v >>= 8;
                    }
                    bb &= bb - 1;
                    to += 1;
                }
                w &= w - 1;
                key += 32;
            }
        }
        drop(slice);
        dst.shrink_to_fit();
        out.push(dst);
    }
    drop(verts);
    prune_clock(out, &new_counts)
}

// Exact neighborhood merging matching canonical_cuts.cjs pairedAt
// r = 0: merge vertices in slice t by outgoing (dst, lbl), update dst in slice (t-1)
// r = 1: merge vertices in slice (t+1) by incoming (src, lbl), update src in slice (t+1)
fn paired_at(b: &mut Graph, t: usize, r: usize) -> bool {
    let other = (t + 2 * r + SLICE_COUNT - 1) % SLICE_COUNT;
    let slice = &b[t];
    if slice.is_empty() {
        return false;
    }
    let mut n = 0usize;
    for &e in slice {
        let v = if r == 0 { edge_src(e) } else { edge_dst(e) };
        if v + 1 > n {
            n = v + 1;
        }
    }
    let mut ix = vec![0usize; n + 1];
    for &e in slice {
        let v = if r == 0 { edge_src(e) } else { edge_dst(e) };
        ix[v] += 1;
    }
    let mut sum = 0usize;
    for i in 0..n {
        sum += ix[i];
        ix[i] = sum;
    }
    ix[n] = sum;
    let mut data = vec![0u64; sum];
    for &e in slice {
        let v = if r == 0 { edge_src(e) } else { edge_dst(e) };
        let nb = if r == 0 { edge_dst(e) } else { edge_src(e) };
        ix[v] -= 1;
        let idx = ix[v];
        data[idx] = ((nb as u64) << 7) | (edge_lbl(e) as u64);
    }

    let hash_len = (2 * n + 1).max(3);
    let mut hash = vec![0u32; hash_len];
    let mut chain = vec![0u32; n];
    let mut rep = vec![0u32; n];
    let mut end = vec![0usize; n];
    let mut count = 0u32;

    for x in 0..n {
        let a = ix[x];
        let bb = ix[x + 1];
        if bb - a > 30 {
            data[a..bb].sort_unstable();
        } else {
            for k in (a + 1)..bb {
                let key = data[k];
                let mut j = k;
                while j > a && data[j - 1] > key {
                    data[j] = data[j - 1];
                    j -= 1;
                }
                data[j] = key;
            }
        }
        let mut p = a;
        let mut h: u64 = 0;
        for k in a..bb {
            let v = data[k];
            if k > a && v == data[k - 1] {
                continue;
            }
            data[p] = v;
            p += 1;
            h = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        end[x] = p;
        let bucket = (h as usize) % hash_len;
        let mut eq: Option<usize> = None;
        let mut q = hash[bucket];
        while q != 0 {
            let qi = (q - 1) as usize;
            let j0 = ix[qi];
            if end[qi] - j0 == p - a && data[a..p] == data[j0..end[qi]] {
                eq = Some(qi);
                break;
            }
            q = chain[qi];
        }
        if let Some(qi) = eq {
            rep[x] = rep[qi];
        } else {
            rep[x] = count;
            count += 1;
            chain[x] = hash[bucket];
            hash[bucket] = (x as u32) + 1;
        }
    }

    let mut new_g = Vec::with_capacity(sum);
    let mut printed = 0u32;
    for x in 0..n {
        if rep[x] != printed {
            continue;
        }
        printed += 1;
        let rx = rep[x];
        for j in ix[x]..end[x] {
            let e = data[j];
            let nb = (e >> 7) as u32;
            let lbl = (e & 0x7F) as u32;
            if r == 0 {
                new_g.push(pack_edge(rx, nb, lbl));
            } else {
                new_g.push(pack_edge(nb, rx, lbl));
            }
        }
    }
    assert_eq!(printed, count);
    let shrunk = new_g.len() != b[t].len() || (count as usize) != n;
    b[t] = new_g;
    if (count as usize) != n {
        if r == 0 {
            for e in &mut b[other] {
                let d = rep[edge_dst(*e)];
                *e = pack_edge(edge_src(*e) as u32, d, edge_lbl(*e) as u32);
            }
        } else {
            for e in &mut b[other] {
                let s = rep[edge_src(*e)];
                *e = pack_edge(s, edge_dst(*e) as u32, edge_lbl(*e) as u32);
            }
        }
    }
    shrunk
}

fn paired_fuse(mut b: Graph, iterations: usize) -> Graph {
    if b.iter().any(|s| s.is_empty()) {
        return empty_graph();
    }
    for p in 0..iterations {
        let start = graph_edges(&b);
        let r = p & 1;
        let mut changed = false;
        for i in 0..SLICE_COUNT {
            let t = if r == 1 { i } else { SLICE_COUNT - 1 - i };
            if paired_at(&mut b, t, r) {
                changed = true;
            }
        }
        if !changed && graph_edges(&b) == start && p > 0 {
            break;
        }
    }
    b
}

// Compat 128-color hashed support (matching canonical_cuts.cjs for exact regression verification)
fn support_compat_128(mut b: Graph) -> Graph {
    let n = slice_vert_counts(&b);
    if n.iter().any(|&x| x == 0) {
        return empty_graph();
    }
    let mut s = 0usize;
    for t in 1..SLICE_COUNT {
        if n[t] < n[s] {
            s = t;
        }
    }
    let w = ((n[s] + 31) >> 5).min(4);
    if w == 0 {
        return b;
    }
    let mut roots = vec![0u32; w * n[s]];
    for i in 0..n[s] {
        roots[w * i + ((i >> 5) % w)] |= 1u32 << (i & 31);
    }
    let mut fwd: Vec<Vec<u32>> = Vec::with_capacity(SLICE_COUNT);
    fwd.push(roots.clone());
    for t in 0..47 {
        let k = (s + t) % SLICE_COUNT;
        let kn = (k + 1) % SLICE_COUNT;
        let prev = &fwd[t];
        let mut next = vec![0u32; w * n[kn]];
        for &e in &b[k] {
            let a = edge_src(e) * w;
            let bb = edge_dst(e) * w;
            for i in 0..w {
                next[bb + i] |= prev[a + i];
            }
        }
        fwd.push(next);
    }
    let mut rev = roots;
    for t in (0..48).rev() {
        let k = (s + t) % SLICE_COUNT;
        let prev = &fwd[t];
        let mut back = vec![0u32; w * n[k]];
        b[k].retain(|&e| {
            let a = edge_src(e) * w;
            let bb = edge_dst(e) * w;
            let mut alive = 0u32;
            for i in 0..w {
                let hit = rev[bb + i] & prev[a + i];
                back[a + i] |= hit;
                alive |= hit;
            }
            alive != 0
        });
        if b[k].is_empty() {
            return empty_graph();
        }
        rev = back;
    }
    b
}

// EXACT batched cyclic support: keeps an edge iff it lies on a genuine closed 48-walk.
// Uses unlabeled CSR deduplication and 512-bit SIMD-friendly batches across threads.
fn support_exact(mut b: Graph, num_threads: usize) -> Graph {
    let n = slice_vert_counts(&b);
    if n.iter().any(|&x| x == 0) {
        return empty_graph();
    }
    let mut s = 0usize;
    for t in 1..SLICE_COUNT {
        if n[t] < n[s] {
            s = t;
        }
    }
    if n[s] <= 1 {
        // Every edge in a pruned graph with a single vertex at slice s already lies on a 48-cycle through vertex 0.
        return b;
    }

    // Sort each slice by packed u64 (src, dst, lbl) and build unlabeled CSR
    struct UnlabeledCsr {
        row_ptr: Vec<usize>,
        dst: Vec<u32>,
        // map each labeled edge index in sorted b[t] -> unlabeled edge index
        edge_to_u: Vec<usize>,
    }
    let mut csrs: Vec<UnlabeledCsr> = Vec::with_capacity(SLICE_COUNT);
    for t in 0..SLICE_COUNT {
        b[t].sort_unstable();
        b[t].dedup();
        let nt = n[t];
        let mut row_ptr = vec![0usize; nt + 1];
        let mut dst = Vec::new();
        let mut edge_to_u = Vec::with_capacity(b[t].len());
        let mut prev_sd = u64::MAX;
        let mut cur_src = 0usize;
        for &e in &b[t] {
            let sd = e >> 7;
            let src = edge_src(e);
            while cur_src < src {
                cur_src += 1;
                row_ptr[cur_src] = dst.len();
            }
            if sd != prev_sd {
                prev_sd = sd;
                dst.push(edge_dst(e) as u32);
            }
            edge_to_u.push(dst.len() - 1);
        }
        while cur_src < nt {
            cur_src += 1;
            row_ptr[cur_src] = dst.len();
        }
        csrs.push(UnlabeledCsr {
            row_ptr,
            dst,
            edge_to_u,
        });
    }

    const WORDS: usize = 4; // 256 bits per batch (32 bytes/vertex, 1 AVX2 YMM reg)
    const BATCH_BITS: usize = WORDS * 64;
    let total_batches = (n[s] + BATCH_BITS - 1) / BATCH_BITS;
    let sum_v: usize = n.iter().sum();
    // Auto-cap threads so thread-local fwd buffers stay within ~3.5 GB
    let ram_budget_threads = (3_500_000_000usize / (sum_v.max(1) * WORDS * 8)).max(1);
    let eff_threads = num_threads.max(1).min(total_batches).min(ram_budget_threads);

    let next_batch = AtomicUsize::new(0);
    let global_alive: Mutex<Vec<Vec<u8>>> = Mutex::new(
        (0..SLICE_COUNT)
            .map(|t| vec![0u8; csrs[t].dst.len()])
            .collect(),
    );

    let n_ref = &n;
    let csrs_ref = &csrs;

    thread::scope(|scope| {
        for _ in 0..eff_threads {
            scope.spawn(|| {
                let mut local_alive: Vec<Vec<u8>> = (0..SLICE_COUNT)
                    .map(|t| vec![0u8; csrs_ref[t].dst.len()])
                    .collect();
                let mut fwd: Vec<Vec<[u64; WORDS]>> = (0..SLICE_COUNT)
                    .map(|t| vec![[0u64; WORDS]; n_ref[(s + t) % SLICE_COUNT]])
                    .collect();
                let mut rev_a: Vec<[u64; WORDS]> = Vec::new();
                let mut rev_b: Vec<[u64; WORDS]> = Vec::new();
                let max_n = *n_ref.iter().max().unwrap();
                rev_a.resize(max_n, [0u64; WORDS]);
                rev_b.resize(max_n, [0u64; WORDS]);

                loop {
                    let batch_id = next_batch.fetch_add(1, Ordering::Relaxed);
                    if batch_id >= total_batches {
                        break;
                    }
                    let v0 = batch_id * BATCH_BITS;
                    let v1 = (v0 + BATCH_BITS).min(n_ref[s]);

                    // Clear and init F[0]
                    for x in fwd[0].iter_mut() {
                        *x = [0u64; WORDS];
                    }
                    for v in v0..v1 {
                        let bit = v - v0;
                        fwd[0][v][bit >> 6] = 1u64 << (bit & 63);
                    }

                    // Forward pass t = 0..46
                    for t in 0..47 {
                        let k = (s + t) % SLICE_COUNT;
                        let csr = &csrs_ref[k];
                        let (left, right) = fwd.split_at_mut(t + 1);
                        let f_prev = &left[t];
                        let f_next = &mut right[0];
                        for x in f_next.iter_mut() {
                            *x = [0u64; WORDS];
                        }
                        let nk = n_ref[k];
                        for u in 0..nk {
                            let fu = f_prev[u];
                            if (fu[0] | fu[1] | fu[2] | fu[3]) == 0
                            {
                                continue;
                            }
                            let r0 = csr.row_ptr[u];
                            let r1 = csr.row_ptr[u + 1];
                            for e_idx in r0..r1 {
                                let v = csr.dst[e_idx] as usize;
                                let fv = &mut f_next[v];
                                for w in 0..WORDS {
                                    fv[w] |= fu[w];
                                }
                            }
                        }
                    }

                    // Backward pass t = 47..0
                    // rev starts as F[0] (the batch roots at slice s)
                    let ns = n_ref[s];
                    rev_a[..ns].copy_from_slice(&fwd[0]);
                    let mut use_a = true;

                    for t in (0..48).rev() {
                        let k = (s + t) % SLICE_COUNT;
                        let nk = n_ref[k];
                        let csr = &csrs_ref[k];
                        let f_cur = &fwd[t];
                        let alive_k = &mut local_alive[k];
                        let (rev, back) = if use_a {
                            (&rev_a, &mut rev_b)
                        } else {
                            (&rev_b, &mut rev_a)
                        };
                        let mut slice_hit_or = 0u64;
                        for u in 0..nk {
                            let fu = f_cur[u];
                            if (fu[0] | fu[1] | fu[2] | fu[3]) == 0
                            {
                                back[u] = [0u64; WORDS];
                                continue;
                            }
                            let mut bu = [0u64; WORDS];
                            let r0 = csr.row_ptr[u];
                            let r1 = csr.row_ptr[u + 1];
                            for e_idx in r0..r1 {
                                let v = csr.dst[e_idx] as usize;
                                let rv = rev[v];
                                let h0 = rv[0] & fu[0];
                                let h1 = rv[1] & fu[1];
                                let h2 = rv[2] & fu[2];
                                let h3 = rv[3] & fu[3];
                                bu[0] |= h0;
                                bu[1] |= h1;
                                bu[2] |= h2;
                                bu[3] |= h3;
                                alive_k[e_idx] |= ((h0 | h1 | h2 | h3) != 0) as u8;
                            }
                            slice_hit_or |= bu[0] | bu[1] | bu[2] | bu[3];
                            back[u] = bu;
                        }
                        use_a = !use_a;
                        if slice_hit_or == 0 {
                            break;
                        }
                    }
                }

                let mut guard = global_alive.lock().unwrap();
                for t in 0..SLICE_COUNT {
                    let ga = &mut guard[t];
                    let la = &local_alive[t];
                    for i in 0..ga.len() {
                        ga[i] |= la[i];
                    }
                }
            });
        }
    });

    let alive = global_alive.into_inner().unwrap();
    for t in 0..SLICE_COUNT {
        let a_t = &alive[t];
        let map = &csrs[t].edge_to_u;
        let mut keep = Vec::with_capacity(b[t].len());
        for (idx, &e) in b[t].iter().enumerate() {
            if a_t[map[idx]] != 0 {
                keep.push(e);
            }
        }
        if keep.is_empty() {
            return empty_graph();
        }
        b[t] = keep;
    }
    prune_clock(b, &n)
}

// Fast 24-step contact check (matches canonical_cuts.cjs contact(G, offset))
// Returns 1..=24 if all 4 phases die by that step, or 0 if some phase survives 24 steps.
fn contact24(model: &Model, g: &Graph, offset: usize) -> usize {
    let mut src: Option<Vec<u8>> = None;
    for t in 0..24 {
        let slice = &g[offset + t];
        let mut n = 0usize;
        for &e in slice {
            let d = edge_dst(e) + 1;
            if d > n {
                n = d;
            }
        }
        let mut next = vec![0u8; n];
        let mut remaining = 0u8;
        let rot = t & 3;
        for &e in slice {
            let v = model.ok[edge_lbl(e)];
            if v == 0 {
                continue;
            }
            let s_mask = match &src {
                Some(sv) => sv[edge_src(e)],
                None => 15u8,
            };
            let hit = s_mask & (((v | (v << 4)) >> rot) & 15);
            if hit != 0 {
                remaining |= hit;
                next[edge_dst(e)] |= hit;
            }
        }
        if remaining == 0 {
            return t + 1;
        }
        src = Some(next);
    }
    0
}

// Exact 48-step closed-walk contact test for a single exterior phase shift (0..3) and order offset (0 or 24).
// Returns (filtered_closed_graph, first_empty_step_if_none)
fn contact48_phase(
    model: &Model,
    g: &Graph,
    offset: usize,
    shift: usize,
    threads: usize,
) -> Graph {
    let counts = slice_vert_counts(g);
    let mut p: Graph = Vec::with_capacity(SLICE_COUNT);
    for t in 0..SLICE_COUNT {
        let slice_idx = (offset + t) % SLICE_COUNT;
        let phase = (t + shift) & 3;
        let table = if t < 24 { &model.ok } else { &model.ok_opp };
        let mut kept = Vec::new();
        for &e in &g[slice_idx] {
            if ((table[edge_lbl(e)] >> phase) & 1) != 0 {
                kept.push(e);
            }
        }
        if kept.is_empty() {
            return empty_graph();
        }
        p.push(kept);
    }
    // Rotate counts to match offset
    let mut rot_counts = [0usize; SLICE_COUNT];
    for t in 0..SLICE_COUNT {
        rot_counts[t] = counts[(offset + t) % SLICE_COUNT];
    }
    let p = prune_clock(p, &rot_counts);
    if graph_edges(&p) == 0 {
        return empty_graph();
    }
    support_exact(p, threads)
}

// Extract one explicit closed 48-walk from a non-empty exact-supported graph!
fn extract_closed_walk(g: &Graph) -> Option<Vec<(usize, usize, usize)>> {
    let n = slice_vert_counts(g);
    if n.iter().any(|&x| x == 0) {
        return None;
    }
    // Pick start vertex 0 in slice 0 (guaranteed on a 48-cycle if g is exact-supported!)
    for start in 0..n[0] {
        // BFS/DP from start through t = 0..47 tracking parent edge
        let mut reach: Vec<Vec<Option<(usize, usize)>>> = Vec::with_capacity(SLICE_COUNT + 1);
        let mut r0 = vec![None; n[0]];
        r0[start] = Some((start, 0));
        reach.push(r0);
        for t in 0..SLICE_COUNT {
            let next_n = n[(t + 1) % SLICE_COUNT];
            let mut nxt = vec![None; next_n];
            let cur = &reach[t];
            for &e in &g[t] {
                let u = edge_src(e);
                let v = edge_dst(e);
                if cur[u].is_some() && nxt[v].is_none() {
                    nxt[v] = Some((u, edge_lbl(e)));
                }
            }
            reach.push(nxt);
        }
        if reach[SLICE_COUNT][start].is_some() {
            let mut walk = vec![(0usize, 0usize, 0usize); SLICE_COUNT];
            let mut cur_v = start;
            for t in (0..SLICE_COUNT).rev() {
                let (prev_u, lbl) = reach[t + 1][cur_v].unwrap();
                walk[t] = (prev_u, cur_v, lbl);
                cur_v = prev_u;
            }
            assert_eq!(cur_v, start);
            return Some(walk);
        }
    }
    None
}

// Check if a prescribed 48-label sequence occurs as a CLOSED 48-walk in G
fn has_closed_label_walk(g: &Graph, labels: &[u8; 48]) -> bool {
    let n = slice_vert_counts(g);
    if n.iter().any(|&x| x == 0) {
        return false;
    }
    for start in 0..n[0] {
        let mut cur = vec![false; n[0]];
        cur[start] = true;
        for t in 0..SLICE_COUNT {
            let next_n = n[(t + 1) % SLICE_COUNT];
            let mut nxt = vec![false; next_n];
            let want = labels[t] as usize;
            let mut any = false;
            for &e in &g[t] {
                if edge_lbl(e) == want && cur[edge_src(e)] {
                    nxt[edge_dst(e)] = true;
                    any = true;
                }
            }
            if !any {
                cur = nxt;
                break;
            }
            cur = nxt;
        }
        if cur[start] {
            return true;
        }
    }
    false
}

// Restrict graph G to edges lying on closed 48-walks passing through vertices in [v0..v1) at slice s
fn restrict_to_shard(g: &Graph, s: usize, v0: usize, v1: usize) -> Graph {
    let n = slice_vert_counts(g);
    if n.iter().any(|&x| x == 0) || v0 >= v1 || v0 >= n[s] {
        return empty_graph();
    }
    let v1 = v1.min(n[s]);
    let mut fwd = Vec::with_capacity(SLICE_COUNT);
    let mut f0 = vec![false; n[s]];
    for v in v0..v1 {
        f0[v] = true;
    }
    fwd.push(f0);
    for t in 0..47 {
        let k = (s + t) % SLICE_COUNT;
        let kn = (k + 1) % SLICE_COUNT;
        let mut nxt = vec![false; n[kn]];
        let cur = &fwd[t];
        for &e in &g[k] {
            if cur[edge_src(e)] {
                nxt[edge_dst(e)] = true;
            }
        }
        fwd.push(nxt);
    }
    let mut out = vec![Vec::new(); SLICE_COUNT];
    let mut rev = fwd[0].clone();
    for t in (0..48).rev() {
        let k = (s + t) % SLICE_COUNT;
        let mut back = vec![false; n[k]];
        let f_cur = &fwd[t];
        let mut kept = Vec::new();
        for &e in &g[k] {
            let u = edge_src(e);
            let v = edge_dst(e);
            if f_cur[u] && rev[v] {
                back[u] = true;
                kept.push(e);
            }
        }
        if kept.is_empty() {
            return empty_graph();
        }
        out[k] = kept;
        rev = back;
    }
    prune_clock(out, &n)
}

#[derive(Clone, Debug)]
struct RunResult {
    i: usize,
    j: usize,
    counts: Vec<usize>,
    contact24_tests: Vec<(usize, usize, usize)>, // (d, c0, c24)
    closed_hits: Vec<(usize, usize, usize)>,     // (d, offset, shift)
    vanished_at: Option<usize>,
    stopped_depth: usize,
    last_contact_depth: usize,
}

fn run_pair(
    model: &Model,
    i: usize,
    j: usize,
    start_graph: Option<(Graph, usize)>,
    max_depth: usize,
    edge_cap: usize,
    exact_mode: bool,
    support_every: usize,
    fuse_iters: usize,
    threads: usize,
    ckpt_dir: Option<&str>,
    witness_dir: Option<&str>,
    verbose: bool,
) -> RunResult {
    let (mut b, start_d) = match start_graph {
        Some((g, d)) => (g, d),
        None => (init_pair(model, i, j), 0),
    };
    let mut counts = Vec::new();
    let mut contact24_tests = Vec::new();
    let mut closed_hits = Vec::new();
    let mut vanished_at = None;
    let mut last_contact_depth = 0usize;
    let mut stopped_depth = start_d;

    for d in (start_d + 1)..=max_depth {
        let t0 = Instant::now();
        b = fast_step(model, b);
        if exact_mode {
            b = paired_fuse(b, fuse_iters);
            if graph_edges(&b) > 0 && (d % support_every == 0) {
                b = support_exact(b, threads);
                if graph_edges(&b) > 0 {
                    b = paired_fuse(b, fuse_iters);
                }
            }
        } else {
            if d % 2 == 0 || d >= 15 {
                b = paired_fuse(b, 4);
            }
            if d >= 15 && graph_edges(&b) > 0 && d % 3 == 0 {
                b = support_compat_128(b);
                b = paired_fuse(b, 2);
            }
        }
        let edges = graph_edges(&b);
        let vc = slice_vert_counts(&b);
        let mut min_v = usize::MAX;
        let mut min_s = 0usize;
        let mut max_v = 0usize;
        let mut sum_v = 0usize;
        for t in 0..SLICE_COUNT {
            if vc[t] < min_v {
                min_v = vc[t];
                min_s = t;
            }
            if vc[t] > max_v {
                max_v = vc[t];
            }
            sum_v += vc[t];
        }
        if edges == 0 {
            min_v = 0;
        }
        counts.push(edges);
        stopped_depth = d;

        if edges == 0 {
            vanished_at = Some(d);
            if verbose {
                println!(
                    "PAIR ({},{}) d={} edges=0 VANISHED ({:.2}s)",
                    i,
                    j,
                    d,
                    t0.elapsed().as_secs_f64()
                );
            }
            break;
        }

        // Check physical contact BEFORE checking edge_cap!
        // That way even if this layer exceeds edge_cap, we STILL test contact at this depth!
        let mut hit_here = false;
        let mut c0 = 0usize;
        let mut c24 = 0usize;
        if d >= 26 {
            c0 = contact24(model, &b, 0);
            c24 = if i == j { c0 } else { contact24(model, &b, 24) };
            contact24_tests.push((d, c0, c24));
            last_contact_depth = d;

            if c0 == 0 {
                for shift in 0..4 {
                    let closed = contact48_phase(model, &b, 0, shift, threads);
                    if graph_edges(&closed) > 0 {
                        closed_hits.push((d, 0, shift));
                        hit_here = true;
                        println!(
                            "!!! CLOSED 48-WALK CANDIDATE pair=({},{}) order=({},{}) d={} m={} shift={} edges={} !!!",
                            i, j, i, j, d, d + 6, shift, graph_edges(&closed)
                        );
                        if let Some(wdir) = witness_dir {
                            let gp = format!("{}/cand_{}_{}_ord0_d{}_s{}_graph.bin", wdir, i, j, d, shift);
                            let cp = format!("{}/cand_{}_{}_ord0_d{}_s{}_closed.bin", wdir, i, j, d, shift);
                            save_graph(&b, &gp);
                            save_graph(&closed, &cp);
                            if let Some(walk) = extract_closed_walk(&closed) {
                                let wp = format!("{}/cand_{}_{}_ord0_d{}_s{}_walk.txt", wdir, i, j, d, shift);
                                let mut s = String::new();
                                for (t, (u, v, lbl)) in walk.iter().enumerate() {
                                    s.push_str(&format!("{} {} {} {}\n", t, u, v, lbl));
                                }
                                fs::write(&wp, s).unwrap();
                            }
                        }
                    }
                }
            }
            if i != j && c24 == 0 {
                for shift in 0..4 {
                    let closed = contact48_phase(model, &b, 24, shift, threads);
                    if graph_edges(&closed) > 0 {
                        closed_hits.push((d, 24, shift));
                        hit_here = true;
                        println!(
                            "!!! CLOSED 48-WALK CANDIDATE pair=({},{}) order=({},{}) d={} m={} shift={} edges={} !!!",
                            i, j, j, i, d, d + 6, shift, graph_edges(&closed)
                        );
                        if let Some(wdir) = witness_dir {
                            let gp = format!("{}/cand_{}_{}_ord24_d{}_s{}_graph.bin", wdir, i, j, d, shift);
                            let cp = format!("{}/cand_{}_{}_ord24_d{}_s{}_closed.bin", wdir, i, j, d, shift);
                            save_graph(&b, &gp);
                            save_graph(&closed, &cp);
                            if let Some(walk) = extract_closed_walk(&closed) {
                                let wp = format!("{}/cand_{}_{}_ord24_d{}_s{}_walk.txt", wdir, i, j, d, shift);
                                let mut s = String::new();
                                for (t, (u, v, lbl)) in walk.iter().enumerate() {
                                    s.push_str(&format!("{} {} {} {}\n", t, u, v, lbl));
                                }
                                fs::write(&wp, s).unwrap();
                            }
                        }
                    }
                }
            }
        }

        if verbose {
            if d >= 26 {
                println!(
                    "PAIR ({},{}) d={} edges={} minV={}@{} maxV={} sumV={} contact24=({},{}) ({:.2}s)",
                    i,
                    j,
                    d,
                    edges,
                    min_v,
                    min_s,
                    max_v,
                    sum_v,
                    c0,
                    c24,
                    t0.elapsed().as_secs_f64()
                );
            } else {
                println!(
                    "PAIR ({},{}) d={} edges={} minV={}@{} maxV={} sumV={} ({:.2}s)",
                    i,
                    j,
                    d,
                    edges,
                    min_v,
                    min_s,
                    max_v,
                    sum_v,
                    t0.elapsed().as_secs_f64()
                );
            }
        }

        if hit_here {
            break;
        }
        if edges > edge_cap {
            if let Some(cdir) = ckpt_dir {
                let cp = format!("{}/pair_{}_{}_d{}.bin", cdir, i, j, d);
                save_graph(&b, &cp);
                if verbose {
                    println!("Saved checkpoint {}", cp);
                }
            }
            break;
        }
        if d % 10 == 0 && edges > 10_000_000 {
            if let Some(cdir) = ckpt_dir {
                let cp = format!("{}/pair_{}_{}_d{}.bin", cdir, i, j, d);
                save_graph(&b, &cp);
            }
        }
    }

    if vanished_at.is_none() && closed_hits.is_empty() && stopped_depth == max_depth {
        if let Some(cdir) = ckpt_dir {
            let cp = format!("{}/pair_{}_{}_d{}.bin", cdir, i, j, stopped_depth);
            save_graph(&b, &cp);
            if verbose {
                println!("Saved checkpoint {}", cp);
            }
        }
    }

    RunResult {
        i,
        j,
        counts,
        contact24_tests,
        closed_hits,
        vanished_at,
        stopped_depth,
        last_contact_depth,
    }
}

fn verify_all(model: &Model, threads: usize) {
    println!("=== VERIFY 1: True ring (1,1) positive control d=0..5 ===");
    let mut g = init_pair(model, 1, 1);
    for d in 0..=5 {
        assert!(
            has_closed_label_walk(&g, &model.wave_control[d]),
            "true ring lost at d={}",
            d
        );
        if d == 3 {
            // Also verify shard completeness on true ring at d=3 -> d=5
            let n = slice_vert_counts(&g);
            let s = (0..SLICE_COUNT).min_by_key(|&t| n[t]).unwrap();
            let mut found = false;
            for v in 0..n[s] {
                let mut sg = restrict_to_shard(&g, s, v, v + 1);
                for _ in 0..2 {
                    sg = fast_step(model, sg);
                    sg = paired_fuse(sg, 8);
                    sg = support_exact(sg, 1);
                    sg = paired_fuse(sg, 8);
                }
                if has_closed_label_walk(&sg, &model.wave_control[5]) {
                    found = true;
                    break;
                }
            }
            assert!(found, "shard check lost true ring!");
            println!("  Shard completeness on true ring (d=3->5, s={}, N[s]={}): OK", s, n[s]);
        }
        if d < 5 {
            g = fast_step(model, g);
            g = paired_fuse(g, 8);
            g = support_exact(g, threads);
            g = paired_fuse(g, 8);
        }
    }
    println!("  True ring (1,1) d=0..5 exact support + fuse: PASS");

    println!("=== VERIFY 2: Compat bit-for-bit replay of (5,11) against canonical_cuts.json ===");
    let exp_5_11_counts: Vec<usize> = vec![
        108, 159, 431, 583, 1138, 1358, 2499, 2837, 6997, 8617, 18811, 22967, 42012, 43016,
        57333, 86256, 122078, 124303, 184132, 222484, 202022, 243448, 300209, 357959, 453246,
        490769, 296466, 324798, 240921, 44578, 11361, 4046, 2985, 1755, 0,
    ];
    let exp_5_11_tests: Vec<(usize, usize)> = vec![
        (2, 5), (2, 5), (3, 5), (2, 6), (4, 3), (2, 3), (2, 3), (2, 2), (3, 2),
    ];
    let t0 = Instant::now();
    let r_compat = run_pair(model, 5, 11, None, 40, usize::MAX, false, 3, 4, threads, None, None, false);
    assert_eq!(r_compat.counts, exp_5_11_counts, "(5,11) compat edge counts mismatch!");
    let got_tests: Vec<(usize, usize)> = r_compat.contact24_tests.iter().map(|&(_, a, b)| (a, b)).collect();
    assert_eq!(got_tests, exp_5_11_tests, "(5,11) compat contact24 mismatch!");
    println!(
        "  (5,11) compat replay: EXACT MATCH on all 35 depths & 9 contact checks ({:.2}s)",
        t0.elapsed().as_secs_f64()
    );

    println!("=== VERIFY 3: Exact cyclic support on (5,11) and (2,2) ===");
    let t1 = Instant::now();
    let r_5_11 = run_pair(model, 5, 11, None, 45, usize::MAX, true, 1, 10, threads, None, None, true);
    assert!(r_5_11.vanished_at.is_some() && r_5_11.closed_hits.is_empty());
    println!(
        "  (5,11) exact support vanished at d={} (peak edges={}) in {:.2}s",
        r_5_11.vanished_at.unwrap(),
        r_5_11.counts.iter().max().unwrap(),
        t1.elapsed().as_secs_f64()
    );

    let t2 = Instant::now();
    let r_2_2 = run_pair(model, 2, 2, None, 45, usize::MAX, true, 1, 10, threads, None, None, true);
    assert!(r_2_2.vanished_at.is_some() && r_2_2.closed_hits.is_empty());
    println!(
        "  (2,2) exact support vanished at d={} (peak edges={}) in {:.2}s",
        r_2_2.vanished_at.unwrap(),
        r_2_2.counts.iter().max().unwrap(),
        t2.elapsed().as_secs_f64()
    );

    println!("=== VERIFY 4: Shard equivalence on (5,11) from d=16 ===");
    let mut g16 = init_pair(model, 5, 11);
    for _ in 1..=16 {
        g16 = fast_step(model, g16);
        g16 = paired_fuse(g16, 10);
        g16 = support_exact(g16, threads);
        g16 = paired_fuse(g16, 10);
    }
    let n16 = slice_vert_counts(&g16);
    let s16 = (0..SLICE_COUNT).min_by_key(|&t| n16[t]).unwrap();
    let mut max_vanish = 0usize;
    let shard_size = 8usize;
    let mut v0 = 0usize;
    while v0 < n16[s16] {
        let v1 = (v0 + shard_size).min(n16[s16]);
        let sg = restrict_to_shard(&g16, s16, v0, v1);
        let rs = run_pair(model, 5, 11, Some((sg, 16)), 45, usize::MAX, true, 1, 10, 1, None, None, false);
        assert!(rs.vanished_at.is_some() && rs.closed_hits.is_empty());
        let vd = rs.vanished_at.unwrap();
        if vd > max_vanish {
            max_vanish = vd;
        }
        v0 = v1;
    }
    assert_eq!(
        max_vanish,
        r_5_11.vanished_at.unwrap(),
        "sharded extinction depth mismatch!"
    );
    println!(
        "  (5,11) sharded from d=16 (s={}, N[s]={}, shard_size={}): max vanish d={} == unsharded d={} PASS",
        s16,
        n16[s16],
        shard_size,
        max_vanish,
        r_5_11.vanished_at.unwrap()
    );
    println!("ALL VERIFICATIONS PASSED!");
}

fn run_sharded(
    model: &Model,
    ckpt_path: &str,
    start_d: usize,
    i: usize,
    j: usize,
    max_depth: usize,
    edge_cap: usize,
    shard_size: usize,
    threads: usize,
    witness_dir: &str,
    log_path: &str,
) {
    let t_start = Instant::now();
    let g = load_graph(ckpt_path);
    let n = slice_vert_counts(&g);
    let s = (0..SLICE_COUNT).min_by_key(|&t| n[t]).unwrap();
    let total_v = n[s];
    let total_shards = (total_v + shard_size - 1) / shard_size;
    println!(
        "SHARD pair=({},{}) start_d={} edges={} slice={} N[s]={} shard_size={} total_shards={} threads={}",
        i,
        j,
        start_d,
        graph_edges(&g),
        s,
        total_v,
        shard_size,
        total_shards,
        threads
    );

    let next_shard = AtomicUsize::new(0);
    let done_count = AtomicUsize::new(0);
    let hit_found = AtomicBool::new(false);
    let results: Mutex<Vec<(usize, usize, usize, Option<usize>, usize, usize, usize)>> =
        Mutex::new(Vec::with_capacity(total_shards));

    let g_ref = &g;
    thread::scope(|scope| {
        for _ in 0..threads.max(1) {
            scope.spawn(|| loop {
                if hit_found.load(Ordering::Relaxed) {
                    break;
                }
                let sid = next_shard.fetch_add(1, Ordering::Relaxed);
                if sid >= total_shards {
                    break;
                }
                let v0 = sid * shard_size;
                let v1 = (v0 + shard_size).min(total_v);
                let sg = restrict_to_shard(g_ref, s, v0, v1);
                let r = run_pair(
                    model,
                    i,
                    j,
                    Some((sg, start_d)),
                    max_depth,
                    edge_cap,
                    true,
                    1,
                    10,
                    1,
                    None,
                    Some(witness_dir),
                    false,
                );
                if !r.closed_hits.is_empty() {
                    hit_found.store(true, Ordering::Relaxed);
                }
                let peak = r.counts.iter().copied().max().unwrap_or(0);
                results.lock().unwrap().push((
                    sid,
                    v0,
                    v1,
                    r.vanished_at,
                    r.stopped_depth,
                    r.last_contact_depth,
                    peak,
                ));
                let dc = done_count.fetch_add(1, Ordering::Relaxed) + 1;
                if dc % 10 == 0 || dc == total_shards || r.vanished_at.is_none() {
                    println!(
                        "  shard {}/{} [{}, {}) vanish={:?} stop_d={} contact_d={} peak={} ({:.1}s)",
                        dc,
                        total_shards,
                        v0,
                        v1,
                        r.vanished_at,
                        r.stopped_depth,
                        r.last_contact_depth,
                        peak,
                        t_start.elapsed().as_secs_f64()
                    );
                }
            });
        }
    });

    let mut res = results.into_inner().unwrap();
    res.sort_by_key(|x| x.0);
    let mut vanished = 0usize;
    let mut max_vanish = 0usize;
    let mut open_shards = 0usize;
    let mut min_contact_d = usize::MAX;
    let mut log_str = String::new();
    for &(sid, v0, v1, van, sd, cd, peak) in &res {
        log_str.push_str(&format!(
            "{{\"shard\":{},\"v0\":{},\"v1\":{},\"vanished_at\":{},\"stopped_depth\":{},\"last_contact_depth\":{},\"peak_edges\":{}}}\n",
            sid,
            v0,
            v1,
            match van {
                Some(d) => d.to_string(),
                None => "null".to_string(),
            },
            sd,
            cd,
            peak
        ));
        if let Some(d) = van {
            vanished += 1;
            if d > max_vanish {
                max_vanish = d;
            }
        } else {
            open_shards += 1;
            if cd < min_contact_d {
                min_contact_d = cd;
            }
        }
    }
    fs::write(log_path, log_str).unwrap();
    println!(
        "SHARD_DONE pair=({},{}) vanished={}/{} max_vanish={} open={} min_open_contact_d={} hit={} elapsed={:.2}s",
        i,
        j,
        vanished,
        total_shards,
        max_vanish,
        open_shards,
        if open_shards > 0 { min_contact_d } else { max_vanish.saturating_sub(1) },
        hit_found.load(Ordering::Relaxed),
        t_start.elapsed().as_secs_f64()
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: exact_cut <model_data.txt> <verify|run|batch|shard> ...");
        std::process::exit(1);
    }
    let model = Model::load(&args[1]);
    let cmd = args[2].as_str();
    match cmd {
        "verify" => {
            let threads = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4);
            verify_all(&model, threads);
        }
        "run" => {
            let i: usize = args[3].parse().unwrap();
            let j: usize = args[4].parse().unwrap();
            let max_depth: usize = args[5].parse().unwrap();
            let edge_cap: usize = args[6].parse().unwrap();
            let threads: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(4);
            let ckpt_dir = args.get(8).map(|s| s.as_str()).filter(|s| *s != "-");
            let witness_dir = args.get(9).map(|s| s.as_str()).filter(|s| *s != "-");
            let load_ckpt = args.get(10).map(|s| s.as_str()).filter(|s| *s != "-");
            let start_d: usize = args.get(11).and_then(|s| s.parse().ok()).unwrap_or(0);
            let start_graph = load_ckpt.map(|p| (load_graph(p), start_d));
            let r = run_pair(
                &model,
                i,
                j,
                start_graph,
                max_depth,
                edge_cap,
                true,
                1,
                10,
                threads,
                ckpt_dir,
                witness_dir,
                true,
            );
            println!(
                "SUMMARY pair=({},{}) vanished={:?} stopped_d={} last_contact_d={} hits={} peak={}",
                r.i,
                r.j,
                r.vanished_at,
                r.stopped_depth,
                r.last_contact_depth,
                r.closed_hits.len(),
                r.counts.iter().copied().max().unwrap_or(0)
            );
        }
        "batch" => {
            // batch <pairs_csv e.g. 5:9,1:20,3:10> <max_depth> <edge_cap> <threads> <ckpt_dir> <witness_dir> <out_jsonl>
            let pairs_str = &args[3];
            let max_depth: usize = args[4].parse().unwrap();
            let edge_cap: usize = args[5].parse().unwrap();
            let threads: usize = args[6].parse().unwrap();
            let ckpt_dir = args[7].as_str();
            let witness_dir = args[8].as_str();
            let out_jsonl = args[9].as_str();

            let mut pairs: Vec<(usize, usize)> = Vec::new();
            for item in pairs_str.split(',') {
                let mut parts = item.split(':');
                let a: usize = parts.next().unwrap().parse().unwrap();
                let b: usize = parts.next().unwrap().parse().unwrap();
                pairs.push((a, b));
            }
            let mut out_file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(out_jsonl)
                .unwrap();

            for (i, j) in pairs {
                let t0 = Instant::now();
                let r = run_pair(
                    &model,
                    i,
                    j,
                    None,
                    max_depth,
                    edge_cap,
                    true,
                    1,
                    10,
                    threads,
                    Some(ckpt_dir),
                    Some(witness_dir),
                    true,
                );
                let c24_json: Vec<String> = r
                    .contact24_tests
                    .iter()
                    .map(|&(d, a, b)| format!("[{},{},{}]", d, a, b))
                    .collect();
                let line = format!(
                    "{{\"pair\":[{},{}],\"vanished_at\":{},\"stopped_depth\":{},\"last_contact_depth\":{},\"peak_edges\":{},\"hits\":{},\"elapsed_s\":{:.2},\"counts\":{:?},\"contact24\":[{}]}}\n",
                    i,
                    j,
                    match r.vanished_at {
                        Some(d) => d.to_string(),
                        None => "null".to_string(),
                    },
                    r.stopped_depth,
                    r.last_contact_depth,
                    r.counts.iter().copied().max().unwrap_or(0),
                    r.closed_hits.len(),
                    t0.elapsed().as_secs_f64(),
                    r.counts,
                    c24_json.join(",")
                );
                out_file.write_all(line.as_bytes()).unwrap();
                out_file.flush().unwrap();
                println!(
                    "BATCH_ITEM pair=({},{}) vanished={:?} stopped_d={} last_contact_d={} peak={} hits={} ({:.2}s)",
                    i,
                    j,
                    r.vanished_at,
                    r.stopped_depth,
                    r.last_contact_depth,
                    r.counts.iter().copied().max().unwrap_or(0),
                    r.closed_hits.len(),
                    t0.elapsed().as_secs_f64()
                );
            }
        }
        "resume_batch" => {
            // resume_batch <items_csv e.g. 1:8:24,9:11:25> <max_depth> <edge_cap> <threads> <ckpt_dir> <witness_dir> <out_jsonl>
            let items_str = &args[3];
            let max_depth: usize = args[4].parse().unwrap();
            let edge_cap: usize = args[5].parse().unwrap();
            let threads: usize = args[6].parse().unwrap();
            let ckpt_dir = args[7].as_str();
            let witness_dir = args[8].as_str();
            let out_jsonl = args[9].as_str();

            let mut out_file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(out_jsonl)
                .unwrap();

            for item in items_str.split(',') {
                let mut parts = item.split(':');
                let i: usize = parts.next().unwrap().parse().unwrap();
                let j: usize = parts.next().unwrap().parse().unwrap();
                let start_d: usize = parts.next().unwrap().parse().unwrap();
                let ckpt_path = format!("{}/pair_{}_{}_d{}.bin", ckpt_dir, i, j, start_d);
                let g0 = load_graph(&ckpt_path);
                println!("RESUMING ({},{}) from {} (d={}, edges={})", i, j, ckpt_path, start_d, graph_edges(&g0));
                let t0 = Instant::now();
                let r = run_pair(
                    &model,
                    i,
                    j,
                    Some((g0, start_d)),
                    max_depth,
                    edge_cap,
                    true,
                    1,
                    10,
                    threads,
                    Some(ckpt_dir),
                    Some(witness_dir),
                    true,
                );
                let c24_json: Vec<String> = r
                    .contact24_tests
                    .iter()
                    .map(|&(d, a, b)| format!("[{},{},{}]", d, a, b))
                    .collect();
                let line = format!(
                    "{{\"pair\":[{},{}],\"resumed_from\":{},\"vanished_at\":{},\"stopped_depth\":{},\"last_contact_depth\":{},\"peak_edges\":{},\"hits\":{},\"elapsed_s\":{:.2},\"counts\":{:?},\"contact24\":[{}]}}\n",
                    i,
                    j,
                    start_d,
                    match r.vanished_at {
                        Some(d) => d.to_string(),
                        None => "null".to_string(),
                    },
                    r.stopped_depth,
                    r.last_contact_depth,
                    r.counts.iter().copied().max().unwrap_or(0),
                    r.closed_hits.len(),
                    t0.elapsed().as_secs_f64(),
                    r.counts,
                    c24_json.join(",")
                );
                out_file.write_all(line.as_bytes()).unwrap();
                out_file.flush().unwrap();
                println!(
                    "RESUME_ITEM pair=({},{}) from_d={} vanished={:?} stopped_d={} last_contact_d={} peak={} hits={} ({:.2}s)",
                    i,
                    j,
                    start_d,
                    r.vanished_at,
                    r.stopped_depth,
                    r.last_contact_depth,
                    r.counts.iter().copied().max().unwrap_or(0),
                    r.closed_hits.len(),
                    t0.elapsed().as_secs_f64()
                );
            }
        }
        "ring_audit" => {
            // Verify true ring (1,1) survives multi-batch exact support through depth max_d,
            // AND verify compat replay of (2,2), (5,11), (5,9), (2,3) against canonical_cuts.json,
            // AND verify contact24 + contact48_phase positive control on synthetic physical3 48-cycle!
            let ring_path = &args[3];
            let max_d: usize = args[4].parse().unwrap();
            let threads: usize = args[5].parse().unwrap();
            let rtext = fs::read_to_string(ring_path).unwrap();
            let mut ring12: Vec<[u8; 48]> = Vec::new();
            for line in rtext.lines() {
                let row: Vec<u8> = line.split_whitespace().map(|x| x.parse().unwrap()).collect();
                if row.len() == 48 {
                    let mut arr = [0u8; 48];
                    arr.copy_from_slice(&row);
                    ring12.push(arr);
                }
            }
            assert_eq!(ring12.len(), 12);

            println!("=== RUST AUDIT A: Deep true ring (1,1) multi-batch exact support d=0..{} ===", max_d);
            let mut g = init_pair(&model, 1, 1);
            let mut max_minv = 0usize;
            for d in 0..=max_d {
                let vc = slice_vert_counts(&g);
                let min_v = *vc.iter().min().unwrap_or(&0);
                if min_v > max_minv {
                    max_minv = min_v;
                }
                let ok_ring = has_closed_label_walk(&g, &ring12[d % 12]);
                println!("  ring (1,1) d={} edges={} minV={} closed_ring_walk={}", d, graph_edges(&g), min_v, ok_ring);
                assert!(ok_ring, "CRITICAL: true ring lost at d={}!", d);
                if d < max_d {
                    g = fast_step(&model, g);
                    g = paired_fuse(g, 10);
                    g = support_exact(g, threads);
                    g = paired_fuse(g, 10);
                }
            }
            assert!(max_minv > 512, "expected multi-batch support exercise (max_minv={})", max_minv);
            println!("  DEEP RING (1,1) MULTI-BATCH EXACT SUPPORT PASS (max_minV={})!", max_minv);

            println!("=== RUST AUDIT B: Compat bit-for-bit replay of (2,2) all 41 depths ===");
            let exp_2_2: Vec<usize> = vec![
                114,154,382,500,1206,1642,2992,3668,6550,7204,14888,17474,37740,39514,58858,82619,
                111202,163420,218829,288172,372479,442963,467138,564109,663111,671521,784147,998817,
                1147735,1156704,1198257,1194700,1087614,1018819,778228,318599,115060,75176,22600,3332,0
            ];
            let exp_2_2_c: Vec<(usize,usize)> = vec![
                (5,5),(5,5),(6,6),(4,4),(5,5),(5,5),(5,5),(5,5),(4,4),(5,5),(6,6),(4,4),(3,3),(2,2),(2,2)
            ];
            let r22 = run_pair(&model, 2, 2, None, 45, usize::MAX, false, 3, 4, threads, None, None, false);
            assert_eq!(r22.counts, exp_2_2, "(2,2) compat counts mismatch!");
            let got_22_c: Vec<(usize,usize)> = r22.contact24_tests.iter().map(|&(_,a,b)| (a,b)).collect();
            assert_eq!(got_22_c, exp_2_2_c, "(2,2) compat contacts mismatch!");
            println!("  (2,2) compat bit-for-bit replay: EXACT MATCH on all 41 depths & 15 contacts!");

            println!("=== RUST AUDIT C: Synthetic physical3 48-cycle positive/negative contact control ===");
            // Build a 48-slice single-cycle graph matching shift=2 (ok on 0..23, ok_opp on 24..47)
            let mut syn: Graph = Vec::with_capacity(SLICE_COUNT);
            for t in 0..SLICE_COUNT {
                let phase = (t + 2) & 3;
                let lbl = (0..128).find(|&z| {
                    let m = if t < 24 { model.ok[z] } else { model.ok_opp[z] };
                    ((m >> phase) & 1) != 0
                }).unwrap() as u32;
                syn.push(vec![pack_edge(0, 0, lbl)]);
            }
            assert_eq!(contact24(&model, &syn, 0), 0, "contact24 missed valid shift=2!");
            for s in 0..4 {
                let cl = contact48_phase(&model, &syn, 0, s, 1);
                if s == 2 {
                    assert_eq!(graph_edges(&cl), 48, "contact48_phase missed valid shift=2!");
                    assert!(extract_closed_walk(&cl).is_some());
                } else {
                    assert_eq!(graph_edges(&cl), 0, "contact48_phase false positive at shift={}!", s);
                }
            }
            println!("  contact24 & contact48_phase positive/negative control: PASS!");
            println!("ALL RUST SELF-AUDITS PASSED!");
        }
        "shard" => {
            let ckpt_path = &args[3];
            let start_d: usize = args[4].parse().unwrap();
            let i: usize = args[5].parse().unwrap();
            let j: usize = args[6].parse().unwrap();
            let max_depth: usize = args[7].parse().unwrap();
            let edge_cap: usize = args[8].parse().unwrap();
            let shard_size: usize = args[9].parse().unwrap();
            let threads: usize = args[10].parse().unwrap();
            let witness_dir = &args[11];
            let log_path = &args[12];
            run_sharded(
                &model,
                ckpt_path,
                start_d,
                i,
                j,
                max_depth,
                edge_cap,
                shard_size,
                threads,
                witness_dir,
                log_path,
            );
        }
        _ => {
            eprintln!("Unknown command: {}", cmd);
            std::process::exit(1);
        }
    }
}
