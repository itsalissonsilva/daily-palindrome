//! Exact 15-step preimages of the modified time-279 rows.
//! Compile with rustc -O. There are no external dependencies.
//! A vertex has an even-center bit (bit 0), odd-center bits 1 through 10,
//! and arcs consuming one outer pair. Only the first arc carries the
//! cumulative number of growths, encoded as 19 * growths + pair sum.
use std::collections::HashMap;
type Arcs = Vec<(u16, u32)>;
#[derive(Default, Clone)]
struct Node {
    mask: u16,
    edges: Arcs,
}
type Graph = Vec<Node>;
// 0 is the start, 1..4 are stays, 5..44 are growths with a pending digit.
fn bits(u: usize) -> (usize, usize, usize) {
    if u == 0 {
        (0, 0, 10)
    } else if u <= 4 {
        ((u - 1) / 2, (u - 1) % 2, 10)
    } else {
        ((u - 5) / 20, (u - 5) / 10 % 2, (u - 5) % 10)
    }
}
type Edges = Vec<Vec<Vec<(u16, usize)>>>;
fn edges() -> Edges {
    let mut res = vec![vec![Vec::new(); 19]; 45];
    for u in 1..45 {
        let (a, b, h) = bits(u);
        for p in 0..=18 {
            for e in 0..=1 {
                if (p + e) / 10 != b {
                    continue;
                }
                let f = (p + a) / 10;
                let q = (p + a) % 10 + if h == 10 { (p + e) % 10 } else { h };
                let v = if h == 10 {
                    1 + 2 * f + e
                } else {
                    5 + 20 * f + 10 * e + (p + e) % 10
                };
                res[u][q].push((p as u16, v));
                if p > 0 && (u == 1 || u == 16) {
                    res[0][q].push((p as u16, v))
                }
            }
        }
    }
    res
}

// At the center there may be one extra pair in the child, precisely when
// an odd parent grows. The mask encodes all allowed parent centers.
fn close(g: &Graph, n: usize, u: usize) -> u16 {
    let (a, b, h) = bits(u);
    let end = g[n].mask;
    let mut mask = 0u16;
    if u == 0 {
        return 0;
    }
    if a == b && end & (if h == 10 { 1 } else { 2 << h }) != 0 {
        mask = 1;
    }
    for k in 0..10 {
        let v = k * 2 + a;
        if v / 10 != b {
            continue;
        }
        let d = v % 10;
        if if h == 10 {
            end & (2 << d) != 0
        } else {
            g[n].edges
                .iter()
                .any(|&(q, t)| q as usize == d + h && g[t as usize].mask & 1 != 0)
        } {
            mask |= 2 << k
        }
    }
    mask
}
fn incoming(g: &Graph) -> Vec<Arcs> {
    let mut back = vec![vec![]; g.len()];
    for (i, u) in g.iter().enumerate() {
        for &(p, j) in &u.edges {
            back[j as usize].push((p, i as u32));
        }
    }
    back
}
// The graph is cyclic. Start at physical centers and propagate all valid
// carry frames to the exterior, then take the forward reachable product.
fn inverse(g: &Graph, tab: &Edges) -> Graph {
    let mut backbits = [[0u64; 45]; 19];
    for u in 0..45 {
        for q in 0..19 {
            for &(_, v) in &tab[u][q] {
                backbits[q][v] |= 1 << u;
            }
        }
    }
    let back = incoming(g);
    let mut live = vec![0u64; g.len()];
    let mut stack = vec![];
    for (i, u) in g.iter().enumerate() {
        if u.mask == 0 && !u.edges.iter().any(|&(_, k)| g[k as usize].mask & 1 != 0) {
            continue;
        }
        for j in 1..45 {
            if close(g, i, j) != 0 {
                live[i] |= 1 << j;
            }
        }
        if live[i] != 0 {
            stack.push((i, live[i]));
        }
    }
    while let Some((n, s)) = stack.pop() {
        for &(q, i) in &back[n] {
            let mut send = 0;
            let mut r = s;
            while r != 0 {
                send |= backbits[(q % 19) as usize][r.trailing_zeros() as usize];
                r &= r - 1;
            }
            let i = i as usize;
            send &= !live[i];
            if send == 0 {
                continue;
            }
            live[i] |= send;
            stack.push((i, send));
        }
    }
    drop(back);
    if live[0] & 1 == 0 {
        return vec![];
    }
    let mut memo: Vec<Vec<u32>> = vec![vec![]; g.len()];
    let mut todo = vec![(0usize, 0usize)];
    let mut out = vec![];
    let mut h = 0;
    while h < todo.len() {
        let (i, u) = todo[h];
        h += 1;
        let mut edges = vec![];
        let mut near = g[i].mask != 0;
        for &(q, j) in &g[i].edges {
            let j = j as usize;
            near |= g[j].mask & 1 != 0;
            for &(p, v) in &tab[u][(q % 19) as usize] {
                if live[j] & (1 << v) == 0 {
                    continue;
                }
                if memo[j].is_empty() {
                    memo[j] = vec![0; live[j].count_ones() as usize];
                }
                let pos = (live[j] & ((1 << v) - 1)).count_ones() as usize;
                let id = &mut memo[j][pos];
                if *id == 0 {
                    *id = todo.len() as u32;
                    todo.push((j, v));
                }
                edges.push((
                    if i == 0 {
                        p + q / 19 * 19 + if v >= 5 { 19 } else { 0 }
                    } else {
                        p
                    },
                    *id,
                ));
            }
        }
        out.push(Node {
            mask: if near { close(g, i, u) } else { 0 },
            edges,
        });
    }
    out
}
// Equal incoming neighborhoods allow the union of the outgoing languages.
// In the opposite pass, require identical continuations and center masks.
// Merge only exact matches. A distinct tag protects the start vertex.
fn shrink(g: Graph, rev: bool) -> Graph {
    let mut map = vec![u32::MAX; g.len()];
    let mut count = 0u32;
    let back = if rev { incoming(&g) } else { vec![] };
    let mut seen = HashMap::new();
    for z in 0..g.len() {
        let k = if rev { z } else { g.len() - 1 - z };
        let mut sig = if rev {
            back[k].clone()
        } else {
            g[k].edges.clone()
        };
        for t in &mut sig {
            let m = map[t.1 as usize];
            t.1 = if m == u32::MAX {
                t.1 + g.len() as u32
            } else {
                m
            };
        }
        sig.sort_unstable();
        sig.dedup();
        let tag = if k == 0 {
            2048
        } else if rev {
            0
        } else {
            g[k].mask
        };
        map[k] = *seen.entry((tag, sig)).or_insert_with(|| {
            count += 1;
            count - 1
        });
    }
    drop(seen);
    drop(back);
    if count as usize == g.len() {
        return g;
    }
    if !rev {
        for v in &mut map {
            *v = count - 1 - *v;
        }
    }
    assert_eq!(map[0], 0);
    let mut h = vec![Node::default(); count as usize];
    for (k, u) in g.into_iter().enumerate() {
        let v = &mut h[map[k] as usize];
        v.mask |= u.mask;
        v.edges
            .extend(u.edges.into_iter().map(|(p, j)| (p, map[j as usize])));
    }
    for v in &mut h {
        v.edges.sort_unstable();
        v.edges.dedup();
    }
    h
}
fn target(p: &[u16], block: usize) -> Graph {
    let mut g = vec![];
    for (i, &p) in p.iter().enumerate() {
        let mut edges = vec![(p, i as u32 + 1)];
        if i == block {
            edges.push((12, i as u32));
        }
        g.push(Node { mask: 0, edges });
    }
    g.push(Node {
        mask: 1,
        edges: vec![],
    });
    g
}
// Exact length sets. Each bit k in block j stands for 64*j+k pair arcs
// to a physical center. The worklist computes the least fixed point.
fn recover(g: &Graph, base: usize, ask: usize) {
    let back = incoming(g);
    let mut tables: Vec<Vec<u64>> = vec![];
    for _ in 0..=(base + ask) / 64 {
        let mut b = vec![0u64; g.len()];
        let mut pending = vec![];
        let mut queued = vec![false; g.len()];
        for i in 0..g.len() {
            if let Some(last) = tables.last() {
                b[i] = g[i].edges.iter().any(|&(_, j)| last[j as usize] >> 63 != 0) as u64;
            } else {
                b[i] = (g[i].mask != 0) as u64;
            }
            if b[i] > 0 {
                pending.push(i);
                queued[i] = true;
            }
        }
        let mut start = 0;
        while start < pending.len() {
            let i = pending[start];
            start += 1;
            queued[i] = false;
            let upd = b[i] << 1;
            for &(_, j) in &back[i] {
                let j = j as usize;
                if upd & !b[j] != 0 {
                    b[j] |= upd;
                    if !queued[j] {
                        queued[j] = true;
                        pending.push(j);
                    }
                }
            }
            if start > g.len() {
                pending.drain(..start);
                start = 0;
            }
        }
        tables.push(b);
    }
    let accept = |k: usize, v: usize| tables[k / 64][v] >> (k % 64) & 1 != 0;
    let pairs = |n: usize, p: u16| base + n - (p / 19) as usize / 2 - (p / 19 % 2) as usize;
    let arr = (0..=ask)
        .filter(|&n| {
            g[0].edges
                .iter()
                .any(|&(p, i)| accept(pairs(n, p) - 1, i as usize))
        })
        .collect::<Vec<_>>();
    let expected = (2..=ask)
        .filter(|&n| matches!(n, 8 | 22 | 26 | 30 | 34) || (n >= 38 && n % 2 == 0))
        .collect::<Vec<_>>();
    assert_eq!(arr, expected);
    println!(
        "Verified the length classification through {}, with {} accepted lengths.",
        ask,
        arr.len()
    );

    // Keep only vertices where a two-pair extension can be repeated forever.
    // Termination follows from strict deletion on a finite set.
    let mut u = (0..g.len()).map(|v| accept(256, v)).collect::<Vec<bool>>();
    let hop = |u: &[bool]| {
        g.iter()
            .map(|x| x.edges.iter().any(|&(_, j)| u[j as usize]))
            .collect::<Vec<bool>>()
    };
    loop {
        let nx = hop(&hop(&u));
        let mut changed = false;
        for v in 0..g.len() {
            if u[v] && !nx[v] {
                u[v] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    assert!(g[0]
        .edges
        .iter()
        .any(|&(p, v)| p / 19 == 5 && u[v as usize]));
    assert_eq!(pairs(196, 5 * 19), 1 + 256);
    println!(
        "Closed set of {} vertices covers all even n from 196.",
        u.iter().filter(|&&x| x).count()
    );
    // Check one genuine history for each feasible finite case, without
    // referring to any carry state or graph merge during the forward replay.
    for n in arr {
        let &(p, v) = g[0]
            .edges
            .iter()
            .find(|&&(p, v)| accept(pairs(n, p) - 1, v as usize))
            .unwrap();
        let mut k = pairs(n, p) - 1;
        let mut v = v as usize;
        let mut w = vec![p % 19];
        while k > 0 {
            let &(a, t) = g[v]
                .edges
                .iter()
                .find(|&&(_, i)| accept(k - 1, i as usize))
                .unwrap();
            w.push(a);
            v = t as usize;
            k -= 1;
        }
        let center = g[v].mask.trailing_zeros();
        assert!(center <= 10 && (center > 0) == (p / 19 % 2 == 1));
        let mut full = w.clone();
        if center > 0 {
            full.push(2 * (center as u16 - 1));
        }
        full.extend(w.iter().rev());
        assert!(full[0] > 0);
        for _ in 0..15 {
            full = next(&full);
        }
        let half = modified(n);
        assert_eq!(
            full,
            half.iter()
                .chain(half.iter().rev())
                .copied()
                .collect::<Vec<_>>()
        );
        for _ in 0..13 {
            full = next(&full);
        }
        assert!(full.iter().all(|&x| x <= 9));
        if n == 462 || n == 774 {
            let symbols = w
                .iter()
                .map(|&s| char::from_digit(s as u32, 19).unwrap())
                .collect::<String>();
            println!("n={n} growths={} center bit index={center}", p / 19);
            println!("{symbols}");
        }
    }
}

fn next(row: &[u16]) -> Vec<u16> {
    let mut digits = vec![];
    let mut carry = 0;
    for &x in row {
        digits.push((x + carry) % 10);
        carry = (x + carry) / 10;
    }
    if carry == 1 {
        digits.push(1);
    }
    digits
        .iter()
        .zip(digits.iter().rev())
        .map(|(a, b)| a + b)
        .collect()
}

fn modified(n: usize) -> Vec<u16> {
    let digits = b"1000206827388999999095750";
    let mut row: Vec<u16> = digits
        .iter()
        .zip(digits.iter().rev())
        .map(|(a, b)| u16::from(a + b - 2 * b'0'))
        .collect();
    for _ in 0..279 {
        row = next(&row);
    }
    assert_eq!(row.len(), 128);
    row.truncate(64);
    row.splice(46..46, vec![12; n]);
    row
}

fn main() {
    // Two compulsory copies and a loop for every additional copy.
    let mut g = target(&modified(2), 46);
    let tab = edges();
    for i in 1..=15 {
        g = inverse(&g, &tab);
        assert!(!g.is_empty());
        for _ in 0..2 {
            let old = g.len();
            g = shrink(shrink(g, false), true);
            if g.len() == old {
                break;
            }
        }
        println!(
            "depth {i} vertices {} arcs {}",
            g.len(),
            g.iter().map(|v| v.edges.len()).sum::<usize>()
        );
    }
    recover(&g, 64, 774);
}
