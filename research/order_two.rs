// Exhaustive quotient search on the seven-field event word.
// Compile with rustc -O --edition 2021 research/order_two.rs -o order_two.exe
use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::time::Instant;

type Word = Box<[u8]>;
const N: usize = 64;
const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Letter {
    src: u8,
    dst: u8,
    sum: u8,
    high_in: u8,
    emitted: u8,
}

fn free(w: &[u8]) -> bool {
    w.last().unwrap() < &25 && w[..w.len() - 1].iter().all(|&x| x < 10)
}

struct Fiber {
    fuel: usize,
    list: [Letter; N],
    counts: [u8; N],
    pair: [[u16; N]; N],
    // order of letter indices in a path. The initial and final markers are fixed.
    chosen: [u8; N],
    possible: [u64; 80],
    n: usize,
    types: usize,
    output: [u8; N],
    term: [u8; 2],
    term_len: usize,
    target: u8,
}

impl Fiber {
    fn new(w: &[u8]) -> Fiber {
        let m = w.len() - 1;
        let odd = w[m] != 19;
        let width = 2 * m + odd as usize;
        assert!(m + 2 <= N && m >= 1);
        let mut y = [0u8; 2 * N + 1];
        let mut c = [0u8; 2 * N + 1];
        for i in 0..width {
            let a = i.min(width - 1 - i);
            let p = if a == m { 2 * (w[m] - 20) } else { w[a] };
            let x = p + c[i];
            c[i + 1] = x / 10;
            y[i] = x % 10;
        }
        let g = c[width];
        y[width] = g;
        let state = |i: usize| {
            40 * g + 20 * c[i] + 10 * c[width - i] + if g == 1 { y[width - i] } else { 0 }
        };
        let width2 = width + g as usize;
        let mut a = Fiber {
            fuel: usize::MAX,
            list: [Letter::default(); N],
            counts: [0; N],
            pair: [[0; N]; N],
            chosen: [0; N],
            possible: [0; 80],
            n: m,
            types: 0,
            output: [0; N],
            term: [0; 2],
            term_len: 1 + (width2 / 2 - m),
            target: state(m),
        };
        a.term[a.term_len - 1] = if width2 % 2 == 0 {
            19
        } else {
            20 + y[width2 / 2]
        };
        if a.term_len == 2 {
            a.term[0] = y[m] + y[m + 1];
        }
        let mut ids = [0usize; N];
        for i in 0..m {
            let letter = Letter {
                src: state(i),
                dst: state(i + 1),
                sum: w[i],
                high_in: c[width - 1 - i],
                emitted: y[i] + y[width2 - 1 - i],
            };
            // Reserve index 0 for the unique first event even if a later tuple matches.
            let j = if i == 0 {
                0
            } else {
                (1..a.types)
                    .find(|&k| a.list[k] == letter)
                    .unwrap_or(a.types)
            };
            ids[i] = j;
            if j == a.types {
                a.list[j] = letter;
                a.types += 1;
            }
            if i == 0 {
                a.output[0] = letter.emitted;
                continue;
            }
            a.possible[letter.src as usize] |= 1u64 << j;
            a.counts[j] += 1;
            for &k in &ids[1..i] {
                a.pair[k][j] += 1;
            }
        }
        a
    }

    fn visit(&mut self, pos: usize, src: u8, f: &mut impl FnMut(&[u8], &[u8])) {
        if self.fuel == 0 {
            return;
        }
        self.fuel -= 1;
        if pos == self.n {
            assert_eq!(src, self.target);
            let end = pos + self.term_len;
            self.output[pos..end].copy_from_slice(&self.term[..self.term_len]);
            f(&self.chosen[..pos], &self.output[..end]);
            return;
        }
        let mut bits = self.possible[src as usize];
        while bits > 0 {
            let e = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if self.counts[e] == 0 {
                continue;
            }
            self.counts[e] -= 1;
            let p = &mut self.pair[e];
            let allowed = (1..self.types).all(|i| p[i] >= self.counts[i] as u16);
            if allowed {
                for i in 1..self.types {
                    p[i] -= self.counts[i] as u16;
                }
                self.chosen[pos] = self.list[e].sum;
                self.output[pos] = self.list[e].emitted;
                self.visit(pos + 1, self.list[e].dst, f);
                let p = &mut self.pair[e];
                for i in 1..self.types {
                    p[i] += self.counts[i] as u16;
                }
            }
            self.counts[e] += 1;
        }
    }

    fn enumerate(&mut self, mut f: impl FnMut(&[u8], &[u8])) {
        self.chosen[0] = self.list[0].sum;
        self.visit(1, self.list[0].dst, &mut f)
    }
}

#[derive(Copy, Clone)]
struct Jump {
    prev: u32,
    time: u16,
    choice: u32,
}

fn replay(t: usize, last: u32, trace: &[Jump]) {
    show_path(t, last, trace, true);
}
fn show_path(t: usize, last: u32, trace: &[Jump], hit: bool) {
    let mut walk = Vec::new();
    let mut p = last;
    while p != NONE {
        let j = trace[p as usize];
        walk.push(j);
        p = j.prev;
    }
    let mut w: Word = vec![7, 29].into_boxed_slice();
    for i in 0..t {
        let mut use_choice = 0;
        if walk.last().is_some_and(|j| j.time as usize == i) {
            use_choice = walk.pop().unwrap().choice;
        }
        let mut z = None;
        let mut ix = 0;
        Fiber::new(&w).enumerate(|r, v| {
            if (use_choice == 0 && r == &w[..w.len() - 1]) || ix + 1 == use_choice {
                if use_choice > 0 {
                    println!("substitute {} {:?} end {}", i, r, w.last().unwrap());
                }
                z = Some(Word::from(v));
            }
            ix += 1;
        });
        w = z.unwrap();
    }
    assert!(walk.is_empty());
    if !hit {
        println!("reached {} {:?}", t, w);
        return;
    }
    assert!(free(&w));
    println!("free {} {:?}", t, w);
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let depth = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(160usize);
    let cap = args
        .get(2)
        .map(|s| s.parse().unwrap())
        .unwrap_or(1_000_000usize);
    let mut trace: Vec<Jump> = Vec::new();
    let start = Instant::now();
    let mut layer: Vec<(Word, u32)> = vec![(vec![7, 29].into_boxed_slice(), NONE)];
    println!("t direct signatures representatives next jumps seconds");
    for t in 0..=depth {
        for (w, last) in &layer {
            if free(w) {
                replay(t, *last, &trace);
                return;
            }
        }
        if t == depth && args.len() > 3 {
            beam(
                layer,
                trace,
                t,
                args[3].parse().unwrap(),
                args[4].parse().unwrap(),
            );
            return;
        }
        if t == depth {
            println!(
                "no free input through {} inclusive, {} final direct rows",
                t,
                layer.len()
            );
            return;
        }
        let mut skip = vec![false; layer.len()];
        let mut next: HashMap<Word, u32> = HashMap::with_capacity(layer.len() + 1);
        let mut count = 0usize;
        let mut classes = 0;
        for (i, (w, last)) in layer.iter().enumerate() {
            if skip[i] {
                continue;
            }
            classes += 1;
            let mut ix = 0u32;
            let mut has_original = false;
            let mut fiber = Fiber::new(w);
            fiber.enumerate(|r, v| {
                count += 1;
                ix += 1;
                let same = r == &w[..w.len() - 1];
                if same {
                    has_original = true;
                } else {
                    let mut z = [0u8; N];
                    z[..r.len()].copy_from_slice(r);
                    z[r.len()] = w[r.len()];
                    if let Ok(j) = layer.binary_search_by(|(x, _)| x.as_ref().cmp(&z[..=r.len()])) {
                        assert!(j > i);
                        skip[j] = true;
                    }
                }
                if next.len() <= cap {
                    if let Entry::Vacant(z) = next.entry(Word::from(v)) {
                        let prev = if same {
                            *last
                        } else {
                            assert!(trace.len() < NONE as usize && t < 65536);
                            trace.push(Jump {
                                prev: *last,
                                time: t as u16,
                                choice: ix,
                            });
                            (trace.len() - 1) as u32
                        };
                        z.insert(prev);
                    }
                }
            });
            assert!(has_original);
            if next.len() > cap {
                println!(
                    "layer {} incomplete. All layers through {} passed",
                    t + 1,
                    t
                );
                return;
            }
        }
        println!(
            "{} {} {} {} {} {} {:.2}",
            t,
            layer.len(),
            classes,
            count,
            next.len(),
            trace.len(),
            start.elapsed().as_secs_f32()
        );
        layer = next.into_iter().collect();
        layer.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
    }
}

// Count the high pairs of a physical row. A doubled center contributes once.
fn defect(w: &[u8]) -> usize {
    w[..w.len() - 1].iter().filter(|&&x| x >= 10).count() + (*w.last().unwrap() >= 25) as usize
}
fn step(w: &[u8], out: &mut [u8; N]) -> usize {
    let m = w.len() - 1;
    let width = 2 * m + (w[m] != 19) as usize;
    let mut y = [0u8; 2 * N + 1];
    let mut c = 0;
    for i in 0..width {
        let j = i.min(width - 1 - i);
        let x = if j == m { 2 * (w[m] - 20) } else { w[j] };
        let d = x + c;
        y[i] = d % 10;
        c = d / 10;
    }
    let z = width + c as usize;
    y[width] = c;
    for i in 0..z / 2 {
        out[i] = y[i] + y[z - 1 - i];
    }
    out[z / 2] = if z % 2 == 0 { 19 } else { 20 + y[z / 2] };
    z / 2 + 1
}

fn score(w: &[u8]) -> (usize, usize, usize) {
    // Free at time zero or one is independent of the next representative.
    // Use later unmodified images only as a preference, never for exclusion.
    let mut a = [0u8; N];
    let mut b = [0u8; N];
    a[..w.len()].copy_from_slice(w);
    let mut len = w.len();
    let mut best = (usize::MAX, 0, 0);
    for i in 0..=5 {
        let d = defect(&a[..len]);
        let rough = a[..len - 1].windows(2).filter(|x| x[0] != x[1]).count();
        best = best.min((d, rough, i));
        if d == 0 {
            break;
        }
        if i < 5 {
            len = step(&a[..len], &mut b);
            std::mem::swap(&mut a, &mut b);
        }
    }
    best
}
fn beam(mut layer: Vec<(Word, u32)>, mut trace: Vec<Jump>, from: usize, until: usize, k: usize) {
    use std::collections::BTreeMap;
    let mut total = 0usize;
    for t in from..until {
        // At the handoff expand the full layer without storing its image set.
        let mut pool: BTreeMap<((usize, usize, usize), Word), (u32, u32)> = BTreeMap::new();
        let mut checked = 0usize;
        let mut max_fiber = 0usize;
        let mut largest = None;
        let mut best = (usize::MAX, usize::MAX, usize::MAX);
        let mut closest = None;
        for (w, last) in &layer {
            let mut ix = 0u32;
            let mut a = Fiber::new(w);
            if t > from {
                a.fuel = 12000;
            }
            let mut consider = |v: &[u8], choice| {
                checked += 1;
                let s = score(v);
                if s < best {
                    best = s;
                    closest = Some((Word::from(v), *last, choice));
                }
                if pool.len() < k || s <= pool.last_key_value().unwrap().0 .0 {
                    pool.entry((s, Word::from(v))).or_insert((*last, choice));
                    if pool.len() > k {
                        pool.pop_last();
                    }
                }
            };
            if t > from {
                let mut v = [0u8; N];
                let m = step(w, &mut v);
                consider(&v[..m], 0);
            }
            a.enumerate(|r, v| {
                ix += 1;
                if r != &w[..w.len() - 1] {
                    consider(v, ix)
                } else if t == from {
                    consider(v, 0)
                }
            });
            if ix as usize > max_fiber {
                max_fiber = ix as usize;
                largest = Some(w.clone());
            }
            if best.0 == 0 {
                break;
            }
        }
        total += checked;
        println!(
            "ext {t} checked {checked} largest {max_fiber} retained {} closest {:?}",
            pool.len(),
            best
        );
        if t == from {
            println!("largest source {:?}", largest.unwrap());
        }
        if best.0 == 0 || best.0 <= 2 {
            let (v, last, choice) = closest.unwrap();
            let p = if choice == 0 {
                last
            } else {
                trace.push(Jump {
                    prev: last,
                    time: t as u16,
                    choice,
                });
                (trace.len() - 1) as u32
            };
            if best.0 == 0 {
                replay(t + 1 + best.2, p, &trace);
                return;
            }
            println!("near {} {:?} step {}", t + 1, v, best.2);
            if t == from {
                show_path(t + 1, p, &trace, false);
            }
        }
        if t == from {
            println!("no free input through {} inclusive", t + 2);
        }
        layer = pool
            .into_iter()
            .map(|((_, w), (prev, choice))| {
                if choice == 0 {
                    (w, prev)
                } else {
                    trace.push(Jump {
                        prev,
                        time: t as u16,
                        choice,
                    });
                    (w, (trace.len() - 1) as u32)
                }
            })
            .collect();
    }
    println!("directed search completed, total outgoing evaluations {total}");
}
