"""Compute exact spectral radii of the TINY GrowthCode-based forward NFAs for:
  1. Depth >= 4 schedules covering 100% of possible 196 hits:
       G    (10 states)
       SG   (12 * 4 = 48 states!)
       SSG  (12 * 16 = 192 states!)
       SSSG (12 * 64 = 768 states!)
     Because EVERY reachable length-m prefix w in F has >= 1 witness path in the forward NFA
     (GrowthCode c_0..c_m + stay carry bits), the NFA path count upper-bounds the number of
     reachable F-words (NO subset-DFA blowup needed!!)!
     Wait: to avoid trivial multiplicity from identical output `q`, we can ALSO collapse
     edges that produce the SAME `(next_state, q)` (deduplicating `(s, q) -> s'` edges!!),
     which is STILL 100% rigorous for Lean 4 (each valid `(word, path)` is counted ONCE per
     distinct state sequence, OR even tighter: deduplicating `(s, s')` by counting distinct `q`s!).
  2. Multi-growth schedules (GG, GSG, GSSG, GGS, SGG, GSGSG):
     Check both NFA spectral radius AND exact terminal-F word counts N(m) for m = 1..7 to see
     how fast terminal-F entropy drops with 2 and 3 growths!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
import numpy as np


def swap_edge(x: int) -> int:
    if x == 0:
        return 11
    if x == 11:
        return 0
    return x


def stay_layer_trans(p_in: int, a: int, b: int) -> list[tuple[int, int, int]]:
    """Given input pair-sum p_in in 0..18 and stay state (a=c_lo_in, b=c_hi_out),
    returns all valid (p_out, f=c_lo_out, e=c_hi_in) with (p_in + e)//10 == b."""
    lo = (p_in + a) % 10
    f = (p_in + a) // 10
    out = []
    for e in (0, 1):
        if (p_in + e) // 10 == b:
            hi = (p_in + e) % 10
            out.append((lo + hi, f, e))
    return out


def compute_sk_g_nfa_lambda(k_stays: int, max_q: int = 9) -> dict:
    """Build the EXACT compact GrowthCode + k-Stays forward NFA (12 * 4^k states!):
    State = (c in 0..11, stay_1=(a1,b1), ..., stay_k=(ak,bk)).
    From state s, pick next c' in 0..11:
      p_0 = c + swap_edge(c') - 2  (must be in 0..18; Note: since c, c' in 0..11, p_0 in -2..20)
      Propagate p_0 through k Stay layers -> (p_k, next_stays).
      Keep ONLY transitions with p_k <= max_q!
    Count DISTINCT `(s, p_k, s')` transitions (Wait: to upper-bound distinct output words w = (q_0..q_{m-1}),
    for each fixed `(s, q)` we can pick ANY `s'`, so the matrix entry M[s, s'] = #{distinct q in 0..max_q
    such that s --q--> s'} — wait: if a word w has 2 paths s -> s1 and s -> s2 on the SAME q, BOTH are
    counted in the matrix sum, so `sum_{s'} M^m[s0, s'] >= #{accepted words w of length m}` ALWAYS holds!!).
    Even sharper: restrict to states REACHABLE from init `(c=1, (0,0), ..., (0,0))` and CO-REACHABLE
    (actually all states have out-edges, let's prune dead states!).
    """
    t0 = time.perf_counter()
    from itertools import product

    # State indexing: c in 0..11, stays in {0,1,2,3}^k
    num_stays = 4 ** k_stays
    N = 12 * num_stays

    def enc(c: int, st_code: int) -> int:
        return c * num_stays + st_code

    # Build sparse transitions: adj[u] = set of (q, v)
    adj: list[set[tuple[int, int]]] = [set() for _ in range(N)]
    for c in range(12):
        for c_next in range(12):
            p0 = c + swap_edge(c_next) - 2
            if not (0 <= p0 <= 18):
                continue
            for st_code in range(num_stays):
                u = enc(c, st_code)
                # Decode k stay states
                cur = [(p0, 0)]
                tmp = st_code
                st_list = []
                for _ in range(k_stays):
                    st_list.append(tmp % 4)
                    tmp //= 4
                for layer in range(k_stays):
                    ab = st_list[layer]
                    a, b = ab // 2, ab % 2
                    nxt = []
                    mult = 4 ** layer
                    for pin, acc_code in cur:
                        for pout, f, e in stay_layer_trans(pin, a, b):
                            nxt.append((pout, acc_code + (2 * f + e) * mult))
                    cur = nxt
                    if not cur:
                        break
                for pk, nxt_code in cur:
                    if pk <= max_q:
                        v = enc(c_next, nxt_code)
                        adj[u].add((pk, v))

    # Restrict to reachable states from init = (c=1, st_code=0)
    init_u = enc(1, 0)
    reach = {init_u}
    queue = [init_u]
    idx = 0
    while idx < len(queue):
        u = queue[idx]
        idx += 1
        for _, v in adj[u]:
            if v not in reach:
                reach.add(v)
                queue.append(v)

    rlist = sorted(reach)
    rid = {u: i for i, u in enumerate(rlist)}
    R = len(rlist)

    # Matrix M[i, j] = number of distinct q such that i --q--> j
    # (Upper bound on distinct accepted words: every accepted word w has >=1 path, and distinct words have distinct
    # (q_0..q_{m-1}) labels so they can never collide in the labeled-path count! Even if one word has multiple paths,
    # total labeled paths >= total accepted words!)
    M = np.zeros((R, R), dtype=np.float64)
    for i, u in enumerate(rlist):
        for q, v in adj[u]:
            M[i, rid[v]] += 1.0

    # Also compute exact labeled-path spectral radius (power iteration)
    v = np.ones(R, dtype=np.float64)
    lam = 0.0
    for _ in range(250):
        nv = M @ v
        norm = float(np.linalg.norm(nv))
        if norm == 0:
            lam = 0.0
            break
        nv /= norm
        lam = float(np.dot(nv, v)) * norm
        v = nv
    nv = M @ v
    lam = float(np.linalg.norm(nv))

    # Also check: what is the MAXIMUM multiplicity of `(u, q) -> {v}`?
    max_deg_q = 0
    total_q_branch = 0
    total_uq = 0
    for u in rlist:
        by_q: dict[int, int] = {}
        for q, v in adj[u]:
            by_q[q] = by_q.get(q, 0) + 1
        for cnt in by_q.values():
            max_deg_q = max(max_deg_q, cnt)
            total_q_branch += cnt
            total_uq += 1
    avg_q_branch = total_q_branch / max(1, total_uq)

    sched = "S" * k_stays + "G"
    dt = time.perf_counter() - t0
    print(
        f"  sched={sched:5s} F_<={max_q}: reach_NFA={R:4d}/{N:4d} | lambda_NFA = {lam:10.6f} | "
        f"max_q_branch={max_deg_q:2d}, avg_q_branch={avg_q_branch:.3f} ({dt:.2f}s)",
        flush=True,
    )
    return {
        "sched": sched,
        "max_q": max_q,
        "total_states": N,
        "reach_states": R,
        "lambda_NFA": round(lam, 6),
        "max_q_branch": max_deg_q,
        "avg_q_branch": round(avg_q_branch, 4),
    }


def exact_word_counts_multigrowth(sched: str, max_m: int = 6) -> dict:
    """Compute EXACT number of distinct accepted terminal-F words of lengths m = 1..max_m
    for multi-growth schedules (e.g. GG, GSG, GSSG, GGS, SGG, GGG) using bitmask-free DFS/BFS
    over subset states with depth <= max_m (no need to build full DFA!)."""
    from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S

    t0 = time.perf_counter()
    init_stack = tuple(FRAME_G if ch == "G" else FRAME_S for ch in sched)

    def advance_stack(stack, q):
        cur = [(q, ())]
        for f in stack:
            nxt = []
            for sym, acc in cur:
                for u, nf in EDGE_TBL.get((f, sym), ()):
                    nxt.append((u, acc + (nf,)))
            cur = nxt
            if not cur:
                return set()
        return {acc for _, acc in cur}

    # Layer-by-layer subset-state DP: counts[frozenset_of_stacks] = number of distinct words reaching it!
    layer: dict[frozenset, int] = {frozenset({init_stack}): 1}
    counts = []
    ratios = []
    for m in range(1, max_m + 1):
        nxt_layer: dict[frozenset, int] = {}
        # Memoize single-stack transitions within this layer
        st_cache: dict[tuple, set] = {}
        for S, cnt in layer.items():
            for q in range(10):
                ns = set()
                for st in S:
                    key = (st, q)
                    res = st_cache.get(key)
                    if res is None:
                        res = advance_stack(st, q)
                        st_cache[key] = res
                    ns |= res
                if ns:
                    fs = frozenset(ns)
                    nxt_layer[fs] = nxt_layer.get(fs, 0) + cnt
        tot = sum(nxt_layer.values())
        prev_tot = counts[-1] if counts else 1
        counts.append(tot)
        ratios.append(round(tot / prev_tot, 5) if prev_tot else 0.0)
        layer = nxt_layer
        if len(layer) > 25000:
            break
    dt = time.perf_counter() - t0
    print(
        f"  Multi-growth {sched:6s} exact N(1..{len(counts)}): counts={counts} | ratios={ratios} | "
        f"final_layer_states={len(layer)} ({dt:.2f}s)",
        flush=True,
    )
    return {"sched": sched, "counts": counts, "ratios": ratios, "final_layer_states": len(layer)}


def main() -> None:
    print("=== 1. Compact GrowthCode + k-Stay Forward NFA Spectral Radii (Upper Bounds on Depth >= 4!) ===", flush=True)
    nfa_res = []
    for max_q in (8, 9):
        print(f" --- Alphabet F_<={max_q} ---", flush=True)
        for k in (0, 1, 2, 3):
            nfa_res.append(compute_sk_g_nfa_lambda(k, max_q=max_q))

    print("\n=== 2. Exact Terminal-F Prefix Counts N(m) & Ratios for Multi-Growth Schedules ===", flush=True)
    mg_res = []
    for sc in ("G", "SG", "GG", "GSG", "GSSG", "SGG", "GGS", "GGG"):
        mg_res.append(exact_word_counts_multigrowth(sc, max_m=7))

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "nfa_growthcode_and_multigrowth.json").write_text(
        json.dumps({"nfa_bounds": nfa_res, "multigrowth_counts": mg_res}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/nfa_growthcode_and_multigrowth.json.", flush=True)


if __name__ == "__main__":
    main()
