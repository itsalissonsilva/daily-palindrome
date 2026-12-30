"""Find ALL minimal universal forbidden interior factors up to length 5 for:
  - Depth >= 4 (G U SG U SSG U SSSG) on ALL of F = {0..9}^*
    (which covers 100% of ALL possible 196 hits via `Continuum.decimal_late_growth`!)
AND compute exact terminal-F subset-DFA spectral radii for multi-growth schedules:
  GG, SGG, GSG, GGS, GSSG, SGSG, GSSS, SSSG, GGSG (known 0!), etc.
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple
import numpy as np

from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S
from find_minimal_forbidden_F_factors import build_interior_nfa


def find_forbidden_factors_fast(scheds: List[str], max_len: int = 5) -> Dict[int, List[Tuple[int, ...]]]:
    """Optimized bitmask BFS for minimal forbidden interior factors across union of `scheds`."""
    nfas = []
    for sc in scheds:
        t0 = time.perf_counter()
        stacks, trans = build_interior_nfa(sc)
        n = len(stacks)
        masks: List[List[int]] = [[0] * 10 for _ in range(n)]
        for i in range(n):
            for q in range(10):
                m = 0
                for j in trans[i][q]:
                    m |= (1 << j)
                masks[i][q] = m
        all_mask = (1 << n) - 1
        print(f"  Built interior NFA for {sc:5s}: {n:5d} reachable stacks ({time.perf_counter()-t0:.2f}s)", flush=True)
        nfas.append((sc, n, masks, all_mask))

    # Memoize (sched_idx, mask, q) -> next_mask! Huge speedup because many prefixes reach the same mask!
    step_cache: List[Dict[Tuple[int, int], int]] = [{} for _ in nfas]

    def step_mask(k: int, cur_mask: int, q: int) -> int:
        if cur_mask == 0:
            return 0
        key = (cur_mask, q)
        cache = step_cache[k]
        res = cache.get(key)
        if res is not None:
            return res
        masks = nfas[k][2]
        out = 0
        m = cur_mask
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            out |= masks[idx][q]
            m ^= lsb
        cache[key] = out
        return out

    found_by_len: Dict[int, List[Tuple[int, ...]]] = {L: [] for L in range(1, max_len + 1)}
    minimal_set: Set[Tuple[int, ...]] = set()

    def has_forbidden_subword(w: Tuple[int, ...]) -> bool:
        L = len(w)
        for i in range(L):
            for j in range(i + 1, L + 1):
                if (i > 0 or j < L) and w[i:j] in minimal_set:
                    return True
        return False

    init_state = tuple(all_mask for _, _, _, all_mask in nfas)
    frontier: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = [((), init_state)]
    num_k = len(nfas)

    for L in range(1, max_len + 1):
        tL = time.perf_counter()
        nxt_frontier = []
        dead_L = []
        for w, st_masks in frontier:
            for q in range(10):
                nw = w + (q,)
                if L >= 2 and has_forbidden_subword(nw):
                    continue
                n_masks = tuple(step_mask(k, st_masks[k], q) for k in range(num_k))
                if all(m == 0 for m in n_masks):
                    dead_L.append(nw)
                    minimal_set.add(nw)
                elif L < max_len:
                    nxt_frontier.append((nw, n_masks))
        found_by_len[L] = dead_L
        print(
            f"  Length {L}: {len(dead_L):5d} NEW minimal forbidden factors (survivors={len(nxt_frontier):6d}) "
            f"cache_sizes={[len(c) for c in step_cache]} sample={dead_L[:10]} ({time.perf_counter()-tL:.2f}s)",
            flush=True,
        )
        frontier = nxt_frontier
    return found_by_len


def exact_terminal_f_dfa_lambda(sched: str, max_q: int = 9, max_dfa_states: int = 35000) -> dict[str, object]:
    """Build exact determinized subset-DFA reading terminal q in 0..max_q (relaxed right boundary)
    and compute its exact Perron-Frobenius spectral radius."""
    t0 = time.perf_counter()
    init_stack = tuple(FRAME_G if ch == "G" else FRAME_S for ch in sched)

    def advance_stack(stack: tuple[tuple[int, int, int], ...], q: int) -> set[tuple[tuple[int, int, int], ...]]:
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

    start = frozenset({init_stack})
    ids = {start: 0}
    todo = deque([start])
    edges: list[dict[int, int]] = []

    while todo:
        S = todo.popleft()
        emap: dict[int, int] = {}
        for q in range(max_q + 1):
            nxt_set = set()
            for st in S:
                nxt_set |= advance_stack(st, q)
            if not nxt_set:
                continue
            fs = frozenset(nxt_set)
            tid = ids.get(fs)
            if tid is None:
                tid = len(ids)
                if tid > max_dfa_states:
                    dt = time.perf_counter() - t0
                    print(f"  sched={sched:6s} F_<={max_q}: CAPPED at {tid} states ({dt:.2f}s)", flush=True)
                    return {"sched": sched, "max_q": max_q, "capped": True, "states": tid}
                ids[fs] = tid
                todo.append(fs)
            emap[q] = tid
        edges.append(emap)

    n = len(ids)
    v = np.ones(n, dtype=np.float64)
    lam = 0.0
    for _ in range(300):
        nv = np.zeros(n, dtype=np.float64)
        for i, emap in enumerate(edges):
            s = 0.0
            for j in emap.values():
                s += v[j]
            nv[i] = s
        norm = np.linalg.norm(nv)
        if norm == 0:
            lam = 0.0
            break
        nv /= norm
        lam = float(np.dot(nv, v)) * norm
        v = nv
    nv = np.zeros(n, dtype=np.float64)
    for i, emap in enumerate(edges):
        nv[i] = sum(v[j] for j in emap.values())
    lam = float(np.linalg.norm(nv))
    full_nodes = sum(1 for emap in edges if len(emap) == max_q + 1)
    dt = time.perf_counter() - t0
    print(
        f"  sched={sched:6s} F_<={max_q}: DFA_states={n:5d} (full_deg={full_nodes:5d}) | exact lambda={lam:.8f} ({dt:.2f}s)",
        flush=True,
    )
    return {
        "sched": sched,
        "max_q": max_q,
        "capped": False,
        "states": n,
        "full_deg": full_nodes,
        "lambda": round(lam, 8),
    }


def main() -> None:
    print("=== 1. Depth >= 4 (G U SG U SSG U SSSG) Minimal Forbidden Interior Factors (Length 1..5) in ALL of F ===", flush=True)
    d4_len5 = find_forbidden_factors_fast(["G", "SG", "SSG", "SSSG"], max_len=5)

    # Also check length 5 for G alone (just to see what's killed by G vs SG vs SSG vs SSSG!)
    print("\n=== 2. Single-Schedule Minimal Forbidden Interior Factors (Length 1..4) for G, SG, SSG, SSSG ===", flush=True)
    single_counts = {}
    for sc in ("G", "SG", "SSG", "SSSG"):
        print(f" --- Schedule {sc} ---", flush=True)
        res = find_forbidden_factors_fast([sc], max_len=4)
        single_counts[sc] = {str(k): len(v) for k, v in res.items()}

    print("\n=== 3. Exact Terminal-F Subset-DFA Spectral Radii for Multi-Growth Schedules ===", flush=True)
    # Remember: newest step FIRST!
    # e.g. 'GG' = two growths, 'GSG' = G <- S <- G, 'GGS' = G <- G <- S, 'SGG' = S <- G <- G, 'SSSG' = S <- S <- S <- G
    multi_scheds = ["GG", "GGS", "GSG", "SGG", "GSS", "GSSG", "SGSG", "GGSG", "SSSG"]
    lam_res = []
    for max_q in (8, 9):
        print(f" --- Alphabet F_<={max_q} ---", flush=True)
        for sc in multi_scheds:
            lam_res.append(exact_terminal_f_dfa_lambda(sc, max_q=max_q, max_dfa_states=35000))

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    out = {
        "depth4_G_SG_SSG_SSSG_counts": {str(k): len(v) for k, v in d4_len5.items()},
        "depth4_G_SG_SSG_SSSG_len5_all": [list(w) for w in d4_len5[5]],
        "single_schedule_len4_counts": single_counts,
        "multigrowth_terminal_f_lambda": lam_res,
    }
    (ev_dir / "depth4_forbidden_and_multigrowth_entropy.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/depth4_forbidden_and_multigrowth_entropy.json.", flush=True)


if __name__ == "__main__":
    main()
