"""Compute exact & tight upper-bound terminal-F image entropy lambda_term(sigma)
for multi-growth schedules sigma (extending LYC-052's single-growth 6.69 bound!),
plus verify empirical D/W records of known delayed palindromes.
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S

# Note: In LYC-052's notation, a stack of d frames (f_0, f_1, ..., f_{d-1}) reads
# one terminal F-column q in 0..9 from outermost to innermost:
#   f_0 maps q -> u_1 and next frame f'_0
#   f_1 maps u_1 -> u_2 and next frame f'_1
#   ...
#   f_{d-1} maps u_{d-1} -> u_d and next frame f'_{d-1}
# Notice:
#   - At column 0 (outermost), u_k > 0 is required for every layer k = 0..d (including q > 0)!
#   - Interior columns allow u_k in 0..18 and q in 0..9.
#   - For a schedule `sched` (newest first, e.g. "GG", "GSG", "GGS"), the language of
#     terminal F-prefixes of length m having a valid `sched`-history (dropping center
#     constraints -> sound upper bound!) is recognized by an NFA whose states are
#     d-tuples of frames!
#   - Even better: we can determinize (or LYC-052-group!) this NFA on alphabet q in 0..9
#     and compute its EXACT spectral radius lambda_term(sched) (for small NFA / DFA)
#     OR tight upper bound via grouped powerset!


def step_stack(stack: Tuple[Tuple[int, int, int], ...], q: int, is_outer: bool) -> Set[Tuple[Tuple[int, int, int], ...]]:
    """Advance a stack of d frames across one terminal symbol q (newest frame first)."""
    if is_outer and q == 0:
        return set()
    # Recursively pass u through the stack
    cur: List[Tuple[int, Tuple[Tuple[int, int, int], ...]]] = [(q, ())]
    for f in stack:
        nxt: List[Tuple[int, Tuple[Tuple[int, int, int], ...]]] = []
        for sym, pref in cur:
            for u, nf in EDGE_TBL.get((f, sym), ()):
                if is_outer and u == 0:
                    continue
                nxt.append((u, pref + (nf,)))
        cur = nxt
        if not cur:
            return set()
    return {pref for _, pref in cur}


def terminal_f_entropy(sched: str, max_dfa_states: int = 8000, group_prefix_k: Optional[int] = None) -> Dict[str, object]:
    """Compute exact (if DFA <= max_dfa_states) or grouped-powerset upper bound on terminal-F entropy
    for schedule `sched` (newest first), ignoring center constraints (sound upper bound on |T^sched(W) cap F|_W).
    """
    t0 = time.perf_counter()
    init_stack = tuple(FRAME_G if ch == "G" else FRAME_S for ch in sched)

    # First step (outermost column, q in 1..9, u_k > 0)
    # In exact DFA mode, states are frozenset[stack]; state 0 is initial before col 0.
    # In grouped mode (group_prefix_k), split each subset by its first k frames -> nondeterministic
    # upper-bound graph just like LYC-052!
    if group_prefix_k is None:
        # Try exact subset construction (DFA on q in 0..9)!
        # Skip col 0 into initial frontier subsets, or include col 0 as state 0
        init_state: FrozenSet[Tuple[Tuple[int, int, int], ...]] = frozenset({init_stack})
        # Note: state 0 is special (is_outer=True), all subsequent states have is_outer=False!
        sub_to_id: Dict[Tuple[bool, FrozenSet[Tuple[Tuple[int, int, int], ...]]], int] = {(True, init_state): 0}
        queue: deque[Tuple[bool, FrozenSet[Tuple[Tuple[int, int, int], ...]]]] = deque([(True, init_state)])
        adj: List[List[int]] = []
        exceeded = False

        while queue:
            is_outer, subset = queue.popleft()
            row_dsts: List[int] = []
            q_lo = 1 if is_outer else 0
            for q in range(q_lo, 10):
                nxt_set: Set[Tuple[Tuple[int, int, int], ...]] = set()
                for st in subset:
                    nxt_set.update(step_stack(st, q, is_outer=is_outer))
                if not nxt_set:
                    continue
                fs = frozenset(nxt_set)
                key = (False, fs)
                nid = sub_to_id.get(key)
                if nid is None:
                    nid = len(sub_to_id)
                    if nid > max_dfa_states:
                        exceeded = True
                        break
                    sub_to_id[key] = nid
                    queue.append(key)
                row_dsts.append(nid)
            if exceeded:
                break
            adj.append(row_dsts)

        if not exceeded:
            n = len(adj)
            # Power iteration for exact spectral radius (counting multiplicity of letters q -> dst)
            # First prune dead states (no outgoing edges) iteratively? Actually power iteration on A handles them!
            v = [1.0] * n
            lam = 0.0
            for _ in range(120):
                nv = [sum(v[j] for j in adj[i]) for i in range(n)]
                mx = max(nv) if nv else 0.0
                if mx == 0.0:
                    lam = 0.0
                    break
                lam = mx
                v = [x / mx for x in nv]
            # Also exact count at m = 6 and m = 10 from state 0!
            cnt = [1] * n
            for _ in range(6):
                cnt = [sum(cnt[j] for j in adj[i]) for i in range(n)]
            c6 = cnt[0]
            for _ in range(4):
                cnt = [sum(cnt[j] for j in adj[i]) for i in range(n)]
            c10 = cnt[0]
            return {
                "sched": sched,
                "mode": "EXACT_DFA",
                "states": n,
                "lambda": round(lam, 6),
                "count_m6": c6,
                "count_m10": c10,
                "ratio_c10_c6_pow_025": round((c10 / c6) ** 0.25, 5) if c6 > 0 else 0.0,
                "elapsed_s": round(time.perf_counter() - t0, 3),
            }

    # Grouped powerset upper bound (generalizing LYC-052): group stacks by their first `k` frames!
    k = group_prefix_k if group_prefix_k is not None else max(1, len(sched) - 1)
    # Key: (is_outer, prefix_frames, frozenset_of_suffix_frames)
    init_key = (True, init_stack[:k], frozenset({init_stack[k:]}))
    g_to_id = {init_key: 0}
    queue_g = deque([init_key])
    adj_g: List[List[int]] = []
    exceeded = False
    while queue_g:
        is_outer, pref_f, suffs = queue_g.popleft()
        row_dsts = []
        q_lo = 1 if is_outer else 0
        for q in range(q_lo, 10):
            by_pref: Dict[Tuple[Tuple[int, int, int], ...], Set[Tuple[Tuple[int, int, int], ...]]] = {}
            for sf in suffs:
                for nst in step_stack(pref_f + sf, q, is_outer=is_outer):
                    by_pref.setdefault(nst[:k], set()).add(nst[k:])
            for npf, nsfs in by_pref.items():
                key = (False, npf, frozenset(nsfs))
                nid = g_to_id.get(key)
                if nid is None:
                    nid = len(g_to_id)
                    if nid > max_dfa_states:
                        exceeded = True
                        break
                    g_to_id[key] = nid
                    queue_g.append(key)
                row_dsts.append(nid)
            if exceeded:
                break
        if exceeded:
            break
        adj_g.append(row_dsts)

    if exceeded:
        return {"sched": sched, "mode": f"EXCEEDED_{max_dfa_states}", "elapsed_s": round(time.perf_counter() - t0, 3)}

    n = len(adj_g)
    v = [1.0] * n
    lam = 0.0
    for _ in range(120):
        nv = [sum(v[j] for j in adj_g[i]) for i in range(n)]
        mx = max(nv) if nv else 0.0
        if mx == 0.0:
            lam = 0.0
            break
        lam = mx
        v = [x / mx for x in nv]
    return {
        "sched": sched,
        "mode": f"GROUPED_UPPER_k{k}",
        "states": n,
        "lambda": round(lam, 6),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def check_known_delayed_palindromes() -> List[Dict[str, object]]:
    """Audit known delayed palindrome records against D/W and U/W scaling."""
    seeds = [
        ("89", 89),
        ("187", 187),
        ("10911", 10911),
        ("1999291987030606810", 1186060307891929990),
        ("doucette_261", 1186060307891929990),
    ]
    # De-duplicate
    seen = set()
    out = []
    for name, n in seeds:
        if n in seen:
            continue
        seen.add(n)
        u = len(str(n))
        cur = n
        first_f = None
        pal_step = None
        for step_i in range(400):
            s = str(cur)
            if step_i > 0 and s == s[::-1]:
                pal_step = step_i
                break
            ds = [int(c) for c in s]
            if first_f is None and all(a + b < 10 for a, b in zip(ds, reversed(ds))):
                first_f = step_i
                w_f = len(s)
            cur = cur + int(s[::-1])
        out.append({
            "name": name,
            "seed": str(n),
            "U": u,
            "first_F_step": first_f,
            "W_at_first_F": w_f if first_f is not None else None,
            "pal_step": pal_step,
            "D_over_W": round(first_f / w_f, 4) if first_f else None,
            "U_over_W": round(u / w_f, 4) if first_f else None,
            "alpha_avg": round((w_f - u) / first_f, 4) if first_f else None,
        })
    return out


def main() -> None:
    print("=== Terminal-F Image Entropy lambda_term(sigma) across Multi-Growth Schedules ===", flush=True)
    scheds = [
        # Depth 1
        "G", "S",
        # Depth 2
        "GG", "GS", "SG", "SS",
        # Depth 3
        "GGG", "GGS", "GSG", "GSS", "SGG", "SGS", "SSG", "SSS",
        # Depth 4 (multi-growth + single-growth!)
        "GGGG", "GGGS", "GGSG", "GGSS", "GSGG", "GSGS", "GSSG", "GSSS", "SSSG",
    ]
    results = []
    for sc in scheds:
        r = terminal_f_entropy(sc, max_dfa_states=6000)
        if r["mode"].startswith("EXCEEDED"):
            # Fallback to grouped upper bound with k=1 or k=2
            r = terminal_f_entropy(sc, max_dfa_states=6000, group_prefix_k=max(1, len(sc) - 2))
        results.append(r)
        print(
            f"  {sc:6s} | {r['mode']:16s} | states={str(r.get('states')):5s} | "
            f"lambda={str(r.get('lambda')):9s} | c10/c6^0.25={str(r.get('ratio_c10_c6_pow_025'))} ({r['elapsed_s']}s)",
            flush=True,
        )

    print("\n=== Known Delayed Palindrome Scaling Audit ===", flush=True)
    dp = check_known_delayed_palindromes()
    for d in dp:
        print(f"  {d}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "terminal_f_entropy.json").write_text(
        json.dumps({"terminal_f_entropy": results, "delayed_palindromes": dp}, indent=2), encoding="utf-8"
    )


if __name__ == "__main__":
    main()
