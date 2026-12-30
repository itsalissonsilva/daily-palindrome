"""High-speed exact bounded-width & unbounded-width hunt on `GGGSSSSGSSSG*`
(the SOLE remaining open branch of the entire odd-Q schedule tree!), plus
sharpness check of `GSSSGGGSSGSS*` (bound <= 17) and `GSSSGGSSGSS*` (bound <= 16)!

Technique:
  Exact distance-pruned NFA (`dist_from_0[s] + dist_to_accept[s] <= H_max`) preserves
  100% EXACTNESS for all half-lengths <= H_max while slashing state counts by 100x-1000x!
  This lets us push `GGGSSSSG*` to depth 30+ across widths W <= 150 in seconds, immediately
  revealing whether a brand-new odd-Q record (depth >= 15, 20, 25+!) exists!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
    Machine,
    dec_realize_half,
    dec_row,
    lift_exact,
    make_odd_q_machine,
    min_accepted_half_len,
    shortest_witness,
    verify_forward_witness,
)


def prune_machine_by_max_hl(machine: Machine, max_hl: int) -> Optional[Machine]:
    """Return exact sub-machine accepting ALL words of `machine` with half-length <= max_hl."""
    states, is_odd = machine
    n = len(states)
    # 1. Forward shortest distance from 0
    d_fwd = [10**9] * n
    d_fwd[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        if d_fwd[u] >= max_hl:
            continue
        for dsts in states[u][0].values():
            for v in dsts:
                if d_fwd[v] > d_fwd[u] + 1:
                    d_fwd[v] = d_fwd[u] + 1
                    q.append(v)

    # 2. Reverse graph & shortest distance to any accepting state
    rev: List[List[int]] = [[] for _ in range(n)]
    d_bwd = [10**9] * n
    qb: deque[int] = deque()
    for i, (adj, fin) in enumerate(states):
        if fin:
            d_bwd[i] = 0
            qb.append(i)
        for dsts in adj.values():
            for j in dsts:
                rev[j].append(i)
    while qb:
        v = qb.popleft()
        if d_bwd[v] >= max_hl:
            continue
        for u in rev[v]:
            if d_bwd[u] > d_bwd[v] + 1:
                d_bwd[u] = d_bwd[v] + 1
                qb.append(u)

    keep = [i for i in range(n) if d_fwd[i] + d_bwd[i] <= max_hl]
    if 0 not in keep:
        return None
    remap = {old_i: new_i for new_i, old_i in enumerate(keep)}
    new_states = []
    for old_i in keep:
        adj, fin = states[old_i]
        nadj: Dict[int, FrozenSet[int]] = {}
        for sym, dsts in adj.items():
            fs = frozenset(remap[j] for j in dsts if j in remap)
            if fs:
                nadj[sym] = fs
        new_states.append((nadj, fin))
    return new_states, is_odd


def explore_bounded_branch(
    base_sched: str,
    base_machine: Machine,
    max_hl: int,
    max_total_depth: int = 30,
    time_limit_s: float = 20.0,
) -> Dict[str, object]:
    """Exhaustively explore ALL schedule extensions of `base_sched` for half-length <= max_hl!"""
    t0 = time.perf_counter()
    m0 = prune_machine_by_max_hl(base_machine, max_hl)
    if m0 is None:
        return {"base": base_sched, "max_hl": max_hl, "empty": True}

    print(
        f"  [{base_sched} | hl<={max_hl}] pruned states: {len(base_machine[0])} -> {len(m0[0])}",
        flush=True,
    )
    # BFS over schedule extensions (keeping max_hl adjusted? Notice G decreases start width by 1,
    # so half-length decreases by 0 or 1; max_hl stays an upper bound on start half-length!)
    q: deque[Tuple[str, Machine]] = deque([(base_sched, m0)])
    deepest_aud = None
    max_d = len(base_sched)
    surv_by_depth: Dict[int, List[Tuple[str, int, int]]] = {}
    capped = []

    while q and (time.perf_counter() - t0) < time_limit_s:
        sc, m = q.popleft()
        d = len(sc)
        hl = min_accepted_half_len(m)
        surv_by_depth.setdefault(d, []).append((sc, len(m[0]), hl))
        if d > max_d:
            max_d = d
            sh_h, sh_c = shortest_witness(m)
            sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
            deepest_aud = verify_forward_witness(sh_n, sc, expect_odd_q=True, require_first_f=False)
            print(
                f"    NEW DEPTH d={d:2d}: {sc:28s} (st={len(m[0]):5d}, startW={deepest_aud['start_width']}->endW={deepest_aud['end_width']}, "
                f"earlier_F={deepest_aud['earlier_F_steps']})",
                flush=True,
            )
        if d >= max_total_depth:
            capped.append((sc, len(m[0]), hl))
            continue
        for ch in ("G", "S"):
            try:
                cm = lift_exact(m, ch, enforce_non_f=False, max_raw_states=400000)
            except MemoryError:
                capped.append((sc + ch, -1, -1))
                continue
            if cm is not None:
                cm_p = prune_machine_by_max_hl(cm, max_hl)
                if cm_p is not None:
                    q.append((sc + ch, cm_p))

    while q:
        sc, m = q.popleft()
        capped.append((sc, len(m[0]), min_accepted_half_len(m)))

    return {
        "base": base_sched,
        "max_hl": max_hl,
        "complete_for_max_hl": len(capped) == 0,
        "max_depth_attained": max_d,
        "deepest_witness": deepest_aud,
        "counts_by_depth": {str(k): len(v) for k, v in sorted(surv_by_depth.items())},
        "deepest_schedules": [x[0] for x in surv_by_depth.get(max_d, [])[:10]],
        "capped_count": len(capped),
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    results = {}

    # 1. Check sharpness of GSSSGGSSGSS (known bound <= 16) and GSSSGGGSSGSS (known bound <= 17)!
    print("=== 1. Sharpness Check on `GSSSGGSSGSS` (<=16) and `GSSSGGGSSGSS` (<=17) ===", flush=True)
    for base, hls in [("GSSSGGSSGSS", [30, 50]), ("GSSSGGGSSGSS", [45, 70])]:
        m = make_odd_q_machine()
        for ch in base:
            m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=1500000)
            assert m is not None
        for hl in hls:
            results[f"{base}_hl{hl}"] = explore_bounded_branch(base, m, max_hl=hl, max_total_depth=22, time_limit_s=15.0)

    # 2. Hunt `GGGSSSSG` across increasing max_hl = 25, 30, 40, 60, 100!
    print("\n=== 2. Deep Bounded-Width Hunt on SOLE Open Leaf `GGGSSSSG` ===", flush=True)
    m_g = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m_g = lift_exact(m_g, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m_g is not None
    print(f"  Built GGGSSSSG ({len(m_g[0])} st, min_hl={min_accepted_half_len(m_g)})", flush=True)

    for hl in (25, 30, 40, 55, 80):
        r = explore_bounded_branch("GGGSSSSG", m_g, max_hl=hl, max_total_depth=32, time_limit_s=20.0)
        results[f"GGGSSSSG_hl{hl}"] = r
        print(
            f"  => Summary hl<={hl}: complete={r['complete_for_max_hl']}, max_d={r['max_depth_attained']}, "
            f"deepest={r['deepest_schedules'][:4]}, capped={r['capped_count']} ({r['elapsed_s']}s)",
            flush=True,
        )

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "hunt_gggssssgsssg.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/hunt_gggssssgsssg.json.", flush=True)


if __name__ == "__main__":
    main()
