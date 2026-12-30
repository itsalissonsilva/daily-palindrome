"""Exact All-Length Transducer Search for Non-9^k Cycling Period-1 Bulks in Base 10:
  1. [6] <-> [12]  (c=0 on 6, c=1 on 12) across ALL valid even schedules L = 2, 4, 6, 8 (both phases!)
  2. [2, 4, 8, 16, 14, 10] (c = 0,0,0,1,1,1) across ALL valid schedules L = 6 (all 6 phases!)
  3. Alternating 9^k bulk across ALL valid schedules L = 10 (all 49 valid schedules!)
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple

from base10_transducer_exhaustive_L10 import solve_transducer_fast, valid_cyclic_scheds


def solve_cycling_p1_bulk(sched: str, bulk_seq: List[int], max_states: int = 80000) -> dict:
    """Exact all-length transducer into a FIXED period-1 cycling bulk `bulk_seq = [B_0, ..., B_{T-1}]`
    where each B_t != 9 has UNIQUE carry c_t = 0 if B_t < 9 else 1!
    Verify bulk_seq evolves cleanly under sched before running BFS!
    """
    T = len(sched)
    assert len(bulk_seq) == T
    gs = [1 if ch == "G" else 0 for ch in sched]
    cs = [0 if B < 9 else 1 for B in bulk_seq]
    # Verify exact bulk evolution!
    for t in range(T):
        B = bulk_seq[t]
        c = cs[t]
        assert (B + c) // 10 == c
        d = (B + c) % 10
        assert d + d == bulk_seq[(t + 1) % T], f"Bad bulk step at t={t}: {B} -> {2*d} != {bulk_seq[(t+1)%T]}"

    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))
    # UNIQUE accepting bulk steady state:
    acc_st = tuple(
        (cs[t], cs[t], ((bulk_seq[t] + cs[t]) % 10) if gs[t] == 1 else -1)
        for t in range(T)
    )

    def transitions(st, is_col0: bool):
        out = []
        a0_start = 1 if is_col0 else 0
        for a0 in range(a0_start, 19):
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, nst_acc = stack.pop()
                if is_col0 and at == 0:
                    continue
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d = lo_s % 10
                c_lo_nxt = lo_s // 10
                g = gs[t]
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // 10 != c_hi_need:
                        continue
                    hi_d = hi_s % 10
                    anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                    if anxt > 18:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.append((a_hist, nst_acc + (nt,)))
                    else:
                        stack.append((t + 1, anxt, a_hist + (anxt,), nst_acc + (nt,)))
        return out

    parent: Dict[tuple, Tuple[Optional[tuple], tuple]] = {}
    q = deque()
    found_witness = None
    capped = False

    for a_vec, nst in transitions(init_st, True):
        if nst == acc_st:
            found_witness = [a_vec]
            break
        if nst not in parent:
            parent[nst] = (None, a_vec)
            q.append(nst)

    while q and found_witness is None:
        if len(parent) >= max_states:
            capped = True
            break
        st = q.popleft()
        for a_vec, nst in transitions(st, False):
            if nst == acc_st:
                path = [a_vec]
                cur = st
                while cur is not None:
                    prev, av = parent[cur]
                    path.append(av)
                    cur = prev
                path.reverse()
                found_witness = path
                break
            if nst not in parent:
                parent[nst] = (st, a_vec)
                q.append(nst)

    witness_rows = [[col[t] for col in found_witness] for t in range(T)] if found_witness else None
    # Check if witness avoids F at every step (either bulk >= 10 OR some prefix col >= 10)!
    avoids_F = None
    if witness_rows is not None:
        avoids_F = all((bulk_seq[t] >= 10 or any(v >= 10 for v in witness_rows[t])) for t in range(T))

    return {
        "sched": sched,
        "bulk_seq": bulk_seq,
        "exists": found_witness is not None,
        "avoids_F": avoids_F,
        "capped": capped,
        "min_len": len(found_witness) if found_witness else None,
        "reachable_states": len(parent),
        "witness_rows": witness_rows,
    }


def main() -> None:
    print("=== 1. BASE 10 Cycling Bulk [6] <-> [12] (ALL even valid schedules L = 2, 4, 6, 8) ===", flush=True)
    res_6_12 = []
    for L in (2, 4, 6, 8):
        scheds = valid_cyclic_scheds(L)
        t0 = time.perf_counter()
        hits = []
        capped_n = 0
        max_st = 0
        for sc in scheds:
            for start_b in (6, 12):
                bseq = [start_b if i % 2 == 0 else (18 - start_b) for i in range(L)]
                r = solve_cycling_p1_bulk(sc, bseq, max_states=40000)
                res_6_12.append(r)
                if r["exists"]:
                    hits.append(r)
                if r["capped"]:
                    capped_n += 1
                max_st = max(max_st, r["reachable_states"])
        print(
            f"  [6<->12] L={L} ({len(scheds)*2:2d} cases): HITS={len(hits):2d} | capped={capped_n:2d} | "
            f"max_reach={max_st:6d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )
        for h in hits[:6]:
            print(f"    *** [6<->12] HIT *** sched={h['sched']} bulk={h['bulk_seq']} min_L={h['min_len']} avoids_F={h['avoids_F']} witness={h['witness_rows']}", flush=True)

    print("\n=== 2. BASE 10 Cycling Bulk [2,4,8,16,14,10] (ALL L = 6 valid schedules, all 6 phases) ===", flush=True)
    cyc6 = [2, 4, 8, 16, 14, 10]
    res_cyc6 = []
    scheds6 = valid_cyclic_scheds(6)
    hits6 = []
    for sc in scheds6:
        for ph in range(6):
            bseq = cyc6[ph:] + cyc6[:ph]
            r = solve_cycling_p1_bulk(sc, bseq, max_states=40000)
            res_cyc6.append(r)
            if r["exists"]:
                hits6.append(r)
    print(f"  [2,4,8,16,14,10] L=6 ({len(scheds6)*6} cases): HITS={len(hits6)} | max_reach={max(r['reachable_states'] for r in res_cyc6)}", flush=True)
    for h in hits6[:6]:
        print(f"    *** [2..10] HIT *** sched={h['sched']} bulk={h['bulk_seq']} min_L={h['min_len']} avoids_F={h['avoids_F']} witness={h['witness_rows']}", flush=True)

    print("\n=== 3. BASE 10 Alternating 9^k Bulk for L = 10 (ALL valid schedules, cap=15000) ===", flush=True)
    scheds10 = valid_cyclic_scheds(10)
    t0 = time.perf_counter()
    res_L10 = []
    hits10 = []
    capped10 = []
    for sc in scheds10:
        r = solve_transducer_fast(10, sc, max_states=15000)
        res_L10.append(r)
        if r["exists"]:
            hits10.append(r)
        if r["capped"]:
            capped10.append(sc)
    print(
        f"  9^k L=10 ({len(scheds10)} scheds): HITS={len(hits10)} | capped={len(capped10)} ({capped10}) | "
        f"max_uncapped={max((r['reachable_states'] for r in res_L10 if not r['capped']), default=0)} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    for h in hits10[:5]:
        print(f"    *** 9^k L=10 HIT *** sched={h['sched']} min_L={h['min_len']} witness={h['witness_rows']}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_cycling_bulk_and_L10.json").write_text(
        json.dumps({"bulk_6_12": res_6_12, "bulk_2_4_8_16_14_10": res_cyc6, "alt_9_L10": res_L10}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/base10_cycling_bulk_and_L10.json.", flush=True)


if __name__ == "__main__":
    main()
