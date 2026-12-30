"""Fast Bidirectional BFS for Base-10 `GSGSGSGS` (and Base-10 L=10 schedules!) on alternating 9^k bulk.
Also sanity-checked against Base 17 `GGSSSS` (known min_L = 29)!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple


def bidir_transducer(b: int, sched: str, max_fwd: int = 250000, max_bwd: int = 250000) -> dict:
    t0 = time.perf_counter()
    T = len(sched)
    gs = [1 if ch == "G" else 0 for ch in sched]
    max_a = 2 * b - 2
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    accept_states: Set[tuple] = set()
    for mask in range(1 << T):
        st = tuple(
            (1 - ((mask >> t) & 1), (mask >> t) & 1, ((b - 1 + ((mask >> t) & 1)) % b) if gs[t] == 1 else -1)
            for t in range(T)
        )
        accept_states.add(st)

    def fwd_trans(st, is_col0: bool):
        out = []
        a0_start = 1 if is_col0 else 0
        for a0 in range(a0_start, max_a + 1):
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, nst_acc = stack.pop()
                if is_col0 and at == 0:
                    continue
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d = lo_s % b
                c_lo_nxt = lo_s // b
                g = gs[t]
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // b != c_hi_need:
                        continue
                    hi_d = hi_s % b
                    anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                    if anxt > max_a:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.append((a_hist, nst_acc + (nt,)))
                    else:
                        stack.append((t + 1, anxt, a_hist + (anxt,), nst_acc + (nt,)))
        return out

    def bwd_trans(nst):
        """Given nst[t] = (c_lo_nxt, c_hi_in, hi_d_if_g), find all (a_vec, prev_st) with prev_st --a_vec--> nst!
        NOTE: When gs[t] == 1, hi_d = (a_t + c_hi_in) % b MUST equal hi_d_if_g!
        So a_t mod b is COMPLETELY FIXED at every G step!
        Even faster: pick a_0 from ONLY values compatible with step 0!
        """
        out = []
        # Step 0 compatible a_0 values
        c_lo0_nxt, c_hi0_in, hd0 = nst[0]
        if gs[0] == 1:
            cand_a0 = [a for a in (hd0 - c_hi0_in, hd0 - c_hi0_in + b, hd0 - c_hi0_in + 2 * b) if 0 <= a <= max_a]
        else:
            cand_a0 = range(max_a + 1)

        for a0 in cand_a0:
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, pst_acc = stack.pop()
                c_lo_nxt, c_hi_in, hd_req = nst[t]
                g = gs[t]
                hi_s = at + c_hi_in
                hi_d = hi_s % b
                if g == 1 and hi_d != hd_req:
                    continue
                c_hi_need = hi_s // b
                # Valid c_lo in {0, 1} giving (at + c_lo) // b == c_lo_nxt
                for c_lo in (0, 1):
                    lo_s = at + c_lo
                    if lo_s // b != c_lo_nxt:
                        continue
                    lo_d = lo_s % b
                    if g == 0:
                        anxt = lo_d + hi_d
                        if anxt > max_a:
                            continue
                        pt = (c_lo, c_hi_need, -1)
                        if t + 1 == T:
                            if anxt == a0:
                                out.append((a_hist, pst_acc + (pt,)))
                        else:
                            # Quick lookahead filter if next step is G!
                            if gs[t + 1] == 1 and (anxt + nst[t + 1][1]) % b != nst[t + 1][2]:
                                continue
                            stack.append((t + 1, anxt, a_hist + (anxt,), pst_acc + (pt,)))
                    else:
                        if t + 1 == T:
                            prev_hi = a0 - lo_d
                            if 0 <= prev_hi < b:
                                pt = (c_lo, c_hi_need, prev_hi)
                                out.append((a_hist, pst_acc + (pt,)))
                        else:
                            # If next step is G, anxt is restricted to <= 2 values!
                            if gs[t + 1] == 1:
                                c_hi_n = nst[t + 1][1]
                                hd_n = nst[t + 1][2]
                                for anxt in (hd_n - c_hi_n, hd_n - c_hi_n + b, hd_n - c_hi_n + 2 * b):
                                    if 0 <= anxt <= max_a:
                                        prev_hi = anxt - lo_d
                                        if 0 <= prev_hi < b:
                                            pt = (c_lo, c_hi_need, prev_hi)
                                            stack.append((t + 1, anxt, a_hist + (anxt,), pst_acc + (pt,)))
                            else:
                                for prev_hi in range(b):
                                    anxt = lo_d + prev_hi
                                    if anxt <= max_a:
                                        pt = (c_lo, c_hi_need, prev_hi)
                                        stack.append((t + 1, anxt, a_hist + (anxt,), pst_acc + (pt,)))
        return out

    # Step 0 forward from init_st (col 0 requires a_t >= 1!)
    fwd_parent: Dict[tuple, Tuple[Optional[tuple], tuple, int]] = {}  # st -> (prev, a_vec, depth)
    fwd_q = deque()
    for a_vec, nst in fwd_trans(init_st, True):
        if nst in accept_states:
            return {
                "base": b, "sched": sched, "exists": True, "min_len": 1,
                "fwd_states": 1, "bwd_states": len(accept_states),
                "witness_rows": [[a_vec[t]] for t in range(T)],
                "time_s": round(time.perf_counter() - t0, 3),
            }
        if nst not in fwd_parent:
            fwd_parent[nst] = (None, a_vec, 1)
            fwd_q.append(nst)

    bwd_parent: Dict[tuple, Tuple[Optional[tuple], Optional[tuple], int]] = {}  # st -> (nxt, a_vec, dist_to_acc)
    bwd_q = deque()
    for acc in accept_states:
        bwd_parent[acc] = (None, None, 0)
        bwd_q.append(acc)

    meet_st = None
    fwd_exhausted = False
    bwd_exhausted = False

    # Expand the smaller frontier layer by layer!
    while fwd_q and bwd_q and meet_st is None:
        if len(fwd_parent) >= max_fwd and len(bwd_parent) >= max_bwd:
            break
        # Pick smaller queue (respecting caps)
        do_fwd = (len(fwd_q) <= len(bwd_q) and len(fwd_parent) < max_fwd) or (len(bwd_parent) >= max_bwd)
        if do_fwd:
            cur_d = fwd_parent[fwd_q[0]][2]
            while fwd_q and fwd_parent[fwd_q[0]][2] == cur_d and len(fwd_parent) < max_fwd:
                st = fwd_q.popleft()
                for a_vec, nst in fwd_trans(st, False):
                    if nst not in fwd_parent:
                        fwd_parent[nst] = (st, a_vec, cur_d + 1)
                        if nst in bwd_parent:
                            meet_st = nst
                            break
                        fwd_q.append(nst)
                if meet_st is not None:
                    break
            print(f"    [fwd d={cur_d+1:2d}] fwd={len(fwd_parent):6d} (q={len(fwd_q):5d}) | bwd={len(bwd_parent):6d} (q={len(bwd_q):5d}) ({time.perf_counter()-t0:.2f}s)", flush=True)
        else:
            cur_d = bwd_parent[bwd_q[0]][2]
            while bwd_q and bwd_parent[bwd_q[0]][2] == cur_d and len(bwd_parent) < max_bwd:
                nst = bwd_q.popleft()
                for a_vec, pst in bwd_trans(nst):
                    if pst not in bwd_parent:
                        bwd_parent[pst] = (nst, a_vec, cur_d + 1)
                        if pst in fwd_parent:
                            meet_st = pst
                            break
                        bwd_q.append(pst)
                if meet_st is not None:
                    break
            print(f"    [bwd d={cur_d+1:2d}] fwd={len(fwd_parent):6d} (q={len(fwd_q):5d}) | bwd={len(bwd_parent):6d} (q={len(bwd_q):5d}) ({time.perf_counter()-t0:.2f}s)", flush=True)

    if not fwd_q:
        fwd_exhausted = True
    if not bwd_q:
        bwd_exhausted = True

    witness_rows = None
    min_len = None
    if meet_st is not None:
        # Reconstruct path init_st -> meet_st -> accept
        left_path = []
        cur = meet_st
        while cur is not None:
            prev, av, _ = fwd_parent[cur]
            left_path.append(av)
            cur = prev
        left_path.reverse()
        right_path = []
        cur = meet_st
        while True:
            nxt, av, _ = bwd_parent[cur]
            if nxt is None:
                break
            right_path.append(av)
            cur = nxt
        full = left_path + right_path
        min_len = len(full)
        witness_rows = [[col[t] for col in full] for t in range(T)]

    return {
        "base": b,
        "sched": sched,
        "exists": meet_st is not None,
        "proven_empty": (meet_st is None) and (fwd_exhausted or bwd_exhausted),
        "fwd_exhausted": fwd_exhausted,
        "bwd_exhausted": bwd_exhausted,
        "min_len": min_len,
        "fwd_states": len(fwd_parent),
        "bwd_states": len(bwd_parent),
        "witness_rows": witness_rows,
        "time_s": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    print("=== 1. Sanity Check on Base 17 GGSSSS (min_L=29) ===", flush=True)
    r17 = bidir_transducer(17, "GGSSSS", max_fwd=50000, max_bwd=50000)
    print(f"  Base 17 GGSSSS: exists={r17['exists']} min_L={r17['min_len']} fwd={r17['fwd_states']} bwd={r17['bwd_states']} ({r17['time_s']}s)", flush=True)

    print("\n=== 2. BASE 10 `GSGSGSGS` (The Unique Exploding L=8 Schedule!) ===", flush=True)
    r8 = bidir_transducer(10, "GSGSGSGS", max_fwd=300000, max_bwd=300000)
    print(f"  BASE 10 GSGSGSGS: exists={r8['exists']} proven_empty={r8['proven_empty']} min_L={r8['min_len']} fwd={r8['fwd_states']} bwd={r8['bwd_states']} ({r8['time_s']}s)", flush=True)
    if r8["exists"]:
        print(f"  *** JACKPOT WITNESS *** {r8['witness_rows']}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "bidir_gsgsgsgs_result.json").write_text(json.dumps({"base17_sanity": r17, "base10_GSGSGSGS": r8}, indent=2), encoding="utf-8")
    print("\nSaved evidence/bidir_gsgsgsgs_result.json.", flush=True)


if __name__ == "__main__":
    main()
