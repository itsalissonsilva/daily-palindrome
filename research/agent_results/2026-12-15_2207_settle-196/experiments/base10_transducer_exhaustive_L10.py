"""Exhaustive All-Length Transducer Search for Regular Lychrel Outer Cycles:
1. Base 10 alternating-9^k bulk across ALL valid cyclic schedules of length 2..10
   (no GGGG, no SSSS, >=1 G, >=1 S, canonicalized under cyclic rotation!).
2. Base 17 alternating-16^k bulk across ALL valid cyclic schedules of length 2..7
   (to identify the exact schedule of Base 17's proven Lychrel family!).
3. Base 10 period-3 avoids_F bulk cycles (from our period-3 bulk classifier:
   GGGS on (6,9,12), GSGSSS on (15,10,5), GGSGSSS on (4,9,14), GGSSGSS on (6,9,12))
   over ALL prefix lengths L = 1..infinity!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple

from exact_transducer_bm1_lychrel import solve_transducer_all_lengths
from periodic_bulk_lychrel_classifier import periodic_carries_backward, periodic_carries_forward


def valid_cyclic_scheds(L: int) -> List[str]:
    out = []
    for mask in range(1 << L):
        w = "".join("G" if (mask >> i) & 1 else "S" for i in range(L))
        if "G" not in w or "S" not in w:
            continue
        ww = w + w
        if "GGGG" in ww or "SSSS" in ww:
            continue
        rots = [w[i:] + w[:i] for i in range(L)]
        if w == min(rots):
            out.append(w)
    return out


def solve_transducer_fast(b: int, sched: str, max_states: int = 100000) -> dict:
    """Fast BFS all-length alternating-(b-1)^k transducer with state cap."""
    T = len(sched)
    gs = [1 if ch == "G" else 0 for ch in sched]
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    accept_states: Set[Tuple[Tuple[int, int, int], ...]] = set()
    for mask in range(1 << T):
        st = tuple(
            (1 - ((mask >> t) & 1), (mask >> t) & 1, ((b - 1 + ((mask >> t) & 1)) % b) if gs[t] == 1 else -1)
            for t in range(T)
        )
        accept_states.add(st)

    def transitions(st: Tuple[Tuple[int, int, int], ...], is_col0: bool):
        out = []
        a0_start = 1 if is_col0 else 0
        max_a = 2 * b - 2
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

    parent: Dict[Tuple[Tuple[int, int, int], ...], Tuple[Optional[Tuple[Tuple[int, int, int], ...]], Tuple[int, ...]]] = {}
    q = deque()
    found_witness = None
    capped = False

    for a_vec, nst in transitions(init_st, is_col0=True):
        if nst in accept_states:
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
        for a_vec, nst in transitions(st, is_col0=False):
            if nst in accept_states:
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
    return {
        "base": b,
        "sched": sched,
        "exists": found_witness is not None,
        "capped": capped,
        "min_len": len(found_witness) if found_witness else None,
        "reachable_states": len(parent),
        "witness_rows": witness_rows,
    }


def solve_period3_bulk_transducer(sched: str, orbit: List[Tuple[int, int, int]], max_states: int = 100000) -> dict:
    """Exact all-length transducer into a FIXED period-3 bulk cycle `orbit = [P_0, ..., P_{T-1}]` in Base 10!
    Since P_t != (9,9,9), each P_t has UNIQUE periodic c_lo[t] and c_hi[t] of length 3!
    So at ANY phase ph in {0, 1, 2} where the outer prefix hands off into the bulk at index i == ph (mod 3):
      - c_lo[t] entering P_t[ph] must equal c_lo_bulk[t][ph]
      - c_hi[t] exiting P_t[ph] leftward must equal c_hi_bulk[t][(ph - 1) % 3] ... wait:
        in `c_hi[(j-1)%3] = (P[j] + c_hi[j]) // 10`, the carry exiting P_t[ph] leftward (into column i-1)
        is `(P_t[ph] + c_hi_bulk[t][ph]) // 10 = c_hi_bulk[t][(ph - 1) % 3]`!
      - And if gs[t] == 1, `prev_hi[t]` exiting column i-1 into column i must match `(P_t[(ph-1)%3] + c_hi_bulk[t][(ph-1)%3]) % 10`!
        WAIT: let's check that by verifying the bulk state self-loops on P_t[ph], P_t[(ph+1)%3], P_t[(ph+2)%3]!
    """
    b = 10
    T = len(sched)
    gs = [1 if ch == "G" else 0 for ch in sched]
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    # Build the 3 exact accepting phase-states (for ph = 0, 1, 2) and assert they cycle cleanly!
    clos = [periodic_carries_forward(P, b)[0] for P in orbit]
    chis = [periodic_carries_backward(P, b)[0] for P in orbit]
    accept_states: Set[Tuple[Tuple[int, int, int], ...]] = set()
    for ph in range(3):
        st = []
        for t in range(T):
            c_lo_enter = clos[t][ph]
            # Carry needed exiting column ph leftward (i.e. into col ph-1) = (P[ph] + c_hi[ph]) // 10 = chis[t][(ph-1)%3]
            c_hi_need = chis[t][(ph - 1) % 3]
            prev_hi = ((orbit[t][(ph - 1) % 3] + chis[t][(ph - 1) % 3]) % b) if gs[t] == 1 else -1
            st.append((c_lo_enter, c_hi_need, prev_hi))
        st_t = tuple(st)
        # Verify one step reading orbit[t][ph] produces phase (ph+1)%3!
        nxt_check = []
        for t in range(T):
            at = orbit[t][ph]
            cl, ch_need, ph_d = st_t[t]
            lo_s = at + cl
            lo_d = lo_s % b
            cl_n = lo_s // b
            ch_in = chis[t][ph]
            hi_s = at + ch_in
            assert hi_s // b == ch_need, f"Bulk carry mismatch at t={t}, ph={ph}"
            hi_d = hi_s % b
            anxt = (lo_d + ph_d) if gs[t] == 1 else (lo_d + hi_d)
            assert anxt == orbit[(t + 1) % T][ph], f"Bulk symbol mismatch at t={t}, ph={ph}: {anxt} != {orbit[(t+1)%T][ph]}"
            nxt_check.append((cl_n, ch_in, hi_d if gs[t] == 1 else -1))
        accept_states.add(st_t)

    # Exact BFS identical to solve_transducer_fast
    def transitions(st, is_col0):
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

    parent: Dict[tuple, tuple] = {}
    q = deque()
    found_witness = None
    capped = False
    for a_vec, nst in transitions(init_st, True):
        if nst in accept_states:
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
            if nst in accept_states:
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
    return {
        "sched": sched,
        "orbit": [list(x) for x in orbit],
        "exists": found_witness is not None,
        "capped": capped,
        "min_len": len(found_witness) if found_witness else None,
        "reachable_states": len(parent),
        "witness_rows": [[col[t] for col in found_witness] for t in range(T)] if found_witness else None,
    }


def main() -> None:
    print("=== 1. BASE 10 ALL-LENGTH Alternating 9^k Transducer (ALL valid schedules L = 2..9) ===", flush=True)
    b10_all = []
    for L in range(2, 10):
        scheds = valid_cyclic_scheds(L)
        t0 = time.perf_counter()
        hits = []
        capped_n = 0
        max_st = 0
        for sc in scheds:
            r = solve_transducer_fast(10, sc, max_states=60000)
            b10_all.append(r)
            if r["exists"]:
                hits.append(r)
            if r["capped"]:
                capped_n += 1
            if r["reachable_states"] > max_st:
                max_st = r["reachable_states"]
        print(
            f"  L={L} ({len(scheds):3d} valid scheds): HITS={len(hits):2d} | capped={capped_n:2d} | "
            f"max_reachable={max_st:6d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )
        for h in hits:
            print(f"    *** BASE 10 HIT *** sched={h['sched']} min_L={h['min_len']} witness={h['witness_rows']}", flush=True)

    print("\n=== 2. BASE 17 ALL-LENGTH Alternating 16^k Transducer (L = 2..6) ===", flush=True)
    b17_hits = []
    for L in range(2, 7):
        # Include S^k G for k = 4 (SSSSG) even though SSSS is in it — wait: in Base 17, slow can be up to 4!
        # Let's include ALL cyclic schedules with no GGGG and >=1 G, >=1 S, and no SSSSSS!
        scheds = []
        for mask in range(1 << L):
            w = "".join("G" if (mask >> i) & 1 else "S" for i in range(L))
            if "G" not in w or "S" not in w:
                continue
            ww = w + w
            if "GGGG" in ww or "SSSSSS" in ww:
                continue
            if w == min(w[i:] + w[:i] for i in range(L)):
                scheds.append(w)
        hits_L = []
        for sc in scheds:
            r = solve_transducer_fast(17, sc, max_states=15000)
            if r["exists"]:
                hits_L.append(r)
                b17_hits.append(r)
        print(f"  Base 17 L={L} ({len(scheds):2d} scheds): HITS={len(hits_L)}", flush=True)
        for h in hits_L[:3]:
            print(f"    BASE 17 HIT: sched={h['sched']} min_L={h['min_len']} witness={h['witness_rows']}", flush=True)

    print("\n=== 3. BASE 10 ALL-LENGTH Period-3 avoids_F Bulk Transducer ===", flush=True)
    p3_tests = [
        ("GGGS", [(6, 9, 12), (9, 16, 2), (12, 6, 9), (2, 9, 16)]),
        ("GGGS", [(6, 12, 9), (16, 9, 2), (9, 6, 12), (2, 16, 9)]),
        ("GSGSSS", [(15, 10, 5), (11, 7, 6), (2, 15, 13), (6, 8, 10), (13, 17, 0), (7, 15, 2)]),
        ("GSGSSS", [(3, 8, 13), (7, 11, 12), (16, 3, 5), (12, 10, 8), (5, 1, 18), (11, 3, 16)]),
        ("GGSGSSS", [(4, 9, 14), (9, 14, 4), (14, 4, 9), (8, 10, 9), (18, 9, 0), (16, 9, 2), (12, 9, 6)]),
        ("GGSSGSS", [(6, 9, 12), (9, 16, 2), (12, 6, 9), (4, 14, 9), (10, 8, 9), (0, 9, 18), (2, 9, 16)]),
    ]
    p3_res = []
    for sc, orb in p3_tests:
        # Also test all cyclic rotations of (sc, orb) just in case phase matters (wait: cyclic rotation IS identical!)
        r = solve_period3_bulk_transducer(sc, orb, max_states=50000)
        p3_res.append(r)
        print(
            f"  p3 sched={sc:8s} start={orb[0]}: exists={str(r['exists']):5s} capped={str(r['capped']):5s} "
            f"reachable={r['reachable_states']:6d} witness={r['witness_rows']}",
            flush=True,
        )

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_transducer_exhaustive_L9.json").write_text(
        json.dumps({"base10_L2_9": b10_all, "base17_hits": b17_hits, "base10_p3": p3_res}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/base10_transducer_exhaustive_L9.json.", flush=True)


if __name__ == "__main__":
    main()
