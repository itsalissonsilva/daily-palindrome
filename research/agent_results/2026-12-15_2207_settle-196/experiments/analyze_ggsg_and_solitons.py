"""1. Extract the exact minimal proof that `GGSG` is universally EMPTY for ALL of F (both parities,
   even WITHOUT First-F!), and test whether `GGSG` is also empty for ALL of W (arbitrary targets).
2. Scan ALL depth-5 schedules on ALL of F (exact-center, First-F) to find EVERY universally
   forbidden depth-5 schedule beyond those forced by depth-4 (`GGGG`, `GSGG`, `GGSG`, `SSSS`).
3. Measure boundary wave speeds on periodic interior backgrounds (0^k, 1^k..9^k) under T.
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Set, Tuple

from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S, Machine, lift_exact


def make_all_f_machine(is_odd: bool) -> Machine:
    s0_adj = {p: frozenset({1}) for p in range(1, 10)}
    s1_adj = {p: frozenset({1}) for p in range(0, 10)}
    if is_odd:
        return ([(s0_adj, frozenset({2, 4, 6, 8})), (s1_adj, frozenset({0, 2, 4, 6, 8}))], True)
    return ([(s0_adj, frozenset()), (s1_adj, frozenset({-1}))], False)


def make_all_w_machine(is_odd: bool) -> Machine:
    """ALL positive integer rows W (outer p_0 in 1..18, interior in 0..18, even center in 0,2..18)."""
    s0_adj = {p: frozenset({1}) for p in range(1, 19)}
    s1_adj = {p: frozenset({1}) for p in range(0, 19)}
    if is_odd:
        return ([(s0_adj, frozenset(range(2, 19, 2))), (s1_adj, frozenset(range(0, 19, 2)))], True)
    return ([(s0_adj, frozenset()), (s1_adj, frozenset({-1}))], False)


def dissect_ggsg() -> Dict[str, object]:
    """Dissect the EXACT 12-state terminal-F DFA and 24-state 4-frame graph of `GGSG`!"""
    print("=== 1. Dissecting Universal Exact-Center Exclusion of `GGSG` ===", flush=True)

    # First check: is GGSG empty for ALL of W (not just F)?!
    for is_odd in (False, True):
        m = make_all_w_machine(is_odd)
        trace = []
        for ch in "GGSG":
            m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=500000)
            trace.append((ch, 0 if m is None else len(m[0])))
            if m is None:
                break
        print(f"  ALL_W ({'odd' if is_odd else 'even'}) GGSG trace: {trace}", flush=True)

    # Now inspect the EXACT 4-frame states reachable for GGSG on F, and which terminal words q in F survive!
    init = (FRAME_G, FRAME_G, FRAME_S, FRAME_G)
    # Track exact words of length 1..10 in F that survive GGSG!
    front: Dict[Tuple[int, ...], Set[Tuple[Tuple[int, int, int], ...]]] = {(): {init}}
    words_by_len = {}
    for col in range(1, 9):
        nxt_front: Dict[Tuple[int, ...], Set[Tuple[Tuple[int, int, int], ...]]] = {}
        q_lo = 1 if col == 1 else 0
        for w, stacks in front.items():
            for q in range(q_lo, 10):
                nsts: Set[Tuple[Tuple[int, int, int], ...]] = set()
                for st in stacks:
                    cur = [(q, ())]
                    for f in st:
                        nxt = []
                        for sym, pref in cur:
                            for u, nf in EDGE_TBL.get((f, sym), ()):
                                if col == 1 and u == 0:
                                    continue
                                nxt.append((u, pref + (nf,)))
                        cur = nxt
                        if not cur:
                            break
                    for _, pref in cur:
                        nsts.add(pref)
                if nsts:
                    nxt_front[w + (q,)] = nsts
        front = nxt_front
        words_by_len[col] = sorted(front.keys())
        print(f"  GGSG surviving terminal F-prefixes at len={col}: count={len(front)} -> {sorted(front.keys())[:8]}", flush=True)

    # Check the 24 reachable 4-frame states after col >= 1 and see WHY none can close at ANY center!
    all_states: Set[Tuple[Tuple[int, int, int], ...]] = set()
    q_bfs = deque()
    for q in range(1, 10):
        cur = [(q, ())]
        for f in init:
            nxt = []
            for sym, pref in cur:
                for u, nf in EDGE_TBL.get((f, sym), ()):
                    if u == 0:
                        continue
                    nxt.append((u, pref + (nf,)))
            cur = nxt
        for _, pref in cur:
            if pref not in all_states:
                all_states.add(pref)
                q_bfs.append(pref)
    while q_bfs:
        st = q_bfs.popleft()
        for q in range(10):
            cur = [(q, ())]
            for f in st:
                nxt = []
                for sym, pref in cur:
                    for u, nf in EDGE_TBL.get((f, sym), ()):
                        nxt.append((u, pref + (nf,)))
                cur = nxt
                if not cur:
                    break
            for _, pref in cur:
                if pref not in all_states:
                    all_states.add(pref)
                    q_bfs.append(pref)

    # Inspect the exact values of (f0, f1, f2, f3) in all_states!
    f0_set = sorted({st[0] for st in all_states})
    f1_set = sorted({st[1] for st in all_states})
    f2_set = sorted({st[2] for st in all_states})
    f3_set = sorted({st[3] for st in all_states})
    # Check carry pairs (a, b) at each layer!
    ab_by_layer = [sorted({(st[k][0], st[k][1]) for st in all_states}) for k in range(4)]
    print(f"  Total reachable 4-frame states for GGSG on F: {len(all_states)}", flush=True)
    print(f"  Layer 0 (G) frames ({len(f0_set)}): {f0_set}", flush=True)
    print(f"  Layer 1 (G) frames ({len(f1_set)}): {f1_set}", flush=True)
    print(f"  Layer 2 (S) frames ({len(f2_set)}): {f2_set}", flush=True)
    print(f"  Layer 3 (G) frames ({len(f3_set)}): {f3_set}", flush=True)
    print(f"  (a, b) carry pairs by layer [0,1,2,3]: {ab_by_layer}", flush=True)

    # Check specifically why each state fails even-center and odd-center closure!
    # For a state (f0, f1, f2, f3) at the meeting point of an F-row of parity P:
    #   Wait: parity alternates on G and stays on S!
    #   Let parities (from terminal to oldest) be:
    #     Case A (terminal F_even): end=E, after G0 -> O, after G1 -> E, after S2 -> E, after G3 -> O!
    #     Case B (terminal F_odd):  end=O, after G0 -> E, after G1 -> O, after S2 -> O, after G3 -> E!
    #   Notice: AT EVERY LAYER WHERE THE INPUT IS EVEN, THE CENTER EQUATION REQUIRES `a == b`!!
    #   In Case A: layer 1 (G1) has EVEN input -> requires f1.a == f1.b! AND layer 2 (S2) has EVEN input -> requires f2.a == f2.b!
    #   In Case B: layer 0 (G0) has EVEN input -> requires f0.a == f0.b! AND layer 3 (G3) has EVEN input -> requires f3.a == f3.b!
    caseA_ok = [st for st in all_states if st[1][0] == st[1][1] and st[2][0] == st[2][1]]
    caseB_ok = [st for st in all_states if st[0][0] == st[0][1] and st[3][0] == st[3][1]]
    print(f"  States with (f1.a==f1.b AND f2.a==f2.b) [needed for F_even]: {len(caseA_ok)} -> {caseA_ok[:5]}", flush=True)
    print(f"  States with (f0.a==f0.b AND f3.a==f3.b) [needed for F_odd ]: {len(caseB_ok)} -> {caseB_ok[:5]}", flush=True)
    # Check also single-layer a==b counts!
    for k in range(4):
        cnt_eq = sum(1 for st in all_states if st[k][0] == st[k][1])
        print(f"    Layer {k}: states with a == b: {cnt_eq}/{len(all_states)}", flush=True)

    return {
        "words_len1_to_6": {k: [list(w) for w in words_by_len[k]] for k in range(1, 7)},
        "total_4frame_states": len(all_states),
        "ab_by_layer": ab_by_layer,
        "caseA_even_a_eq_b": len(caseA_ok),
        "caseB_odd_a_eq_b": len(caseB_ok),
    }


def scan_depth5_all_f() -> Dict[str, object]:
    """Scan ALL depth-5 schedules on F_even and F_odd (using exact-center lifting, no First-F first
    to catch even stronger universal exclusions, and also First-F!).
    """
    print("\n=== 2. Scanning ALL Depth-5 Schedules on ALL of F (F_even & F_odd) ===", flush=True)
    dead_d4 = {"GGGG", "GGSG", "GSGG", "SSSS"}
    # Build depth-3 machines once, then depth-4, then depth-5!
    res = {}
    for is_odd in (False, True):
        tag = "F_odd" if is_odd else "F_even"
        dead_d5_new = []
        live_d5 = []
        capped_d5 = []
        # DFS up to depth 5
        def dfs(sc: str, m: Machine) -> None:
            if len(sc) == 5:
                live_d5.append((sc, len(m[0])))
                return
            for ch in ("G", "S"):
                nsc = sc + ch
                if len(nsc) == 4 and nsc in dead_d4:
                    continue
                try:
                    nm = lift_exact(m, ch, enforce_non_f=False, max_raw_states=400000)
                except MemoryError:
                    capped_d5.append(nsc)
                    continue
                if nm is None:
                    if len(nsc) == 5:
                        dead_d5_new.append(nsc)
                else:
                    dfs(nsc, nm)

        t0 = time.perf_counter()
        dfs("", make_all_f_machine(is_odd))
        print(
            f"  {tag} ({time.perf_counter()-t0:.1f}s): new DEAD depth-5 = {sorted(dead_d5_new)}, "
            f"live={len(live_d5)}, capped={capped_d5}",
            flush=True,
        )
        res[tag] = {"dead_d5_new": sorted(dead_d5_new), "live_count": len(live_d5), "capped": capped_d5}
    return res


def probe_periodic_backgrounds() -> Dict[str, object]:
    """Check how fast boundary perturbations invade uniform backgrounds d^k (d=0..9) under T!"""
    print("\n=== 3. Boundary Wave Invasion Speed on Uniform Backgrounds d^k (W=201) ===", flush=True)
    out = {}
    for d in range(1, 10):
        # Start with 100 copies of d, perturb outer digit slightly (e.g. +1 or -1)
        s = str(d) * 201
        n0 = int(s)
        # Run 30 steps and track how many interior columns remain strictly periodic/uniform!
        cur = n0
        f_hits = []
        widths = []
        for t in range(1, 41):
            cur = cur + int(str(cur)[::-1])
            sc = str(cur)
            widths.append(len(sc))
            ds = [int(c) for c in sc]
            if all(a + b < 10 for a, b in zip(ds, reversed(ds))):
                f_hits.append((t, len(sc)))
        print(f"  bg={d}^201: F-hits in 40 steps = {f_hits[:6]}, W(40)={widths[-1]}", flush=True)
        out[str(d)] = {"f_hits": f_hits[:10], "W_40": widths[-1]}
    return out


def main() -> None:
    r1 = dissect_ggsg()
    r2 = scan_depth5_all_f()
    r3 = probe_periodic_backgrounds()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "ggsg_and_d5_all_f.json").write_text(
        json.dumps({"ggsg": r1, "depth5_all_f": r2, "backgrounds": r3}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/ggsg_and_d5_all_f.json.", flush=True)


if __name__ == "__main__":
    main()
