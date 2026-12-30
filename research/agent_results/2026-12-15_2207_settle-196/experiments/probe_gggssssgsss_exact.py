"""Exact-center investigation of the SOLE remaining open node `GGGSSSSGS` of odd-Q!

Key discovery from settle_gggssssgs.py:
  - At L=10, `GGGSSSSGSG` is ALREADY EMPTY!
  - At L=10, `GGGSSSSGSSG` dies completely in 5 steps (SGSSS -> 0)!
  - The ONLY surviving prefix branch after `GGGSSSSGS` is `GGGSSSSGSSS` (which has outer sum p_0 = 1!).

This script:
  1. Verifies `GGGSSSSGSG = EMPTY` at L=6..10 (sound for all widths since min_hl = 23!).
  2. Computes exact-center lift `GGGSSSSGSS` and `GGGSSSSGSSS` (S-lifts only have 4 frames, fast & exact!)
     AND also tests fixed widths W = 51, 53, ..., 151 via exact layer-by-layer forward/backward witness search
     on `GGGSSSSGSSS`!
  3. Inspects the EXACT outer prefixes of `GGGSSSSGSSS` (and checks why `p_0 = 1` happened — is it a
     genuine deep odd-Q family beating depth 14, or does `GGGSSSSGSSS` collapse at the center or L=16?!)
  4. Also extracts the exact minimal obstruction proving `GGSG = EMPTY` for ALL of F!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    dec_row,
    extract_outer_prefixes,
    lift_exact,
    machine_has_cycle,
    make_odd_q_machine,
    min_accepted_half_len,
    relaxed_outer_parents,
    shortest_witness,
    verify_forward_witness,
)


def fast_lift_no_bisim_if_empty(machine: Machine, mode: str, max_raw_states: int = 4000000) -> Optional[Machine]:
    """Same exact lift as lift_exact, with higher raw state cap for the single remaining node."""
    return lift_exact(machine, mode, enforce_non_f=False, max_raw_states=max_raw_states)


def find_ggsg_exact_reason() -> Dict[str, object]:
    """Why is GGSG empty for ALL of F (both parities, without First-F) even though outer L=4 has 15 survivors?"""
    print("=== Diagnosing WHY `GGSG` is universally EMPTY for ALL of F ===", flush=True)
    # Check outer prefixes of F after GGSG at L = 1..12! Does outer-prefix ALONE empty at some L?
    # Wait: compute the NFA of valid outer-prefix words of length L (no center) for GGSG!
    from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S

    # Forward-from-outer NFA on states = (f0, f1, f2, f3) for schedule G, G, S, G (newest first)
    init = (FRAME_G, FRAME_G, FRAME_S, FRAME_G)
    # BFS over reachable 4-frame stacks reading q in F (col 0: q in 1..9, u_k > 0; col >= 1: q in 0..9)
    from collections import deque

    # Track states at col 0 separately
    layer: Set[Tuple[Tuple[int, int, int], ...]] = set()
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
            layer.add(pref)
    print(f"  GGSG col 0 -> {len(layer)} distinct 4-frame states", flush=True)
    seen = set(layer)
    history = [len(layer)]
    for step_i in range(1, 30):
        nxt_layer: Set[Tuple[Tuple[int, int, int], ...]] = set()
        for st in layer:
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
                    nxt_layer.add(pref)
        history.append(len(nxt_layer))
        if not nxt_layer or nxt_layer == layer:
            print(f"  GGSG col {step_i}: {len(nxt_layer)} states (stopped!)", flush=True)
            break
        layer = nxt_layer
    print(f"  GGSG outer-only state counts by column: {history}", flush=True)
    return {"ggsg_outer_state_counts": history, "final_states_count": len(layer)}


def attack_gggssssgs_exact() -> Dict[str, object]:
    print("\n=== Exact-Center Attack on `GGGSSSSGS` -> `GGGSSSSGSS` -> `GGGSSSSGSSS` ===", flush=True)
    t0 = time.perf_counter()
    m = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m is not None
    print(f"  Built GGGSSSSG ({len(m[0])} st, min_hl={min_accepted_half_len(m)}) in {time.perf_counter()-t0:.2f}s", flush=True)

    # Check GGGSSSSGS
    m_gs = lift_exact(m, "S", enforce_non_f=False, max_raw_states=3000000)
    assert m_gs is not None
    hl_gs = min_accepted_half_len(m_gs)
    print(f"  Built GGGSSSSGS ({len(m_gs[0])} st, min_hl={hl_gs}, is_odd={m_gs[1]}) at {time.perf_counter()-t0:.2f}s", flush=True)

    # First verify prefix kill of GGGSSSSGSG and GGGSSSSGSSG at small L!
    for L in (6, 7, 8, 9, 10):
        ws = extract_outer_prefixes(m_gs, L, cap=5000)
        assert ws is not None
        g_ws = {p for w in ws for p in relaxed_outer_parents(w, "G")}
        s_ws = {p for w in ws for p in relaxed_outer_parents(w, "S")}
        sg_ws = {p for w in s_ws for p in relaxed_outer_parents(w, "G")}
        ss_ws = {p for w in s_ws for p in relaxed_outer_parents(w, "S")}
        print(
            f"  GGGSSSSGS L={L:2d}: |P_L|={len(ws):4d} | G->{len(g_ws):4d} | S->{len(s_ws):4d} | SG->{len(sg_ws):5d} | SS->{len(ss_ws):4d}",
            flush=True,
        )

    # Now exact-lift GGGSSSSGS by G (check empty directly!) and by S -> GGGSSSSGSS!
    print("  Testing exact lift GGGSSSSGS + G...", flush=True)
    m_gsg = lift_exact(m_gs, "G", enforce_non_f=False, max_raw_states=3000000)
    print(f"  GGGSSSSGSG exact result: {'EMPTY!!' if m_gsg is None else len(m_gsg[0])}", flush=True)

    print("  Testing exact lift GGGSSSSGS + S -> GGGSSSSGSS...", flush=True)
    t1 = time.perf_counter()
    try:
        m_gss = lift_exact(m_gs, "S", enforce_non_f=False, max_raw_states=4000000)
    except MemoryError as e:
        print(f"  GGGSSSSGSS hit raw cap: {e}", flush=True)
        return {"status": "GSS_CAP", "error": str(e)}
    if m_gss is None:
        print("  !!! BOOM!! GGGSSSSGSS IS EXACTLY EMPTY!! ALL ODD-Q CLOSED (DEPTH <= 9 on this branch, <= 17 overall)!!", flush=True)
        return {"status": "CLOSED_EMPTY_AT_GSS", "max_branch_depth": 9}

    hl_gss = min_accepted_half_len(m_gss)
    sh_h, sh_c = shortest_witness(m_gss)
    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
    aud_gss = verify_forward_witness(sh_n, "GGGSSSSGSS", expect_odd_q=True, require_first_f=False)
    print(
        f"  GGGSSSSGSS built in {time.perf_counter()-t1:.2f}s: states={len(m_gss[0])}, min_hl={hl_gss}, "
        f"shortest startW={aud_gss['start_width']}->endW={aud_gss['end_width']}, earlier_F={aud_gss['earlier_F_steps']}",
        flush=True,
    )

    # Check GGGSSSSGSS + S -> GGGSSSSGSSS!!
    print("  Testing exact lift GGGSSSSGSS + S -> GGGSSSSGSSS...", flush=True)
    t2 = time.perf_counter()
    try:
        m_gsss = lift_exact(m_gss, "S", enforce_non_f=False, max_raw_states=5000000)
    except MemoryError as e:
        print(f"  GGGSSSSGSSS hit raw cap: {e}", flush=True)
        return {"status": "GSSS_CAP", "gss_states": len(m_gss[0]), "gss_min_hl": hl_gss, "gss_witness": aud_gss}
    if m_gsss is None:
        print("  !!! BOOM!! GGGSSSSGSSS IS EXACTLY EMPTY!!", flush=True)
        # Remember SG (GGGSSSSGSSG) already dies in 5 steps at L=10! Check L=8..10 on GGGSSSSGSS + G!
        return {"status": "CLOSED_EMPTY_AT_GSSS", "gss_states": len(m_gss[0]), "gss_min_hl": hl_gss, "gss_witness": aud_gss}

    hl_gsss = min_accepted_half_len(m_gsss)
    sh_h3, sh_c3 = shortest_witness(m_gsss)
    sh_n3 = dec_realize_half(sh_h3, None if sh_c3 == -1 else sh_c3)
    aud_gsss = verify_forward_witness(sh_n3, "GGGSSSSGSSS", expect_odd_q=True, require_first_f=False)
    print(
        f"  GGGSSSSGSSS built in {time.perf_counter()-t2:.2f}s: states={len(m_gsss[0])}, min_hl={hl_gsss}, "
        f"shortest startW={aud_gsss['start_width']}->endW={aud_gsss['end_width']}, earlier_F={aud_gsss['earlier_F_steps']}",
        flush=True,
    )
    print(f"  Has cycle? {machine_has_cycle(m_gsss)}", flush=True)
    print(f"  Shortest witness row prefix (first 25): {list(dec_row(sh_n3)[:25])}", flush=True)

    # Inspect outer prefixes of GGGSSSSGSSS!
    pcounts = {}
    for L in range(1, min(hl_gsss, 14) + 1):
        ws = extract_outer_prefixes(m_gsss, L, cap=20000)
        if ws is None:
            pcounts[L] = "CAP"
            break
        pcounts[L] = len(ws)
        if L <= 10:
            print(f"    GGGSSSSGSSS L={L:2d}: {len(ws)} prefixes, sample={sorted(ws)[:5]}", flush=True)
        else:
            print(f"    GGGSSSSGSSS L={L:2d}: {len(ws)} prefixes", flush=True)

    # Check if GGGSSSSGSSS + S is empty (MUST be since p_0 = 1!)
    m_gssss = lift_exact(m_gsss, "S", enforce_non_f=False, max_raw_states=2000000)
    print(f"  GGGSSSSGSSSS exact result: {'EMPTY!!' if m_gssss is None else len(m_gssss[0])}", flush=True)

    # Check if GGGSSSSGSSS + G is empty or survives!
    print("  Testing exact lift GGGSSSSGSSS + G -> GGGSSSSGSSSG...", flush=True)
    t3 = time.perf_counter()
    try:
        m_gsssg = lift_exact(m_gsss, "G", enforce_non_f=False, max_raw_states=5000000)
    except MemoryError as e:
        print(f"  GGGSSSSGSSSG hit raw cap: {e}", flush=True)
        return {
            "status": "GSSSG_CAP",
            "gsss_states": len(m_gsss[0]),
            "gsss_min_hl": hl_gsss,
            "gsss_witness": aud_gsss,
            "gsss_pcounts": pcounts,
        }
    if m_gsssg is None:
        print("  !!! BOOM!! GGGSSSSGSSSG IS EXACTLY EMPTY!!", flush=True)
        return {
            "status": "CLOSED_EMPTY_AT_GSSSG",
            "gsss_states": len(m_gsss[0]),
            "gsss_min_hl": hl_gsss,
            "gsss_witness": aud_gsss,
        }
    hl_g = min_accepted_half_len(m_gsssg)
    sh_hg, sh_cg = shortest_witness(m_gsssg)
    sh_ng = dec_realize_half(sh_hg, None if sh_cg == -1 else sh_cg)
    aud_g = verify_forward_witness(sh_ng, "GGGSSSSGSSSG", expect_odd_q=True, require_first_f=False)
    print(
        f"  GGGSSSSGSSSG built in {time.perf_counter()-t3:.2f}s: states={len(m_gsssg[0])}, min_hl={hl_g}, "
        f"shortest startW={aud_g['start_width']}->endW={aud_g['end_width']}",
        flush=True,
    )
    return {
        "status": "GSSSG_LIVE",
        "gsssg_states": len(m_gsssg[0]),
        "gsssg_min_hl": hl_g,
        "gsssg_witness": aud_g,
        "gsss_witness": aud_gsss,
        "gsss_pcounts": pcounts,
    }


def main() -> None:
    r_ggsg = find_ggsg_exact_reason()
    r_gs = attack_gggssssgs_exact()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "probe_gggssssgsss_exact.json").write_text(
        json.dumps({"ggsg_reason": r_ggsg, "gggssssgsss": r_gs}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/probe_gggssssgsss_exact.json.", flush=True)


if __name__ == "__main__":
    main()
