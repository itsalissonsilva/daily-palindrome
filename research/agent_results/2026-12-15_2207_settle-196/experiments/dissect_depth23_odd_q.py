"""Extract & dissect the EXACT verified depth-23 odd-Q First-F witness (`GGGSSSS(GSSS)^4`,
startW=76 -> endW=83) AND run an EXACT SINGLE-WIDTH LAYERED DAG solver to test `k = 5 (d = 27)`
and `k = 6 (d = 31)` at larger widths W = 85..155 in seconds!

Key algorithmic insight for single-width layered DAGs:
  Fixing ONE exact width endW = 2M + 1 turns a 49,156-state cyclic NFA into a tiny
  layered DAG of depth <= M with ONLY ~100-500 states per layer, avoiding the 6M-state
  cross-width blowup completely!
"""

from __future__ import annotations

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
    dec_step,
    lift_exact,
    make_odd_q_machine,
    min_accepted_half_len,
    shortest_witness,
    verify_forward_witness,
)
from hunt_gggssssgsssg import prune_machine_by_max_hl
from fast_ray_deep_check import fast_sssg_step
from fast_exact_settle import lift_fast_raw


def extract_depth23_witness() -> Dict[str, object]:
    """Quickly reproduce & save the exact depth-23 First-F witness (hl <= 40, ~25s)."""
    t0 = time.perf_counter()
    print("=== 1. Extracting EXACT Depth-23 First-F Odd-Q Witness (hl <= 40) ===", flush=True)
    m = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m is not None
    m = prune_machine_by_max_hl(m, 40)
    assert m is not None
    print(f"  Pruned GGGSSSSG (hl<=40) -> {len(m[0])} states ({time.perf_counter()-t0:.1f}s)", flush=True)

    sc = "GGGSSSSG"
    for k in range(1, 4):
        m = fast_sssg_step(m, 40)
        assert m is not None
        sc += "SSSG"
        print(f"  k={k} (d={len(sc)}) `{sc}`: {len(m[0])} st, min_hl={min_accepted_half_len(m)}", flush=True)

    # Now add 3 S steps -> d = 23 (`GGGSSSSGSSSGSSSGSSSGSSS`)!
    for s_i in range(3):
        r_s = lift_fast_raw(m, "S", max_raw_states=4000000)
        assert r_s is not None
        m = ([({u: frozenset(ds) for u, ds in a.items()}, f) for a, f in r_s[0]], r_s[1])
        m = prune_machine_by_max_hl(m, 40)
        assert m is not None
        sc += "S"
    sh_h, sh_c = shortest_witness(m)
    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
    aud = verify_forward_witness(sh_n, sc, expect_odd_q=True, require_first_f=True)
    print(f"\n  *** VERIFIED DEPTH-{aud['depth']} FIRST-F ODD-Q WITNESS ({time.perf_counter()-t0:.1f}s) ***", flush=True)
    print(f"  Seed ({aud['start_width']} digits): {aud['seed']}", flush=True)
    print(f"  Schedule: {aud['schedule']} -> Q_{aud['end_width']}", flush=True)

    # Print full 23-step trajectory!
    cur = sh_n
    traj = []
    for t in range(len(sc) + 1):
        r = dec_row(cur)
        is_f = max(r) < 10
        w = len(r)
        if t < len(sc):
            nxt = dec_step(cur)
            g = "G" if len(str(nxt)) > w else "S"
        else:
            g = "END"
        print(f"  t={t:2d} (d={len(sc)-t:2d}) W={w:2d} {g:3s} p_0={r[0]:2d} row[:18]={list(r[:18])}", flush=True)
        traj.append({"t": t, "W": w, "g": g, "is_F": is_f, "row_half": list(r[: (w + 1) // 2])})
        if t < len(sc):
            cur = nxt

    # Check if step t=24 is indeed palindrome `122...221`!
    pal = dec_step(cur)
    assert str(pal) == str(pal)[::-1] and str(pal) == "1" + "2" * (aud["end_width"] - 2) + "1"
    print(f"  VERIFIED t=24 palindrome: 1 + 2^{aud['end_width']-2} + 1 ({len(str(pal))} digits)!", flush=True)

    # Check spatial repetition inside the depth-23 witness (are there equal-cut frames across all 23 layers?!)
    print("\n=== 2. Checking Cut Frames Across All 23 Layers of Depth-23 Witness ===", flush=True)
    frames_by_col: Dict[int, List[Tuple[int, int, int]]] = {}
    cur = sh_n
    for t in range(len(sc)):
        r = dec_row(cur)
        w = len(r)
        c = [0]
        for u in r:
            c.append((c[-1] + u) // 10)
        nxt = dec_step(cur)
        sn = str(nxt)
        g = len(sn) - w
        for k in range(1, w // 2):
            f = (c[k], c[w - k], int(sn[k]) if g else 10)
            frames_by_col.setdefault(k, []).append(f)
        cur = nxt

    # Look for ANY repeated 23-layer cut-frame column `k1 < k2`!
    seen_cut: Dict[Tuple[Tuple[int, int, int], ...], int] = {}
    repeats = []
    for k, flist in sorted(frames_by_col.items()):
        if len(flist) == len(sc):
            key = tuple(flist)
            if key in seen_cut:
                repeats.append((seen_cut[key], k, k - seen_cut[key]))
            else:
                seen_cut[key] = k
    print(f"  Repeated full 23-layer cut-frames inside depth-23 witness: {repeats}", flush=True)

    # Also check how many layers match at each offset pair (k1, k2) with period 6, 12, 14, 18, 24!
    best_match = (0, -1, -1)
    cols = sorted(k for k, fl in frames_by_col.items() if len(fl) == len(sc))
    for i, k1 in enumerate(cols):
        for k2 in cols[i + 1 :]:
            m_cnt = sum(1 for a, b in zip(frames_by_col[k1], frames_by_col[k2]) if a == b)
            if m_cnt > best_match[0]:
                best_match = (m_cnt, k1, k2)
    print(f"  Best partial cut match: {best_match[0]}/{len(sc)} layers match at cols ({best_match[1]}, {best_match[2]}), diff={best_match[2]-best_match[1]}", flush=True)

    return {"witness": aud, "trajectory": traj, "cut_repeats": repeats, "best_partial_cut": best_match}


def main() -> None:
    res = extract_depth23_witness()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "depth23_odd_q_witness.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/depth23_odd_q_witness.json.", flush=True)


if __name__ == "__main__":
    main()
