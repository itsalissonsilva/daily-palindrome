"""Route C + Route A/B probe:
1. Analyze 196's actual orbit x_0..x_3000: carry count C(x_t), defect density, S(x_t)/W_t,
   schedule forbidden substrings, growth-rate fluctuations, and modular/algebraic checks.
2. Push constant-quotient flat targets Q^(3) and Q^(4) past depth 8 to see if they close
   at finite depth or harbor an exact temporal cycle / arbitrarily deep branch!
"""

from __future__ import annotations

from collections import Counter, deque
import json
from pathlib import Path
import time
from typing import Dict, List, Tuple

from odd_q_explorer import (
    Machine,
    canonical_dfa_hash,
    dec_realize_half,
    lift_exact,
    machine_has_cycle,
    min_accepted_half_len,
    shortest_witness,
    try_prefix_obstruction,
)
from settle_gggssssgs import make_const_q_machine


def analyze_196_orbit(max_t: int = 3000) -> Dict[str, object]:
    print(f"=== 1. Analyzing 196 orbit t = 0..{max_t} ===", flush=True)
    t0 = time.perf_counter()
    n = 196
    gs = []
    min_defect = (10**9, -1, -1)
    min_defect_ratio = (1.0, -1, -1)
    s_over_w_vals = []
    mod_seen = {m: set() for m in (9, 11, 27, 37, 99, 101, 121, 999, 1001)}
    carry_ratios = []
    width_by_t = []

    for t in range(max_t + 1):
        s = str(n)
        w = len(s)
        width_by_t.append(w)
        ds = [int(c) for c in s]
        # Pair sums (half + center if odd)
        half = w // 2
        defects = sum(1 for i in range(half) if ds[i] + ds[w - 1 - i] >= 10)
        if w % 2 == 1 and 2 * ds[half] >= 10:
            defects += 1
        cols = half + (w % 2)
        if t >= 10:
            if defects < min_defect[0]:
                min_defect = (defects, t, w)
            r = defects / cols
            if r < min_defect_ratio[0]:
                min_defect_ratio = (round(r, 5), t, w)
        if t >= 200:
            s_over_w_vals.append(sum(ds) / w)
            for m in mod_seen:
                mod_seen[m].add(n % m)

        if t < max_t:
            nxt = n + int(s[::-1])
            s_nxt = str(nxt)
            g = "G" if len(s_nxt) > w else "S"
            gs.append(g)
            # Exact carry count C(n) = (2*S(n) - S(T(n))) // 9
            if t >= 200:
                sn = sum(ds)
                snxt = sum(int(c) for c in s_nxt)
                c_cnt = (2 * sn - snxt) // 9
                carry_ratios.append(c_cnt / w)
            n = nxt

    gs_str = "".join(gs)  # oldest first!
    # Reverse to newest-first for comparing with our schedule notation!
    gs_rev = gs_str[::-1]
    sub4 = Counter(gs_rev[i : i + 4] for i in range(len(gs_rev) - 3))
    missing4 = [
        "".join("G" if (b >> (3 - i)) & 1 else "S" for i in range(4))
        for b in range(16)
        if "".join("G" if (b >> (3 - i)) & 1 else "S" for i in range(4)) not in sub4
    ]
    sub5 = Counter(gs_rev[i : i + 5] for i in range(len(gs_rev) - 4))
    missing5 = [
        "".join("G" if (b >> (4 - i)) & 1 else "S" for i in range(5))
        for b in range(32)
        if "".join("G" if (b >> (4 - i)) & 1 else "S" for i in range(5)) not in sub5
    ]

    # Check sliding window min/max growth rate over window L = 200
    win = 200
    rates = [gs_str[i : i + win].count("G") / win for i in range(0, len(gs_str) - win + 1, 10)]
    res = {
        "max_t": max_t,
        "W_at_max_t": width_by_t[-1],
        "overall_alpha": round((width_by_t[-1] - 3) / max_t, 6),
        "min_defect_t_ge_10": {"defects": min_defect[0], "t": min_defect[1], "W": min_defect[2]},
        "min_defect_ratio_t_ge_10": {"ratio": min_defect_ratio[0], "t": min_defect_ratio[1], "W": min_defect_ratio[2]},
        "mean_S_over_W_t_ge_200": round(sum(s_over_w_vals) / len(s_over_w_vals), 5),
        "min_S_over_W_t_ge_200": round(min(s_over_w_vals), 5),
        "max_S_over_W_t_ge_200": round(max(s_over_w_vals), 5),
        "mean_carry_ratio_t_ge_200": round(sum(carry_ratios) / len(carry_ratios), 5),
        "min_carry_ratio_t_ge_200": round(min(carry_ratios), 5),
        "missing_4_schedules_newest_first": missing4,
        "missing_5_schedules_newest_first": missing5,
        "win200_alpha_min_max": [round(min(rates), 4), round(max(rates), 4)],
        "mod_coverage_t_ge_200": {str(m): f"{len(vs)}/{m}" for m, vs in mod_seen.items()},
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    print(f"  W({max_t}) = {width_by_t[-1]}, alpha = {res['overall_alpha']} ({res['elapsed_s']}s)", flush=True)
    print(f"  Min defects (t>=10): {res['min_defect_t_ge_10']}, min ratio: {res['min_defect_ratio_t_ge_10']}", flush=True)
    print(f"  S(x_t)/W_t (t>=200): mean={res['mean_S_over_W_t_ge_200']}, range=[{res['min_S_over_W_t_ge_200']}, {res['max_S_over_W_t_ge_200']}]", flush=True)
    print(f"  C(x_t)/W_t (t>=200): mean={res['mean_carry_ratio_t_ge_200']}, min={res['min_carry_ratio_t_ge_200']}", flush=True)
    print(f"  Missing 4-schedules in 196 orbit (newest first): {missing4}", flush=True)
    print(f"  Missing 5-schedules in 196 orbit (newest first): {missing5}", flush=True)
    print(f"  Sliding-200 growth rate range: {res['win200_alpha_min_max']}", flush=True)
    print(f"  Mod coverage (t>=200): {res['mod_coverage_t_ge_200']}", flush=True)
    return res


def push_q3_q4() -> Dict[str, object]:
    """Push Q^(3) (even & odd) and Q^(4) (even) deeper to see if they close or cycle!"""
    print("\n=== 2. Pushing Constant-Quotient Targets Q^(3) & Q^(4) Deeper ===", flush=True)
    out = {}
    for c, is_odd in [(3, False), (3, True), (4, False)]:
        tag = f"Q_c{c}_{'odd' if is_odd else 'even'}"
        t0 = time.perf_counter()
        root = make_const_q_machine(c, is_odd)
        q: deque[Tuple[str, Machine, Dict[Tuple[int, int], str]]] = deque([("", root, {})])
        closed_empty = 0
        closed_prefix = 0
        closed_finite = 0
        cycles = []
        open_leaves = []
        max_bound = 0
        max_d_seen = 0

        while q and (time.perf_counter() - t0) < 25.0:
            sc, m, anc = q.popleft()
            max_d_seen = max(max_d_seen, len(sc))
            if sc and not machine_has_cycle(m):
                closed_finite += 1
                continue
            ch = canonical_dfa_hash(m, max_subsets=2000) if 1 <= len(sc) <= 12 and len(m[0]) <= 300 else None
            if ch is not None and ch in anc:
                cycles.append((anc[ch], sc, ch[0]))
                print(f"  !!! [{tag}] EXACT CYCLE: {anc[ch]} -> {sc} ({ch[0]} dfa st) !!!", flush=True)
                continue
            if len(sc) >= 4:
                pk = try_prefix_obstruction(m, max_L=7, max_steps=6, word_cap=8000)
                if pk is not None and pk["all_widths_covered"]:
                    closed_prefix += 1
                    max_bound = max(max_bound, len(sc) + int(pk["steps"]) - 1)
                    continue
            if len(sc) >= 14 or len(m[0]) > 25000:
                open_leaves.append((sc, len(m[0]), min_accepted_half_len(m)))
                continue
            n_anc = dict(anc)
            if ch is not None:
                n_anc[ch] = sc
            for mode in ("G", "S"):
                try:
                    cm = lift_exact(m, mode, enforce_non_f=False, max_raw_states=200000)
                except MemoryError:
                    open_leaves.append((sc + mode, -1, -1))
                    continue
                if cm is None:
                    closed_empty += 1
                    max_bound = max(max_bound, len(sc))
                else:
                    q.append((sc + mode, cm, n_anc))
        while q:
            sc, m, _ = q.popleft()
            open_leaves.append((sc, len(m[0]), min_accepted_half_len(m)))

        closed = len(open_leaves) == 0 and len(cycles) == 0
        rec = {
            "closed": closed,
            "max_depth_bound": max_bound if closed else None,
            "max_d_seen": max_d_seen,
            "closed_empty": closed_empty,
            "closed_prefix": closed_prefix,
            "closed_finite": closed_finite,
            "cycles": cycles,
            "open_count": len(open_leaves),
            "open_leaves": open_leaves[:10],
            "elapsed_s": round(time.perf_counter() - t0, 2),
        }
        out[tag] = rec
        print(
            f"  {tag:10s}: closed={str(closed):5s} bound={str(rec['max_depth_bound']):4s} max_d={max_d_seen:2d} "
            f"pref={closed_prefix} open={len(open_leaves)} sample={open_leaves[:4]} ({rec['elapsed_s']}s)",
            flush=True,
        )
    return out


def main() -> None:
    r1 = analyze_196_orbit(max_t=3000)
    r2 = push_q3_q4()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "orbit_196_and_q34.json").write_text(
        json.dumps({"orbit_196": r1, "q3_q4": r2}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/orbit_196_and_q34.json.", flush=True)


if __name__ == "__main__":
    main()
