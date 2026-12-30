"""Two clean, fast empirical audits:
1. Unbiased stationary even-width vs odd-width P(row_W in F) after 15 burn-in steps
   (starting from BOTH even and odd widths so parity is 100% mixed!).
2. 196 orbit minimum carry-column fraction & minimum pre-F obstruction count across t = 1..5000
   (widths W = 3..2080), testing whether 196 ever approaches F or exhibits any drift!
"""

from __future__ import annotations

import json
from pathlib import Path
import random
import numpy as np


FORB_S = {5, 6, 7, 8, 15, 16, 17, 18}


def audit_stationary_even_odd_pF() -> dict:
    print("=== 1. Unbiased Stationary Even vs Odd P(row_W in F) (15-step burn-in) ===", flush=True)
    rng = random.Random(1962026)
    by_w_tot: dict[int, int] = {}
    by_w_hit: dict[int, int] = {}
    # Start from random 6..11-digit seeds (mix of even and odd!), advance 15 steps, check if row in F
    # (Skip seeds that already hit a palindrome early? No, take ALL non-palindrome states at step 15!)
    for _ in range(300000):
        w0 = rng.randint(6, 11)
        x = rng.randint(10 ** (w0 - 1), 10 ** w0 - 1)
        hit_early = False
        for step in range(15):
            s = str(x)
            # Check if x is already carry-free
            if all(int(a) + int(b) <= 9 for a, b in zip(s[: (len(s) + 1) // 2], s[::-1])):
                hit_early = True
                break
            x = x + int(s[::-1])
        if hit_early:
            continue
        s = str(x)
        W = len(s)
        by_w_tot[W] = by_w_tot.get(W, 0) + 1
        half = (W + 1) // 2
        if all(int(s[i]) + int(s[W - 1 - i]) <= 9 for i in range(half)):
            by_w_hit[W] = by_w_hit.get(W, 0) + 1

    out = {}
    for W in sorted(by_w_tot):
        tot = by_w_tot[W]
        h = by_w_hit.get(W, 0)
        if tot >= 5000 and h >= 5:
            p = h / tot
            half = (W + 1) // 2
            p_col = p ** (1.0 / half)
            p_w = p ** (2.0 / W)
            out[str(W)] = {"tot": tot, "hits": h, "p": p, "half_cols": half, "p_per_half_col": round(p_col, 6), "p_per_W_over_2": round(p_w, 6)}
            print(f"  W={W:2d} ({'even' if W%2==0 else 'odd '}, half={half:2d}): {h:4d}/{tot:6d} = {p:.5e} | p^(1/half)={p_col:.5f} | p^(2/W)={p_w:.5f}", flush=True)
    return out


def audit_196_5000() -> dict:
    print("\n=== 2. 196 Orbit Distance-to-F Audit over t = 1..5000 ===", flush=True)
    x = 196
    min_carry_frac = (1.0, -1, 0)
    min_forbS_frac = (1.0, -1, 0)
    by_window = []
    w_carries = []
    for t in range(1, 5001):
        s = str(x)
        x = x + int(s[::-1])
        s = str(x)
        W = len(s)
        half = (W + 1) // 2
        n_carry_cols = 0
        n_forb_S = 0
        for i in range(half):
            p = int(s[i]) + int(s[W - 1 - i])
            if p >= 10:
                n_carry_cols += 1
            if p in FORB_S:
                n_forb_S += 1
        assert n_carry_cols > 0, f"196 hit F at t={t}!"
        cf = n_carry_cols / half
        sf = n_forb_S / half
        if t >= 100:
            if cf < min_carry_frac[0]:
                min_carry_frac = (round(cf, 5), t, W)
            if sf < min_forbS_frac[0]:
                min_forbS_frac = (round(sf, 5), t, W)
        w_carries.append(cf)
        if t in (500, 1000, 2000, 3000, 4000, 5000):
            by_window.append({"t": t, "W": W, "mean_carry_col_frac": round(float(np.mean(w_carries[-500:])), 5), "min_last_500": round(float(np.min(w_carries[-500:])), 5)})
            print(f"  t={t:4d} W={W:4d} | mean_carry_cols/half (last 500) = {by_window[-1]['mean_carry_col_frac']:.5f} | min = {by_window[-1]['min_last_500']:.5f}", flush=True)
    print(f"  Global mins (t=100..5000): min_carry_col_frac={min_carry_frac}, min_forbS_frac={min_forbS_frac}", flush=True)
    return {"min_carry_frac": min_carry_frac, "min_forbS_frac": min_forbS_frac, "windows": by_window}


def main() -> None:
    r1 = audit_stationary_even_odd_pF()
    r2 = audit_196_5000()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "stationary_pF_and_196_5000.json").write_text(json.dumps({"stationary_pF": r1, "audit_196_5000": r2}, indent=2), encoding="utf-8")
    print("Saved evidence/stationary_pF_and_196_5000.json.", flush=True)


if __name__ == "__main__":
    main()
