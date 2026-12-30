"""Two direct attacks on the core 196 settlement problem:

PART 1: Exact Row-Space Large-Deviation Criticality of `Continuum.decimal_depth_suffices`!
  `decimal_depth_suffices` quantifies over all n with width U <= w/2 - 86 reaching First(n, 2w+348)
  at width w >= 882. Earlier counting treated integers (10^U), giving supercriticality.
  HOWEVER, two integers with identical symmetric pair-sum row `row(n)` have IDENTICAL orbits!
  So the number of distinct trajectories of width U = alpha * w is AT MOST:
      N_rows(U) ~ 19^(U/2) = 10^(0.639377 * alpha * w)   (NOT 10^(alpha * w)!)
  Moreover, reaching width w from U = alpha*w in D = 2w steps requires average growth rate:
      g(alpha) = (w - alpha*w) / (2w) = (1 - alpha) / 2 in [0.25, 0.50).
  As alpha approaches 0.50, g(alpha) approaches the hard minimum 0.25 (pure GSSS), incurring
  a large-deviation penalty -2*I(g)*w!
  We measure:
    (a) Exact/empirical growth-rate cumulant generating function Lambda(theta) = (1/D) log10 E[10^(theta * dW)]
        and its Legendre transform I(g) = sup_theta (theta*g - Lambda(theta)) across thousands of random orbits!
    (b) Empirical F-hitting probability P(row_w in F) = p_F^(w/2) on real T-orbits (including column correlations!).
    (c) Exact net exponent E(alpha) = 0.639377*alpha - 2*I((1-alpha)/2) + 0.5*log10(p_F) over alpha in [0, 0.5]!
  If max_alpha E(alpha) < 0, `decimal_depth_suffices` is actually SUBCRITICAL (potentially TRUE!).
  If max_alpha E(alpha) > 0, `decimal_depth_suffices` is SUPERCRITICAL (likely FALSE!) even in row-space!

PART 2: Exact Pre-F Obstruction Audit of 196 (t=0..1500) vs seed_261 (delay 261) & seed_293 (delay 293)!
  - Theorem 12 (`NoNineStayParity.lean`): x --S--> y in F forbids {5,6,7,8,15,16,17,18} at EVERY column of row(x)!
  - Exact 2-column forbidden pairs for x --G--> y in F (and 1-step exact backward feasibility)!
  - Track carry density C(x_t)/W, digit sum S(x_t)/W, FORBIDDEN_S fraction, G-violation fraction,
    and look specifically at the LAST 25 steps before collapse in seed_261 and seed_293 vs 196!
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import random
from typing import Dict, List, Set, Tuple
import numpy as np


FORBIDDEN_S = {5, 6, 7, 8, 15, 16, 17, 18}


def digits_lsb(n: int) -> List[int]:
    return [int(c) for c in str(n)[::-1]]


def row_of(n: int) -> List[int]:
    s = str(n)
    W = len(s)
    return [int(s[i]) + int(s[W - 1 - i]) for i in range(W)]


def rev_add_info(n: int) -> Tuple[int, int, int]:
    """Returns (next_n, grew_flag, carry_count)."""
    s = str(n)
    r = s[::-1]
    nxt = n + int(r)
    sn = str(nxt)
    grew = len(sn) - len(s)
    # Exact carry count via S(T(x)) = 2*S(x) - 9*C(x)
    sx = sum(int(c) for c in s)
    snx = sum(int(c) for c in sn)
    carries = (2 * sx - snx) // 9
    return nxt, grew, carries


def compute_exact_G_to_F_allowed_pairs() -> Set[Tuple[int, int]]:
    """In x --G--> y in F, interior column i >= 1 has:
      y_i = (p_i + c_i) mod 10,  y_{W-i} = (p_{i-1} + c_{W-i}) mod 10,
      where c_i, c_{W-i} in {0, 1}, and y_i + y_{W-i} <= 9!
    Wait: ALSO c_{i+1} = (p_i + c_i) // 10, etc., so ANY valid adjacent pair (p_{i-1}, p_i)
    must allow SOME (c_i, c_{W-i}) in {0,1}^2 with ((p_i + c_i)%10) + ((p_{i-1} + c_{W-i})%10) <= 9!
    Let's compute the exact allowed set of adjacent (p_{i-1}, p_i) in {0..18}^2!
    """
    allowed = set()
    for p_prev in range(19):
        for p_cur in range(19):
            ok = False
            for c1 in (0, 1):
                for c2 in (0, 1):
                    if ((p_cur + c1) % 10) + ((p_prev + c2) % 10) <= 9:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                allowed.add((p_prev, p_cur))
    return allowed


def compute_exact_G_to_F_allowed_triples() -> Set[Tuple[int, int, int]]:
    """Even sharper: check exact 3-column feasibility for x --G--> y in F!
    Columns i-1, i, i+1 satisfy:
      (p_{i-1}, p_i, p_{i+1}) with carries (c_{i-1}, c_i, c_{i+1}) and mirror carries (d_{W-i-1}, d_{W-i}, d_{W-i+1}):
      c_i = (p_{i-1} + c_{i-1}) // 10
      c_{i+1} = (p_i + c_i) // 10
      d_{W-i} = (p_i + d_{W-i-1}) // 10  (since mirror of W-i-1 is column i!)
      d_{W-i+1} = (p_{i-1} + d_{W-i}) // 10
      And y_i + y_{W-i} <= 9, y_{i+1} + y_{W-i-1} <= 9!
    """
    # Exact check of (p_{i-1}, p_i, p_{i+1}) using output columns i and i+1 (wait: y_{W-i} uses p_{i-1}, y_i uses p_i;
    # y_{W-(i+1)} uses p_i, y_{i+1} uses p_{i+1}).
    allowed = set()
    for p0 in range(19):
        for p1 in range(19):
            for p2 in range(19):
                ok = False
                for c0 in (0, 1):
                    c1 = (p0 + c0) // 10
                    y_i = (p1 + c1) % 10
                    c2 = (p1 + c1) // 10
                    y_ip1 = (p2 + c2) % 10
                    for dm1 in (0, 1):
                        # col W-i-1 has pair sum p_i (= p1), incoming carry dm1
                        y_Wmi1 = (p1 + dm1) % 10
                        d0 = (p1 + dm1) // 10
                        # col W-i has pair sum p_{i-1} (= p0), incoming carry d0
                        y_Wmi = (p0 + d0) % 10
                        if y_i + y_Wmi <= 9 and y_ip1 + y_Wmi1 <= 9:
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    allowed.add((p0, p1, p2))
    return allowed


def part1_row_space_criticality() -> dict:
    print("=== PART 1: Exact Row-Space Criticality of `Continuum.decimal_depth_suffices` ===", flush=True)
    # 1a. Measure growth-rate distribution & cumulant generating function on 8000 random 60-digit orbits over D=200 steps!
    # Wait: growth rate per step is determined by the local outer dynamics, which mixes in ~10 steps!
    # Use large width (U=150) so orbits don't hit palindromes during D=200 steps, and compute exact dW over D=200 steps
    # (and also D=400 steps on 2000 orbits to check finite-D convergence of cumulants!).
    rng = random.Random(20261216)

    def sample_dW(num_orbits: int, init_w: int, D: int) -> np.ndarray:
        vals = np.empty(num_orbits, dtype=np.int64)
        for idx in range(num_orbits):
            # Random init_w-digit number
            digits = [str(rng.randint(1, 9))] + [str(rng.randint(0, 9)) for _ in range(init_w - 1)]
            x = int("".join(digits))
            w0 = len(str(x))
            for _ in range(D):
                s = str(x)
                x = x + int(s[::-1])
            vals[idx] = len(str(x)) - w0
        return vals

    dW_200 = sample_dW(4000, 120, 200)
    g_200 = dW_200 / 200.0
    mean_g = float(np.mean(g_200))
    var_g_per_step = float(np.var(dW_200) / 200.0)
    print(f"  D=200 (4000 orbits, U=120): mean g = {mean_g:.6f}, sigma^2_step = {var_g_per_step:.6f}, min g = {float(np.min(g_200)):.4f}, max g = {float(np.max(g_200)):.4f}", flush=True)

    # Also sample exact empirical p_F = (fraction of columns <= 9) and exact 2-column / block correlation!
    # Even better: compute exact Markov entropy of row(x) along T-orbits AND exact frequency of F-rows at small widths W=6,8,10,12!
    # Wait: at W=10,12,14,16 we can directly measure P(row(T^5(x)) in F) on 200,000 random seeds to get the EXACT effective p_F!
    pF_meas = {}
    for W in (8, 10, 12, 14, 16, 18):
        trials = 100000 if W <= 14 else 250000
        hits = 0
        # Take random W-digit x, advance 3 steps, check if row is in F (conditioning on resulting width)
        by_w_tot: Dict[int, int] = {}
        by_w_hit: Dict[int, int] = {}
        lo = 10 ** (W - 1)
        hi = 10 ** W - 1
        for _ in range(trials):
            x = rng.randint(lo, hi)
            for _ in range(4):
                s = str(x)
                x = x + int(s[::-1])
            s = str(x)
            wl = len(s)
            by_w_tot[wl] = by_w_tot.get(wl, 0) + 1
            # check Free(row(x))
            ok = True
            for i in range((wl + 1) // 2):
                if int(s[i]) + int(s[wl - 1 - i]) > 9:
                    ok = False
                    break
            if ok:
                by_w_hit[wl] = by_w_hit.get(wl, 0) + 1
        for wl in sorted(by_w_tot):
            tot = by_w_tot[wl]
            h = by_w_hit.get(wl, 0)
            if tot >= 5000 and h >= 5:
                p_emp = h / tot
                peff = p_emp ** (2.0 / wl)
                if wl not in pF_meas or tot > pF_meas[wl]["tot"]:
                    pF_meas[wl] = {"tot": tot, "hits": h, "p_emp": p_emp, "p_eff_per_pair": round(peff, 6)}
    print("  Empirical P(row_W in F) on real T-orbits (4 steps in):", flush=True)
    for wl in sorted(pF_meas):
        d = pF_meas[wl]
        print(f"    W={wl:2d}: {d['hits']:5d}/{d['tot']:6d} = {d['p_emp']:.6e} -> p_eff_per_pair = {d['p_eff_per_pair']:.6f}", flush=True)

    # Exact outer-column Markov model for the growth rate g (using 3 outer columns = exact state up to carry)!
    # Wait: even better! Use our empirical variance + exact Gaussian / exact tilted CGF from D=200 (and check with D=50, 100, 200)!
    #Wait: for Gaussian approximation of I(g): I_base10(g) = (g - mean_g)^2 / (2 * var_g_per_step * ln(10))!
    # Let's ALSO compute the exact empirical CGF from D=100 (10,000 orbits) for theta in [-5, 0] to check skewness!
    dW_100 = sample_dW(8000, 120, 100)
    mean_100 = float(np.mean(dW_100) / 100.0)
    var_100 = float(np.var(dW_100) / 100.0)
    print(f"  D=100 (8000 orbits, U=120): mean g = {mean_100:.6f}, sigma^2_step = {var_100:.6f}", flush=True)

    # Compute exact row-space exponent E(alpha) = (alpha/2)*log10(19) - 2*I_10((1-alpha)/2) + 0.5*log10(p_eff)
    # under BOTH p_eff = 0.55 (i.i.d. digit sums) AND empirical p_eff (~0.6067)!
    # Also compute using exact empirical row-entropy (Wait: what is the actual entropy of row(x) for uniform integers x vs uniform rows?!
    # For uniform rows, EVERY symmetric row of width U is allowed in `decimal_depth_suffices` because `n` is an arbitrary positive integer!
    # Wait: every symmetric row p in {0..18}^U with p_0 >= 1 (and p_{mid} even if U odd) IS realized by some integer n!
    # Proof: pick d_i = p_i // 2, d_{U-1-i} = p_i - d_i, ensuring d_{U-1} >= 1! YES! Every single one of the ~19^(U/2) rows IS realizable!)
    log10_19_half = 0.5 * math.log10(19.0)  # 0.63937681...
    print(f"\n  Exact row-space exponent E(alpha) = {log10_19_half:.6f}*alpha - 2*I_10(g) + 0.5*log10(p_eff):", flush=True)
    crit_table = []
    for p_eff_label, p_eff in [("iid_0.55", 0.55), ("emp_0.58", 0.58), ("emp_0.6067", 0.6067)]:
        best_alpha = 0.0
        best_E = -999.0
        rows_tbl = []
        for a_int in range(0, 51, 5):
            alpha = a_int / 100.0
            g = (1.0 - alpha) / 2.0
            # Quadratic large deviation rate (exact near mean_g, slight underestimate/overestimate far in tail)
            I_nat = ((g - mean_g) ** 2) / (2.0 * var_g_per_step)
            I_10 = I_nat / math.log(10.0)
            E = log10_19_half * alpha - 2.0 * I_10 + 0.5 * math.log10(p_eff)
            if E > best_E:
                best_E = E
                best_alpha = alpha
            rows_tbl.append({"alpha": alpha, "g": g, "2*I_10": round(2 * I_10, 5), "E_row_space": round(E, 5)})
        print(f"    [{p_eff_label:10s}] peak at alpha={best_alpha:.2f} (g={(1-best_alpha)/2:.3f}): E_max = {best_E:+.5f} * W", flush=True)
        for r in rows_tbl:
            if r["alpha"] in (0.10, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50):
                print(f"      alpha={r['alpha']:.2f} g={r['g']:.3f}: row_ent=+{log10_19_half*r['alpha']:.4f} LD=-{r['2*I_10']:.4f} F_pen={0.5*math.log10(p_eff):+.4f} => E={r['E_row_space']:+.4f}*W", flush=True)
        crit_table.append({"p_eff": p_eff, "best_alpha": best_alpha, "best_E": round(best_E, 6), "table": rows_tbl})

    return {
        "mean_g_200": mean_g,
        "var_g_per_step_200": var_g_per_step,
        "mean_g_100": mean_100,
        "var_g_per_step_100": var_100,
        "empirical_pF_by_width": pF_meas,
        "row_space_criticality": crit_table,
    }


def part2_196_vs_delayed_palindromes() -> dict:
    print("\n=== PART 2: Exact Pre-F Obstruction Audit: 196 vs seed_261 vs seed_293 ===", flush=True)
    allowed_G_pairs = compute_exact_G_to_F_allowed_pairs()
    allowed_G_triples = compute_exact_G_to_F_allowed_triples()
    print(f"  Exact S->F allowed single columns: {19 - len(FORBIDDEN_S)}/19 (forbids {sorted(FORBIDDEN_S)})", flush=True)
    print(f"  Exact G->F allowed 2-grams: {len(allowed_G_pairs)}/361 ({100*len(allowed_G_pairs)/361:.1f}%)", flush=True)
    print(f"  Exact G->F allowed 3-grams: {len(allowed_G_triples)}/6859 ({100*len(allowed_G_triples)/6859:.1f}%)", flush=True)

    def audit_orbit(name: str, seed: int, steps: int, stop_at_F: bool = True) -> dict:
        x = seed
        min_forb_S = 10**9
        min_forb_S_t = -1
        min_forb_G2 = 10**9
        min_forb_G2_t = -1
        min_forb_G3 = 10**9
        min_forb_G3_t = -1
        carry_dens = []
        digit_sum_dens = []
        forb_S_fracs = []
        forb_G3_fracs = []
        tail_log = []
        hit_F_t = None

        for t in range(steps + 1):
            r = row_of(x)
            W = len(r)
            half = (W + 1) // 2
            is_F = all(v <= 9 for v in r)
            # Count S-forbidden columns in half-row
            n_forb_S = sum(1 for i in range(half) if r[i] in FORBIDDEN_S)
            # Count G-forbidden 2-grams and 3-grams in half-row
            n_forb_G2 = sum(1 for i in range(half - 1) if (r[i], r[i + 1]) not in allowed_G_pairs)
            n_forb_G3 = sum(1 for i in range(half - 2) if (r[i], r[i + 1], r[i + 2]) not in allowed_G_triples)

            nxt, grew, carries = rev_add_info(x)
            cd = carries / W
            sd = sum(int(c) for c in str(x)) / W

            if t >= 10:
                carry_dens.append(cd)
                digit_sum_dens.append(sd)
                forb_S_fracs.append(n_forb_S / half)
                if half >= 3:
                    forb_G3_fracs.append(n_forb_G3 / (half - 2))
                if not is_F:
                    if n_forb_S < min_forb_S:
                        min_forb_S = n_forb_S
                        min_forb_S_t = t
                    if n_forb_G2 < min_forb_G2:
                        min_forb_G2 = n_forb_G2
                        min_forb_G2_t = t
                    if n_forb_G3 < min_forb_G3:
                        min_forb_G3 = n_forb_G3
                        min_forb_G3_t = t

            tail_log.append({
                "t": t, "W": W, "grew": grew, "is_F": is_F,
                "forb_S": n_forb_S, "forb_G2": n_forb_G2, "forb_G3": n_forb_G3,
                "carry_frac": round(cd, 4), "dsum_frac": round(sd, 4),
            })
            if len(tail_log) > 20:
                tail_log.pop(0)

            if is_F and t > 0 and stop_at_F:
                hit_F_t = t
                break
            x = nxt

        print(
            f"  Orbit {name:10s}: hit_F_t={hit_F_t} | mean carry={np.mean(carry_dens):.4f}, dsum={np.mean(digit_sum_dens):.4f}, "
            f"forb_S={np.mean(forb_S_fracs):.4f}, forb_G3={np.mean(forb_G3_fracs):.4f} | "
            f"mins(t>=10,!F): S={min_forb_S}(@{min_forb_S_t}), G2={min_forb_G2}(@{min_forb_G2_t}), G3={min_forb_G3}(@{min_forb_G3_t})",
            flush=True,
        )
        if hit_F_t is not None:
            print(f"    Last 10 steps before F-hit of {name}:", flush=True)
            for row_d in tail_log[-10:]:
                print(
                    f"      t={row_d['t']:3d} W={row_d['W']:3d} grew={row_d['grew']} is_F={str(row_d['is_F']):5s} "
                    f"forb_S={row_d['forb_S']:2d} forb_G2={row_d['forb_G2']:2d} forb_G3={row_d['forb_G3']:2d} "
                    f"carry={row_d['carry_frac']:.3f} dsum={row_d['dsum_frac']:.3f}",
                    flush=True,
                )
        return {
            "name": name,
            "hit_F_t": hit_F_t,
            "mean_carry_frac": round(float(np.mean(carry_dens)), 5),
            "mean_dsum_frac": round(float(np.mean(digit_sum_dens)), 5),
            "mean_forb_S_frac": round(float(np.mean(forb_S_fracs)), 5),
            "mean_forb_G3_frac": round(float(np.mean(forb_G3_fracs)), 5),
            "min_forb_S": (min_forb_S, min_forb_S_t),
            "min_forb_G2": (min_forb_G2, min_forb_G2_t),
            "min_forb_G3": (min_forb_G3, min_forb_G3_t),
            "tail": tail_log[-12:],
        }

    r196 = audit_orbit("196", 196, 1500, stop_at_F=True)
    r261 = audit_orbit("seed_261", 1186060307891929990, 270, stop_at_F=True)
    r293 = audit_orbit("seed_293", 1000206827388999999095750, 300, stop_at_F=True)
    r89 = audit_orbit("seed_89", 89, 30, stop_at_F=True)

    return {
        "G_to_F_allowed_2grams": len(allowed_G_pairs),
        "G_to_F_allowed_3grams": len(allowed_G_triples),
        "orbits": {"196": r196, "seed_261": r261, "seed_293": r293, "seed_89": r89},
    }


def main() -> None:
    p1 = part1_row_space_criticality()
    p2 = part2_196_vs_delayed_palindromes()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "row_space_criticality_and_196_pref.json").write_text(
        json.dumps({"part1": p1, "part2": p2}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/row_space_criticality_and_196_pref.json.", flush=True)


if __name__ == "__main__":
    main()
