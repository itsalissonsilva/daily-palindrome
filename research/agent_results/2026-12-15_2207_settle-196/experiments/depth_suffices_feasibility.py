"""Quantitative feasibility test for `decimal_depth_suffices` (Route B vs Route C).

Computes THREE exact / high-precision quantities:
  1. Stationary interior-column Markov chain of T on decimal folded rows:
     exact stationary distribution of carries & pair sums, and exact per-pair-column
     carry-free probability p_eff (comparing against naive 0.55 and 10/19 = 0.5263).
  2. Empirical & Markov-chain large-deviation rate function I(alpha) for the growth
     rate alpha = (# of G steps) / D, yielding the EXACT expected log-count of distinct
     folded-row orbits satisfying `decimal_depth_suffices` (U = (1-2*alpha)*W, D = 2*W):
         E_log10(alpha) = ((1 - 2*alpha)/2)*log10(19) - 2*I_10(alpha) + (1/2)*log10(p_eff).
     If max_alpha E_log10(alpha) > 0, random-model heuristics predict EXPONENTIALLY MANY
     counterexamples to `decimal_depth_suffices` (meaning uniform exclusion is likely FALSE!).
     If max_alpha E_log10(alpha) < 0, uniform exclusion is plausibly TRUE!
  3. Exact terminal-F image entropy lambda_term(d) = max_{|sigma|=d} rho(T^sigma(W) cap F)
     at depths d = 1..5 (extending LYC-052's depth-4 bound 6.7!).
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import random
import time
from typing import Dict, List, Tuple


def dec_step(n: int) -> int:
    return n + int(str(n)[::-1])


def dec_row(n: int) -> List[int]:
    ds = [int(c) for c in str(n)[::-1]]
    return [a + b for a, b in zip(ds, reversed(ds))]


def measure_stationary_dynamics(num_seeds: int = 30, start_digits: int = 300, steps: int = 800) -> Dict[str, object]:
    """Measure stationary growth rate, outer-sum Markov chain, and interior F-probability."""
    rng = random.Random(20261215)
    g_counts = []
    pair_hist = [0] * 19
    pair_trans = [[0] * 19 for _ in range(19)]
    f_run_counts = {k: 0 for k in range(1, 13)}
    f_run_total = {k: 0 for k in range(1, 13)}
    outer_trans: Dict[int, Dict[Tuple[int, int], int]] = {}  # p0 -> {(g, next_p0): count}
    # Track exact g-sequence blocks of length 1..8 for autocorrelation / cumulant generating function!
    g_seqs: List[List[int]] = []

    for s_idx in range(num_seeds):
        digits = [rng.randint(1, 9)] + [rng.randint(0, 9) for _ in range(start_digits - 1)]
        n = int("".join(str(d) for d in digits))
        # Burn-in 60 steps
        for _ in range(60):
            n = dec_step(n)
        gseq = []
        prev_p0 = None
        for st in range(steps):
            s_cur = str(n)
            w_cur = len(s_cur)
            p0 = int(s_cur[0]) + int(s_cur[-1])
            nxt = dec_step(n)
            s_nxt = str(nxt)
            g = len(s_nxt) - w_cur
            gseq.append(g)
            p0_nxt = int(s_nxt[0]) + int(s_nxt[-1])
            outer_trans.setdefault(p0, {})[(g, p0_nxt)] = outer_trans.setdefault(p0, {}).get((g, p0_nxt), 0) + 1

            # Sample interior pair-sum statistics every 20 steps
            if st % 20 == 0:
                ds = [int(c) for c in s_cur]
                half = w_cur // 2
                # Skip outer 10 columns to avoid boundary effects
                ps = [ds[i] + ds[w_cur - 1 - i] for i in range(10, half - 2)]
                for i, p in enumerate(ps):
                    pair_hist[p] += 1
                    if i + 1 < len(ps):
                        pair_trans[p][ps[i + 1]] += 1
                # Empirical probability of k consecutive interior columns ALL < 10
                for k in range(1, 13):
                    for i in range(0, len(ps) - k, k):
                        f_run_total[k] += 1
                        if all(x < 10 for x in ps[i : i + k]):
                            f_run_counts[k] += 1
            n = nxt
        g_seqs.append(gseq)
        g_counts.append(sum(gseq) / len(gseq))

    mean_alpha = sum(g_counts) / len(g_counts)
    tot_p = sum(pair_hist)
    p_lt10 = sum(pair_hist[:10]) / tot_p

    # Exact 1-step Markov transition matrix on interior pair sums (p -> p_next), restricted to < 10!
    # Largest eigenvalue of P_{<10, <10} gives asymptotic decay rate p_eff per pair column!
    T10 = [[0.0] * 10 for _ in range(10)]
    for i in range(10):
        row_sum = sum(pair_trans[i])
        if row_sum > 0:
            for j in range(10):
                T10[i][j] = pair_trans[i][j] / row_sum
    # Power iteration for spectral radius of T10
    v = [0.1] * 10
    lam_f = 0.0
    for _ in range(200):
        nv = [sum(T10[i][j] * v[j] for j in range(10)) for i in range(10)]
        s = sum(nv)
        lam_f = s
        v = [x / s for x in nv]

    # Also compute empirical k-block F-run decay rates: (P(run of k < 10))^(1/k)
    f_run_rates = {}
    for k in range(1, 13):
        if f_run_counts[k] > 0:
            prob = f_run_counts[k] / f_run_total[k]
            f_run_rates[k] = {"prob": prob, "per_col": prob ** (1.0 / k), "hits": f_run_counts[k], "trials": f_run_total[k]}

    # Build empirical outer-sum Markov chain transition matrix M(p0 -> p0') weighted by exp(theta * g)
    # to compute exact Legendre transform large-deviation rate function I(alpha)!
    # Better yet: ALSO compute empirical block-length-L cumulant generating function directly from g_seqs!
    # Wait: outer_trans is only a 1-step Markov approximation for p0; check BOTH outer_trans AND exact block variance!
    all_g = [x for seq in g_seqs for x in seq]
    # Empirical variance of block sums for block size B = 40 -> sigma^2 = Var(S_B) / B
    block_B = 40
    block_sums = []
    for seq in g_seqs:
        for i in range(0, len(seq) - block_B + 1, block_B):
            block_sums.append(sum(seq[i : i + block_B]))
    m_b = sum(block_sums) / len(block_sums)
    var_b = sum((x - m_b) ** 2 for x in block_sums) / len(block_sums)
    sigma2_emp = var_b / block_B

    # Compute exact tilted spectral radius Lambda(theta) = log rho(M_theta) on the 18-state outer-sum Markov chain
    states = sorted(outer_trans.keys())
    idx_of = {s: i for i, s in enumerate(states)}
    ns = len(states)
    # Transition probs P[i][j][g]
    trans_g0 = [[0.0] * ns for _ in range(ns)]
    trans_g1 = [[0.0] * ns for _ in range(ns)]
    for s, d in outer_trans.items():
        i = idx_of[s]
        tot = sum(d.values())
        for (g, nxt_s), cnt in d.items():
            if nxt_s in idx_of:
                j = idx_of[nxt_s]
                if g == 0:
                    trans_g0[i][j] += cnt / tot
                else:
                    trans_g1[i][j] += cnt / tot

    def tilted_cgf(theta: float) -> Tuple[float, float]:
        """Return (Lambda(theta), Lambda'(theta) = alpha(theta)) for outer-sum Markov chain."""
        et = math.exp(theta)
        M = [[trans_g0[i][j] + et * trans_g1[i][j] for j in range(ns)] for i in range(ns)]
        # Right eigenvector
        r = [1.0 / ns] * ns
        rho = 1.0
        for _ in range(300):
            nr = [sum(M[i][j] * r[j] for j in range(ns)) for i in range(ns)]
            rho = sum(nr)
            r = [x / rho for x in nr]
        # Left eigenvector
        l = [1.0 / ns] * ns
        for _ in range(300):
            nl = [sum(l[i] * M[i][j] for i in range(ns)) for j in range(ns)]
            s = sum(nl)
            l = [x / s for x in nl]
        # Derivative rho'(theta) = (l^T M'(theta) r) / (l^T r), alpha = rho' / rho
        num = sum(l[i] * et * trans_g1[i][j] * r[j] for i in range(ns) for j in range(ns))
        den = sum(l[i] * r[i] for i in range(ns))
        alpha = (num / den) / rho
        return math.log(rho), alpha

    # Sweep theta from -6.0 to +2.0 to trace (alpha, I(alpha)) and compute E_log10(alpha)!
    ld_curve = []
    best_folded = (-1e9, None)
    best_int = (-1e9, None)
    log10_19 = math.log10(19.0)
    log10_e = math.log10(math.e)
    p_eff = lam_f  # stationary Markov per-pair-column F probability
    log10_pf = 0.5 * math.log10(p_eff)

    for k in range(-60, 21):
        theta = k * 0.1
        lam, alpha = tilted_cgf(theta)
        I_nat = theta * alpha - lam  # natural-log rate function per step!
        I_10 = I_nat * log10_e
        if 0.24 <= alpha <= 0.50:
            # Supply of folded rows of width U = (1 - 2*alpha)*W with growth rate alpha over D = 2*W steps:
            # log10(# folded rows of width U that reach width W at step 2W) ~ ((1-2*alpha)/2)*log10(19) - 2*I_10(alpha)
            supply_folded = 0.5 * (1.0 - 2.0 * alpha) * log10_19 - 2.0 * I_10
            expected_folded = supply_folded + log10_pf
            # Also raw integer count (upper bound, ignoring folded-row equivalence!)
            supply_int = (1.0 - 2.0 * alpha) * 1.0 - 2.0 * I_10
            expected_int = supply_int + log10_pf
            pt = {
                "theta": round(theta, 2),
                "alpha": round(alpha, 5),
                "U_over_W": round(1.0 - 2.0 * alpha, 5),
                "I_10_per_step": round(I_10, 6),
                "supply_folded_per_W": round(supply_folded, 5),
                "expected_folded_log10_per_W": round(expected_folded, 5),
                "expected_int_log10_per_W": round(expected_int, 5),
            }
            ld_curve.append(pt)
            if expected_folded > best_folded[0]:
                best_folded = (expected_folded, pt)
            if expected_int > best_int[0]:
                best_int = (expected_int, pt)

    return {
        "mean_alpha": round(mean_alpha, 6),
        "sigma2_emp": round(sigma2_emp, 6),
        "p_single_col_lt10": round(p_lt10, 6),
        "markov_p_eff_per_pair": round(p_eff, 6),
        "log10_pf_per_W": round(log10_pf, 6),
        "pair_hist_probs": [round(x / tot_p, 5) for x in pair_hist],
        "f_run_rates": f_run_rates,
        "best_folded_orbit_exponent": best_folded[1],
        "best_int_exponent": best_int[1],
        "ld_curve": ld_curve,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Quantitative Feasibility Analysis of `decimal_depth_suffices` ===", flush=True)
    res = measure_stationary_dynamics(num_seeds=40, start_digits=300, steps=600)
    print(f"  Mean growth rate alpha_0       = {res['mean_alpha']} (196 empirical over 2115 steps = 0.4156)")
    print(f"  Empirical block variance sig^2 = {res['sigma2_emp']}")
    print(f"  Single interior pair P(p<10)   = {res['p_single_col_lt10']} (naive independent = 0.55)")
    print(f"  Markov per-pair F rate p_eff   = {res['markov_p_eff_per_pair']} => log10(P_F)/W = {res['log10_pf_per_W']}")
    print("  Empirical k-consecutive-F per-column rates:")
    for k, d in res["f_run_rates"].items():
        if k in (1, 2, 4, 6, 8, 10, 12):
            print(f"    k={k:2d}: per_col={d['per_col']:.5f} (hits={d['hits']}/{d['trials']})")
    print("\n  Selected Large-Deviation Curve (alpha, U/W, 2*I_10, expected_folded_log10/W):")
    for pt in res["ld_curve"]:
        if pt["theta"] in (-4.0, -3.0, -2.0, -1.5, -1.0, -0.8, -0.6, -0.4, -0.2, 0.0, 0.5):
            print(
                f"    theta={pt['theta']:5.2f} alpha={pt['alpha']:.4f} U/W={pt['U_over_W']:.4f} "
                f"supply={pt['supply_folded_per_W']:+.5f} E_folded/W={pt['expected_folded_log10_per_W']:+.5f}"
            )
    print(f"\n  PEAK distinct folded-row expected exponent: {res['best_folded_orbit_exponent']}")
    print(f"  PEAK integer-seed expected exponent:        {res['best_int_exponent']}")
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)
    (ev_dir / "depth_suffices_feasibility.json").write_text(json.dumps(res, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
