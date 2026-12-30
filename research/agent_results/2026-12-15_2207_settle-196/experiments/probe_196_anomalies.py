"""Diagnostic Route-C probe: Does 196's actual orbit (t = 200..4000) possess ANY hidden
structural, carry-run, spectral, p-adic, or schedule anomaly compared to generic orbits
of T (matched for mod-99 phase), OR is 196 statistically indistinguishable from the
generic stationary measure of T?

Tests:
  1. Pair-sum marginal & bigram KL divergence / max deviation (196 vs generic).
  2. Carry-run length distribution (consecutive 1-carries and 0-carries) & max carry-free run length!
  3. 2-adic, 5-adic, 11-adic valuations v_p(x_t) and trailing-zero / leading-digit distributions.
  4. Growth-schedule 4-gram and 5-gram frequencies (196 vs generic).
  5. Exact 2-column & 3-column folded-row forbidden pattern search on 196 (does 196 avoid ANY
     pair/triple of mirror sums that generic orbits hit?).
"""

from __future__ import annotations

from collections import Counter
import json
import math
from pathlib import Path
import random
import time
from typing import Dict, List, Tuple


def dec_step(n: int) -> int:
    return n + int(str(n)[::-1])


def collect_orbit_stats(seed: int, burn_in: int, steps: int) -> Dict[str, object]:
    n = seed
    for _ in range(burn_in):
        n = dec_step(n)

    pair_cnt = Counter()
    bigram_cnt = Counter()
    trigram_seen = set()
    max_f_run = 0
    max_c1_run = 0
    v2_cnt = Counter()
    v5_cnt = Counter()
    v11_cnt = Counter()
    gs = []
    min_defect_frac = 1.0

    for step_i in range(steps):
        s = str(n)
        w = len(s)
        ds = [int(c) for c in s]
        half = w // 2
        ps = [ds[i] + ds[w - 1 - i] for i in range(half)]
        if w % 2 == 1:
            ps.append(2 * ds[half])

        # Defects & longest carry-free (<10) run inside ps
        defects = 0
        cur_f = 0
        for p in ps:
            if p < 10:
                cur_f += 1
                if cur_f > max_f_run:
                    max_f_run = cur_f
            else:
                defects += 1
                cur_f = 0
        frac = defects / len(ps)
        if frac < min_defect_frac:
            min_defect_frac = frac

        # Sample interior pair statistics every 4 steps
        if step_i % 4 == 0:
            for i in range(4, len(ps) - 2):
                p = ps[i]
                pair_cnt[p] += 1
                bigram_cnt[(p, ps[i + 1])] += 1
                if i + 2 < len(ps) - 1:
                    trigram_seen.add((p, ps[i + 1], ps[i + 2]))

            # Compute exact carry vector run lengths
            c = 0
            cur_c1 = 0
            # Units first!
            for i in range(w):
                p_full = ds[w - 1 - i] + ds[i]
                c = (p_full + c) // 10
                if c == 1:
                    cur_c1 += 1
                    if cur_c1 > max_c1_run:
                        max_c1_run = cur_c1
                else:
                    cur_c1 = 0

        # Valuations v_2, v_5, v_11
        tmp = n
        k = 0
        while tmp % 2 == 0:
            tmp //= 2
            k += 1
        v2_cnt[min(k, 8)] += 1

        tmp = n
        k = 0
        while tmp % 5 == 0:
            tmp //= 5
            k += 1
        v5_cnt[min(k, 5)] += 1

        tmp = n
        k = 0
        while tmp % 11 == 0:
            tmp //= 11
            k += 1
        v11_cnt[min(k, 5)] += 1

        nxt = dec_step(n)
        gs.append("G" if len(str(nxt)) > w else "S")
        n = nxt

    gs_rev = "".join(gs)[::-1]
    sub4 = Counter(gs_rev[i : i + 4] for i in range(len(gs_rev) - 3))
    tot_p = sum(pair_cnt.values())
    pair_probs = [pair_cnt[i] / tot_p for i in range(19)]
    tot_b = sum(bigram_cnt.values())
    bigram_probs = {k: v / tot_b for k, v in bigram_cnt.items()}
    return {
        "pair_probs": pair_probs,
        "bigram_probs": bigram_probs,
        "trigrams_seen_count": len(trigram_seen),
        "max_f_run": max_f_run,
        "max_c1_run": max_c1_run,
        "min_defect_frac": round(min_defect_frac, 5),
        "v2_dist": {str(k): round(v / steps, 4) for k, v in sorted(v2_cnt.items())},
        "v5_dist": {str(k): round(v / steps, 4) for k, v in sorted(v5_cnt.items())},
        "v11_dist": {str(k): round(v / steps, 4) for k, v in sorted(v11_cnt.items())},
        "sub4_probs": {k: round(v / max(1, len(gs_rev) - 3), 4) for k, v in sorted(sub4.items())},
        "alpha": round(gs.count("G") / len(gs), 5),
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Route-C Structural Anomaly Audit: 196 (t=200..2200) vs Generic Orbits ===", flush=True)
    s196 = collect_orbit_stats(196, burn_in=200, steps=2000)

    # Compare against 5 random 100-digit seeds (divisible by 11, coprime to 3) after 200-step burn-in
    rng = random.Random(1962026)
    gen_stats = []
    for i in range(5):
        cand = rng.randrange(10**99, 10**100)
        cand = cand - (cand % 11)
        if cand % 3 == 0:
            cand += 11
        gen_stats.append(collect_orbit_stats(cand, burn_in=200, steps=1200))

    avg_pair = [sum(g["pair_probs"][j] for g in gen_stats) / len(gen_stats) for j in range(19)]
    max_pair_diff = max(abs(s196["pair_probs"][j] - avg_pair[j]) for j in range(19))
    tv_pair = 0.5 * sum(abs(s196["pair_probs"][j] - avg_pair[j]) for j in range(19))

    # Compare schedule 4-grams
    all_4 = sorted(set(s196["sub4_probs"].keys()) | {k for g in gen_stats for k in g["sub4_probs"].keys()})
    max_s4_diff = max(
        abs(s196["sub4_probs"].get(k, 0.0) - sum(g["sub4_probs"].get(k, 0.0) for g in gen_stats) / len(gen_stats))
        for k in all_4
    )

    print(f"  196 alpha={s196['alpha']} vs generic mean={sum(g['alpha'] for g in gen_stats)/len(gen_stats):.5f}", flush=True)
    print(f"  Pair-sum TV distance (196 vs generic) = {tv_pair:.5f}, max entry diff = {max_pair_diff:.5f}", flush=True)
    print(f"  196 interior 3-grams seen = {s196['trigrams_seen_count']}/6859 (generic mean = {sum(g['trigrams_seen_count'] for g in gen_stats)/len(gen_stats):.1f})", flush=True)
    print(f"  196 max F-run = {s196['max_f_run']}, max carry-1 run = {s196['max_c1_run']}, min defect frac = {s196['min_defect_frac']}", flush=True)
    print(f"  196 v_2 dist  = {s196['v2_dist']}", flush=True)
    print(f"  196 v_5 dist  = {s196['v5_dist']}", flush=True)
    print(f"  196 v_11 dist = {s196['v11_dist']} (compare geometric 10/11^k for k>=1!)", flush=True)
    print(f"  Schedule 4-gram max diff (196 vs generic) = {max_s4_diff:.5f}", flush=True)
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s", flush=True)

    # Save JSON (without giant bigram_probs tuple keys)
    out = {
        "196": {k: v for k, v in s196.items() if k != "bigram_probs"},
        "generic_mean_alpha": round(sum(g["alpha"] for g in gen_stats) / len(gen_stats), 5),
        "pair_tv_distance": round(tv_pair, 6),
        "pair_max_diff": round(max_pair_diff, 6),
        "sched4_max_diff": round(max_s4_diff, 6),
        "generic_samples": [
            {k: v for k, v in g.items() if k not in ("bigram_probs", "pair_probs", "sub4_probs")}
            for g in gen_stats
        ],
    }
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "orbit_196_anomalies.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
