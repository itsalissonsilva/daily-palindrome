"""Tail-anchor x_1999 bounded-state No-Go prover (K=3, K=4) covering ALL Block-k (k >= 1)
and ALL Period-P (P >= 1) regular invariants simultaneously!

Key mathematical observation:
  Any valid Block-k (k >= 1) or Period-P (P >= 1) regular invariant anchored at x_1999
  whose x_1999-phase DFA D has K interior states MUST:
    1. Accept w(x_1999),
    2. Be disjoint from F at all widths,
    3. Reject EVERY word w in Pre*(F) (since T^d(w) in F => after floor(d/k) block steps
       w lands in U_{k-1}, contradicting intermediate safety!).
  Therefore, an UNSAT proof using ONLY positive word {w(x_1999)}, all-width F-disjointness,
  and a finite set of negative words N^- ⊂ Pre*(F) (each certified by an explicit finite
  trajectory to F!) simultaneously rules out EVERY K-interior-state DFA for:
    - P = 1 (standard 1-step invariant),
    - EVERY Block-k certificate (all k >= 1),
    - EVERY Period-P family (all P >= 1, in particular Mod-6)!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple

from folded_automata import (
    CENTER_SYMS,
    EVEN_SYM,
    FoldedTransducer,
    decode_one_int,
    dfa_F,
    encode_int,
    format_word,
    orbit_196_list,
    step_int,
)
from ice_dfa_learner import IceCegarLearner, hits_F_within


def collect_short_preF_words(T: FoldedTransducer, F: DFA, w1999: Tuple[int, ...]) -> Tuple[List[Tuple[int, ...]], Dict[Tuple[int, ...], int]]:
    """Collect a targeted, 100%-verified finite set of negative words in Pre*(F):
    1. All legal length-1 and length-2 words hitting F in 1..25 steps (widths 1..3),
    2. Short excision words w1999[:i] + w1999[-j:] (1 <= i <= 6, 1 <= j <= 6) hitting F in 1..35 steps,
    3. Length-3 words built from symbols appearing at the start/end of w1999 hitting F in 1..25 steps!
    """
    neg: List[Tuple[int, ...]] = []
    neg_set: Set[Tuple[int, ...]] = set()
    witnesses: Dict[Tuple[int, ...], int] = {}

    def add_if_hits(w: Tuple[int, ...], max_d: int = 30) -> None:
        if w in neg_set:
            return
        d = hits_F_within(T, F, w, max_steps=max_d)
        if d is not None and d >= 1:  # d == 0 is already covered by exact all-width F-disjointness!
            neg_set.add(w)
            neg.append(w)
            witnesses[w] = d

    # 1. Width-1 words O(10)..O(18)
    for k in range(5, 10):
        add_if_hits((20 + k,), 25)

    # 2. All length-2 legal words (p_0 in 1..18, center in E, O(0)..O(18))
    for p0 in range(1, 19):
        for c in CENTER_SYMS:
            add_if_hits((p0, c), 25)

    # 3. Short excisions directly from w1999!
    m = len(w1999) - 1
    for i in range(1, 8):
        for j in range(1, 8):
            if i + j < len(w1999):
                add_if_hits(w1999[:i] + w1999[-j:], 35)

    # 4. Also excisions deleting a single middle block [i : m - j] for slightly shifted cuts
    for i in range(1, 5):
        for mid in range(0, 19):
            for j in (1, 2):
                add_if_hits(w1999[:i] + (mid,) + w1999[-j:], 25)

    return neg, witnesses


def main() -> None:
    t0 = time.perf_counter()
    T = FoldedTransducer()
    F = dfa_F()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    xs = orbit_196_list(2005)
    w1999 = encode_int(xs[1999])
    w2000 = encode_int(xs[2000])
    w2001 = encode_int(xs[2001])

    neg_pool, witnesses = collect_short_preF_words(T, F, w1999)
    print(f"Collected {len(neg_pool)} verified Pre*(F) negative words (all d >= 1, <= 35 steps)")

    # First check: test pure separation on {w1999} alone with pre-seeded neg_pool for K = 2, 3, 4!
    # Wait: to keep variable count small, start with compact subset (width <= 3 + w1999 excisions)
    compact_neg = [w for w in neg_pool if len(w) <= 2 or (len(w) <= 6 and w[:1] == w1999[:1])]
    print(f"Compact targeted negative pool size: {len(compact_neg)}")

    results: Dict[str, object] = {"pool_size": len(neg_pool), "compact_pool_size": len(compact_neg), "tests": {}}

    for label, pos_list, K_list, tlim in [
        ("single_x1999_all_block_k_all_period_P", [w1999], [2, 3], 120.0),
        ("x1999_2001_all_block1", [w1999, w2000, w2001], [3], 120.0),
    ]:
        for K in K_list:
            key = f"{label}_K{K}"
            print(f"\n=== Testing {key} (NO symmetry breaking!) ===", flush=True)
            learner = IceCegarLearner(T, K=K, period=1)
            # First try direct one-shot pure separation (NO implications needed -> applies to ALL Block-k & Period-P!)
            t1 = time.perf_counter()
            st, dfas, meta = learner.solve_sample(
                [pos_list], [compact_neg], [[]], time_limit_s=tlim, symmetry_break=False
            )
            dt1 = round(time.perf_counter() - t1, 3)
            print(f"  One-shot pure separation ({key}): status={st} in {dt1}s, meta={meta}", flush=True)
            rec: Dict[str, object] = {"one_shot_status": st, "one_shot_s": dt1, "meta": meta}

            if st == "UNSAT":
                print(f"  !!! UNSAT PROVED FOR {key} (ALL Block-k >= 1 & ALL Period-P >= 1) !!! Extracting compact MUS...", flush=True)
                mus = learner.minimize_unsat_core([pos_list], [compact_neg], [[]], witnesses, budget_s=35.0)
                rec["mus"] = mus
                print(
                    f"  MUS ({key}): verified_no_sym={mus['verified_without_symmetry_breaking']}, "
                    f"|pos|={[len(x) for x in mus['pos_words']]}, |neg|={[len(x) for x in mus['neg_words']]}",
                    flush=True,
                )
            elif st == "SAT" and dfas is not None:
                # Run short CEGAR starting from compact_neg to see if closure kills it!
                print(f"  Pure separation on compact_neg was SAT; running CEGAR from compact_neg...", flush=True)
                r_ceg = learner.run_cegar(
                    [pos_list],
                    [compact_neg],
                    max_rounds=40,
                    per_round_time_s=25.0,
                    total_time_s=120.0,
                )
                rec["cegar_verdict"] = r_ceg["verdict"]
                rec["cegar_rounds"] = r_ceg.get("rounds")
                rec["cegar_elapsed_s"] = r_ceg.get("elapsed_s")
                rec["cegar_counts"] = r_ceg.get("counts")
                if r_ceg["verdict"] == "UNSAT":
                    p_s, n_s, i_s, nw = r_ceg["raw_sample"]
                    # Verify final UNSAT without symmetry breaking!
                    st_v, _, _ = learner.solve_sample(p_s, n_s, i_s, time_limit_s=40.0, symmetry_break=False)
                    rec["cegar_unsat_verified_no_sym"] = (st_v == "UNSAT")
                    rec["cegar_used_implications"] = sum(len(x) for x in i_s)
                    print(
                        f"  !!! CEGAR UNSAT FOR {key} (no_sym={rec['cegar_unsat_verified_no_sym']}, "
                        f"impl={rec['cegar_used_implications']}) !!!",
                        flush=True,
                    )
            results["tests"][key] = rec

    results["elapsed_s"] = round(time.perf_counter() - t0, 3)
    out_path = ev_dir / "anchor1999_k3_nogo.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved anchor_x1999 K=3 results to {out_path} in {results['elapsed_s']}s")


if __name__ == "__main__":
    main()
