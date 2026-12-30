"""Exhaustive verification suite for the exact folded-word transducer and DFA safety checker."""

from __future__ import annotations

import json
from pathlib import Path
import time

from folded_automata import (
    DFA,
    FoldedTransducer,
    check_closure_exact,
    decode_one_int,
    dfa_F,
    dfa_Special,
    dfa_W,
    dfa_empty,
    dfa_mod9,
    dfa_odd_div11,
    encode_int,
    format_word,
    forward_image_dfa,
    orbit_196_list,
    preimage_dfa,
    step_int,
    verify_three_checks,
)


def main() -> None:
    t0 = time.perf_counter()
    T = FoldedTransducer()
    stats = T.stats()
    print("Transducer stats:", stats)

    # 1. Exhaustive exactness & uniqueness check for ALL integers 1..50,000
    for n in range(1, 50001):
        w = encode_int(n)
        outs = T.apply_all_paths(w)
        if len(outs) != 1:
            raise AssertionError(f"Uniqueness failure at n={n}: got {len(outs)} paths")
        expected = encode_int(step_int(n))
        if outs[0] != expected:
            raise AssertionError(f"Mismatch at n={n}: got {format_word(outs[0])}, expected {format_word(expected)}")
    print("PASS: Exact + unique path on all integers n = 1..50,000 (widths 1..5)")

    # 2. Edge cases: trailing zeros, long runs of 9, both growth parities, Special rows
    edge_cases = [
        1, 4, 5, 9, 10, 19, 29, 54, 55, 89, 98, 99, 100, 120, 196, 295, 999, 1000,
        1020, 10200, 9999, 19999, 99000, 99999, 100000, 1000000, 999999, 9999999,
        199999999999, 99999999999999, 50000000000005, 59999999999995,
        # Special rows (all sums in {0, 11})
        29, 209, 299, 2009, 2099, 2909, 2999, 500006, 560056, 5060506,
        # Delayed hits
        1587699791700303500000,
        # Leading/trailing zero combinations
        10000000000000000000010,
        90000000000000000000009,
        90000000000000000000000,
    ]
    for n in edge_cases:
        w = encode_int(n)
        outs = T.apply_all_paths(w)
        assert len(outs) == 1, f"Non-unique at edge case {n}: {len(outs)}"
        assert outs[0] == encode_int(step_int(n)), f"Mismatch at edge case {n}"
    print(f"PASS: Exact + unique path on all {len(edge_cases)} stress edge cases")

    # 3. Actual 196 orbit x_0 .. x_2612
    xs = orbit_196_list(2612)
    for t in range(2612):
        w = encode_int(xs[t])
        outs = T.apply_all_paths(w)
        assert len(outs) == 1, f"Non-unique on 196 orbit at t={t}"
        assert outs[0] == encode_int(xs[t + 1]), f"Mismatch on 196 orbit at t={t}"
    print(f"PASS: Exact + unique path on 196 orbit t = 0..2611 (up to width {len(str(xs[2612]))})")

    # 4. Verify built-in DFAs and exact all-width theorems via product reachability!
    W = dfa_W()
    F = dfa_F()
    S = dfa_Special()
    print(f"Minimal DFA sizes: W={W.num_states}, F={F.num_states}, Special={S.num_states}")

    # Check T(Special) ⊆ F at ALL widths simultaneously!
    sp_to_F = check_closure_exact(T, S, F)
    assert sp_to_F["closed"], f"T(Special) ⊆ F failed: {sp_to_F}"
    print(f"PASS (ALL WIDTHS): T(Special) ⊆ F verified ({sp_to_F['reachable_product_states']} reachable product states)")

    # Check T(W) ⊆ W at ALL widths simultaneously!
    w_closed = check_closure_exact(T, W, W)
    assert w_closed["closed"], f"T(W) ⊆ W failed: {w_closed}"
    print(f"PASS (ALL WIDTHS): T(W) ⊆ W verified ({w_closed['reachable_product_states']} reachable product states)")

    # Check mod-9 doubling law: T(M_r) ⊆ M_{2r mod 9} at ALL widths!
    mod9_dfas = [dfa_mod9(r) for r in range(9)]
    for r in range(9):
        res = check_closure_exact(T, mod9_dfas[r], mod9_dfas[(2 * r) % 9])
        assert res["closed"], f"mod9 doubling failed at r={r}: {res}"
    print("PASS (ALL WIDTHS): T(n ≡ r mod 9) ⊆ (T(n) ≡ 2r mod 9) verified for all r=0..8")

    # Check odd-div-11 invariant: T(odd_div11) ⊆ odd_div11 at ALL widths!
    d11 = dfa_odd_div11()
    res11 = check_closure_exact(T, d11, d11)
    assert res11["closed"], f"odd_div11 closure failed: {res11}"
    # Check x_t in odd_div11 for all t >= 3 (through 2612)
    assert all(d11.accepts(encode_int(xs[t])) for t in range(3, 2613))
    print(f"PASS (ALL WIDTHS): T(odd_div11) ⊆ odd_div11 verified (DFA={d11.num_states}, prod={res11['reachable_product_states']})")

    # 5. Three-check verification sanity tests
    x1999 = xs[1999]
    not_F = W.difference(F)
    chk_notF = verify_three_checks(T, not_F, x1999, "x_1999")
    print("Baseline L = W \\ F:", {k: v for k, v in chk_notF.items() if not k.endswith("_raw")})
    assert chk_notF["check1_anchor_in_L"] is True
    assert chk_notF["check2_disjoint_F"] is True
    assert chk_notF["check3_closed_under_T"] is False
    # Verify returned shortest counterexample genuinely maps into F!
    cex_in = chk_notF["check3_cex_in_raw"]
    cex_out = chk_notF["check3_cex_out_raw"]
    assert not F.accepts(cex_in) and F.accepts(cex_out)
    cex_n = decode_one_int(cex_in)
    assert encode_int(cex_n) == cex_in
    assert encode_int(step_int(cex_n)) == cex_out
    print(f"  Verified concrete integer witness: {cex_n} -> {step_int(cex_n)} -> {step_int(step_int(cex_n))}")

    chk_W = verify_three_checks(T, W, x1999, "x_1999")
    assert chk_W["check1_anchor_in_L"] and not chk_W["check2_disjoint_F"] and chk_W["check3_closed_under_T"]

    chk_empty = verify_three_checks(T, dfa_empty(), x1999, "x_1999")
    assert not chk_empty["check1_anchor_in_L"] and chk_empty["check2_disjoint_F"] and chk_empty["check3_closed_under_T"]

    # 6. Cross-check preimage_dfa(T, F) against brute force on ALL integers 1..20,000!
    B1 = preimage_dfa(T, F)
    print(f"Exact T^-1(F) minimal DFA states: {B1.num_states}")
    for n in range(1, 20001):
        in_b1 = B1.accepts(encode_int(n))
        actual = F.accepts(encode_int(step_int(n)))
        if in_b1 != actual:
            raise AssertionError(f"T^-1(F) mismatch at n={n}: dfa={in_b1}, actual={actual}")
    print("PASS: Exact T^-1(F) matches direct integer evaluation on all n = 1..20,000")

    # Cross-check forward_image_dfa(T, Special) == subset of F
    img_S = forward_image_dfa(T, S)
    assert img_S.is_subset_of(F)
    print(f"Exact T(Special) minimal DFA states: {img_S.num_states}, subset of F: True")

    # Save verification summary to evidence/
    out_path = Path(__file__).resolve().parent.parent / "evidence" / "transducer_verification.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    summary = {
        "transducer_stats": stats,
        "exhaustive_int_range": [1, 50000],
        "edge_cases_count": len(edge_cases),
        "orbit_196_verified_steps": 2612,
        "x1999_width": len(str(x1999)),
        "x1999_mod9": x1999 % 9,
        "x1999_mod11": x1999 % 11,
        "builtin_dfa_sizes": {
            "W": W.num_states,
            "F": F.num_states,
            "Special": S.num_states,
            "T_Special": img_S.num_states,
            "T_inv_F": B1.num_states,
            "odd_div11": d11.num_states,
        },
        "all_width_checks": {
            "T_Special_subset_F": sp_to_F,
            "T_W_subset_W": w_closed,
            "T_odd_div11_subset_odd_div11": res11,
            "mod9_doubling_all_9_residues": True,
        },
        "baseline_W_minus_F": {k: v for k, v in chk_notF.items() if not k.endswith("_raw")},
        "baseline_cex_int": cex_n,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
    }
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Saved evidence to {out_path} in {summary['elapsed_seconds']}s")


if __name__ == "__main__":
    main()
