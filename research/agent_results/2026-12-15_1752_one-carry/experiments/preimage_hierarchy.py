"""Section 2.1: Exact preimage hierarchy T^{-k}(F), forward reachability T^d(W),
live SCC analysis, step-2609 reordered row diagnostic, and closure-failure tracing."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Dict, List

from folded_automata import (
    DFA,
    FoldedTransducer,
    check_closure_exact,
    decode_one_int,
    dfa_F,
    dfa_Special,
    dfa_W,
    dfa_mod9,
    dfa_odd_div11,
    encode_int,
    format_word,
    forward_image_dfa,
    orbit_196_list,
    preimage_dfa,
    step_int,
    word_width,
)

REPO_ROOT = Path(__file__).resolve().parents[4]
CONTINUUM_ROOT = REPO_ROOT


def load_2609_control() -> Dict[str, object]:
    """Build actual x_2609 and permuted control z_2609 using research/permutation_2609.json."""
    order = json.loads((CONTINUUM_ROOT / "research" / "permutation_2609.json").read_text(encoding="utf-8"))
    x = 196
    for _ in range(2609):
        x = step_int(x)
    digits = list(str(x)[::-1])
    out = digits.copy()
    for i, j in enumerate(order):
        out[i], out[~i] = digits[j], digits[~j]
    z = int("".join(out[::-1]))
    assert len(str(x)) == len(str(z)) == 1098
    return {"x2609": x, "z2609": z}


def trace_int_until_F(n: int, max_steps: int = 30) -> Dict[str, object]:
    F = dfa_F()
    S = dfa_Special()
    cur = n
    first_F = None
    first_S = None
    for k in range(max_steps + 1):
        w = encode_int(cur)
        if first_F is None and F.accepts(w):
            first_F = k
        if first_S is None and S.accepts(w):
            first_S = k
        if first_F is not None:
            break
        cur = step_int(cur)
    return {"seed": n, "first_F_step": first_F, "first_Special_step": first_S}


def main() -> None:
    t_start = time.perf_counter()
    T = FoldedTransducer()
    W = dfa_W()
    F = dfa_F()
    S = dfa_Special()
    D11 = dfa_odd_div11()

    print("=== 1. Exact Preimage Hierarchy B_k = T^{-k}(F) ===")
    preimage_records: List[Dict[str, object]] = []
    B_list: List[DFA] = [F]
    U_list: List[DFA] = [F]

    # Save exact minimal DFAs for small layers so downstream learners can reuse them!
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    # Record k = 0
    w0 = F.shortest_word()
    rec0 = {
        "k": 0,
        "B_k_states": F.num_states,
        "U_k_states": F.num_states,
        "new_states": F.num_states,
        "B_k_sccs": F.live_sccs(),
        "shortest_new_word": format_word(w0) if w0 else None,
        "shortest_new_width": word_width(w0) if w0 else None,
        "shortest_new_int": decode_one_int(w0) if w0 else None,
        "elapsed_s": round(time.perf_counter() - t_start, 3),
    }
    preimage_records.append(rec0)
    print(f"k=0: |B_0|={F.num_states}, |U_0|={F.num_states}, SCC={rec0['B_k_sccs']}, shortest={rec0['shortest_new_word']}")

    max_k = 5
    for k in range(1, max_k + 1):
        tk = time.perf_counter()
        try:
            Bk = preimage_dfa(T, B_list[-1], max_subset_states=150000, timeout_s=90.0)
        except (MemoryError, TimeoutError) as e:
            print(f"k={k}: B_k hit cap/timeout: {e}")
            preimage_records.append({"k": k, "status": "resource_cap", "error": str(e)})
            break
        dt_b = time.perf_counter() - tk
        print(f"k={k}: computed B_{k} minimal DFA with {Bk.num_states} states in {dt_b:.2f}s", flush=True)

        # If Bk is very large (> 8000 states), skip full product U_k = U_{k-1} union B_k to avoid O(|U|*|B|) blowup,
        # but still record exact |B_k|, SCCs, shortest word, and orbit/control membership!
        if Bk.num_states > 8000:
            w_bk = Bk.shortest_word()
            scc_info = Bk.live_sccs()
            rec = {
                "k": k,
                "B_k_states": Bk.num_states,
                "U_k_states": None,
                "new_states": None,
                "note": "Skipped U_k = U_{k-1} union B_k product (|B_k| > 8000); exact B_k minimal DFA verified.",
                "B_k_sccs": scc_info,
                "B_k_empty": Bk.is_empty(),
                "shortest_Bk_word": format_word(w_bk) if w_bk else None,
                "compute_s": round(time.perf_counter() - tk, 3),
            }
            preimage_records.append(rec)
            B_list.append(Bk)
            print(
                f"  B_{k} exact minimal DFA={Bk.num_states} st, SCC top={scc_info['top_scc_sizes'][:5]}, "
                f"shortest={rec['shortest_Bk_word']}. Stopping deeper preimages.",
                flush=True,
            )
            break

        # Compute U_k = U_{k-1} union B_k and New_k = B_k \ U_{k-1}
        try:
            Uk = U_list[-1].union(Bk)
            New_k = Bk.difference(U_list[-1])
        except MemoryError as e:
            print(f"k={k}: union/diff exceeded memory: {e}")
            break

        w_new = New_k.shortest_word()
        n_new = decode_one_int(w_new) if w_new is not None else None
        trace_info = trace_int_until_F(n_new, max_steps=k + 2) if n_new is not None else None
        if trace_info is not None:
            assert trace_info["first_F_step"] == k, f"Expected first F at {k}, got {trace_info}"

        # Also check shortest word in B_k itself (may already be in U_{k-1})
        w_bk = Bk.shortest_word()

        # Check shortest word in B_k ∩ D11 (relevant to 196 for t >= 3)
        Bk_d11 = Bk.intersect(D11)
        w_bk_d11 = Bk_d11.shortest_word()

        # Check Special intersection
        sp_in_new = not New_k.intersect(S).is_empty()

        scc_info = Bk.live_sccs()
        rec = {
            "k": k,
            "B_k_states": Bk.num_states,
            "U_k_states": Uk.num_states,
            "new_states": New_k.num_states,
            "B_k_sccs": scc_info,
            "U_k_sccs": Uk.live_sccs(),
            "B_k_empty": Bk.is_empty(),
            "New_k_empty": New_k.is_empty(),
            "contains_Special_in_New_k": sp_in_new,
            "shortest_Bk_word": format_word(w_bk) if w_bk else None,
            "shortest_new_word": format_word(w_new) if w_new else None,
            "shortest_new_width": word_width(w_new) if w_new else None,
            "shortest_new_int": n_new,
            "shortest_new_trace": trace_info,
            "shortest_Bk_div11_word": format_word(w_bk_d11) if w_bk_d11 else None,
            "compute_s": round(time.perf_counter() - tk, 3),
        }
        preimage_records.append(rec)
        B_list.append(Bk)
        U_list.append(Uk)

        print(
            f"  |U_{k}|={Uk.num_states}, |New_{k}|={New_k.num_states}, "
            f"B_{k} SCC={scc_info['top_scc_sizes'][:5]}, "
            f"shortest_new={rec['shortest_new_word']} (int={n_new}, first_Special={trace_info['first_Special_step'] if trace_info else None})",
            flush=True,
        )

        # Save small DFAs (<= 6000 states) for reuse
        if Bk.num_states <= 6000:
            (ev_dir / f"dfa_B{k}.json").write_text(json.dumps(Bk.export_dict()), encoding="utf-8")
        if Uk.num_states <= 8000:
            (ev_dir / f"dfa_U{k}.json").write_text(json.dumps(Uk.export_dict()), encoding="utf-8")

        # Stop if state size already huge so next step won't blow RAM
        if Bk.num_states > 8000:
            print(f"Stopping preimage iteration at k={k} (|B_{k}|={Bk.num_states} > 8000).")
            break

    print("\n=== 2. Exact Forward Reachability R_d = T^d(W) ===")
    fwd_records: List[Dict[str, object]] = []
    R_list: List[DFA] = [W]
    for d in range(1, 5):
        td = time.perf_counter()
        try:
            Rd = forward_image_dfa(T, R_list[-1], max_subset_states=150000, timeout_s=90.0)
        except (MemoryError, TimeoutError) as e:
            print(f"d={d}: R_d hit cap/timeout: {e}")
            fwd_records.append({"d": d, "status": "resource_cap", "error": str(e)})
            break
        dt_d = time.perf_counter() - td
        # Check intersection with F and B_1 (if computed)
        rd_cap_F = Rd.intersect(F)
        w_rd_F = rd_cap_F.shortest_word()
        rec_r = {
            "d": d,
            "R_d_states": Rd.num_states,
            "R_d_sccs": Rd.live_sccs(),
            "R_d_cap_F_states": rd_cap_F.num_states,
            "R_d_cap_F_shortest": format_word(w_rd_F) if w_rd_F else None,
            "R_d_cap_F_shortest_int": decode_one_int(w_rd_F) if w_rd_F else None,
            "strict_subset_prev": Rd.is_subset_of(R_list[-1]) and not R_list[-1].is_subset_of(Rd),
            "compute_s": round(dt_d, 3),
        }
        fwd_records.append(rec_r)
        R_list.append(Rd)
        print(
            f"d={d}: |R_{d}|={Rd.num_states} (strict_sub={rec_r['strict_subset_prev']}), "
            f"|R_{d} ∩ F|={rd_cap_F.num_states}, shortest in R_{d}∩F={rec_r['R_d_cap_F_shortest']} ({dt_d:.2f}s)",
            flush=True,
        )
        if Rd.num_states <= 5000:
            (ev_dir / f"dfa_R{d}.json").write_text(json.dumps(Rd.export_dict()), encoding="utf-8")
        if Rd.num_states > 4000:
            print(f"Stopping forward image iteration at d={d} (|R_{d}|={Rd.num_states} > 4000).")
            break

    print("\n=== 3. Diagnostic: Step-2609 Reordered Control & 196 Orbit ===")
    ctrl = load_2609_control()
    x2609 = ctrl["x2609"]
    z2609 = ctrl["z2609"]
    wx = encode_int(x2609)
    wz = encode_int(z2609)

    diag_2609: Dict[str, object] = {
        "x2609_in_Bk": [Bk.accepts(wx) for Bk in B_list],
        "z2609_in_Bk": [Bk.accepts(wz) for Bk in B_list],
        "x2609_in_Rd": [Rd.accepts(wx) for Rd in R_list],
        "z2609_in_Rd": [Rd.accepts(wz) for Rd in R_list],
        "z2609_forward_50_steps_F_hits": [],
        "z2609_forward_10_steps_G": [],
    }
    # Replay z2609 forward 50 steps to see if it ever hits F (or how G behaves)
    cur_z = z2609
    for s_step in range(51):
        w_cur = encode_int(cur_z)
        if F.accepts(w_cur):
            diag_2609["z2609_forward_50_steps_F_hits"].append(s_step)
        if s_step <= 10:
            s_str = str(cur_z)
            p_full = [int(a) + int(b) for a, b in zip(s_str, reversed(s_str))]
            G_val = sum(q * (q - 9) for q in p_full)
            max_p = max(p_full)
            cnt_ge10 = sum(1 for q in p_full if q >= 10)
            diag_2609["z2609_forward_10_steps_G"].append(
                {"offset": s_step, "width": len(s_str), "G": G_val, "max_p": max_p, "carries_ge10": cnt_ge10}
            )
        cur_z = step_int(cur_z)
    print("x2609 in R_d:", diag_2609["x2609_in_Rd"])
    print("z2609 in R_d:", diag_2609["z2609_in_Rd"])
    print("z2609 in B_k:", diag_2609["z2609_in_Bk"])
    print("z2609 forward F hits in 0..50:", diag_2609["z2609_forward_50_steps_F_hits"])
    print("z2609 first 6 steps (offset, W, G, max_p, cnt>=10):", diag_2609["z2609_forward_10_steps_G"][:6])

    # Also check 196 orbit x_0..x_2612 against all computed B_k and R_d
    xs = orbit_196_list(2612)
    orbit_hits_Bk = {}
    for k, Bk in enumerate(B_list):
        hits = [t for t in range(len(xs)) if Bk.accepts(encode_int(xs[t]))]
        orbit_hits_Bk[f"B_{k}"] = hits
    orbit_misses_Rd = {}
    for d, Rd in enumerate(R_list):
        misses = [t for t in range(d, len(xs)) if not Rd.accepts(encode_int(xs[t]))]
        orbit_misses_Rd[f"R_{d}"] = misses
    assert all(len(v) == 0 for v in orbit_hits_Bk.values()), f"Unexpected 196 hit in B_k: {orbit_hits_Bk}"
    assert all(len(v) == 0 for v in orbit_misses_Rd.values()), f"Unexpected 196 miss in R_d: {orbit_misses_Rd}"
    print("PASS: 196 orbit t=0..2612 avoids all B_k and lies in all R_d (for t >= d)")

    # 4. Inspect closure failures for natural candidate languages L = (W \ U_k) ∩ R_d ∩ D11!
    print("\n=== 4. Exact Closure Failures for Candidate Safe Languages ===")
    closure_probes: List[Dict[str, object]] = []
    for k in range(len(U_list)):
        if U_list[k].num_states > 2000:
            continue
        safe_k = W.difference(U_list[k])
        chk = check_closure_exact(T, safe_k, safe_k)
        rec_c = {
            "name": f"W \\ U_{k}",
            "states": safe_k.num_states,
            "closed": chk["closed"],
            "reachable_product_states": chk["reachable_product_states"],
            "cex_in": format_word(chk["counterexample_in"]) if chk["counterexample_in"] else None,
            "cex_out": format_word(chk["counterexample_out"]) if chk["counterexample_out"] else None,
            "cex_width": word_width(chk["counterexample_in"]) if chk["counterexample_in"] else None,
            "cex_int": decode_one_int(chk["counterexample_in"]) if chk["counterexample_in"] else None,
        }
        closure_probes.append(rec_c)
        print(f"  {rec_c['name']} ({rec_c['states']} st): closed={rec_c['closed']}, shortest cex={rec_c['cex_in']} -> {rec_c['cex_out']}")

        # Also intersect with R_1 (has predecessor) and D11 (odd div 11)
        if len(R_list) > 1 and R_list[1].num_states <= 500:
            cand = safe_k.intersect(R_list[1]).intersect(D11)
            if cand.num_states <= 4000:
                chk2 = check_closure_exact(T, cand, cand)
                rec_c2 = {
                    "name": f"(W \\ U_{k}) ∩ R_1 ∩ D11",
                    "states": cand.num_states,
                    "closed": chk2["closed"],
                    "reachable_product_states": chk2["reachable_product_states"],
                    "cex_in": format_word(chk2["counterexample_in"]) if chk2["counterexample_in"] else None,
                    "cex_out": format_word(chk2["counterexample_out"]) if chk2["counterexample_out"] else None,
                    "cex_width": word_width(chk2["counterexample_in"]) if chk2["counterexample_in"] else None,
                    "cex_int": decode_one_int(chk2["counterexample_in"]) if chk2["counterexample_in"] else None,
                }
                closure_probes.append(rec_c2)
                print(f"  {rec_c2['name']} ({rec_c2['states']} st): closed={rec_c2['closed']}, shortest cex={rec_c2['cex_in']} -> {rec_c2['cex_out']}")

    out = {
        "preimage_hierarchy": preimage_records,
        "forward_reachability": fwd_records,
        "diagnostic_2609": diag_2609,
        "orbit_196_verified_through": 2612,
        "closure_probes": closure_probes,
        "total_elapsed_s": round(time.perf_counter() - t_start, 3),
    }
    out_path = ev_dir / "preimage_hierarchy.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved full results to {out_path} in {out['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
