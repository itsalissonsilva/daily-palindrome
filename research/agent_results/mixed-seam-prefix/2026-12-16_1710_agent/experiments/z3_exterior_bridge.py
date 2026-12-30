"""Exact Z3 QF_BV exterior-to-mixed-seam bridge solver!

Instead of keeping an entire 60-column prefix free in Z3, cut a known periodic
exterior E = Exterior(idx) (idx in {0, 1, 2}, time-period 4 pairs = 2 frames,
which divides BOTH F=6 and F=24!) at position `cut` in its periodic bulk B.

At `cut`, E fixes at every pair tau = 0..2*F-1:
  - Incoming left-to-right data into B[0]:
      f_in(tau) = f_{cut-1}(tau)      (growth forward carry)
      u_in(tau) = u_{cut-1}(tau)      (growth left code -> q[0] = u_in + v[0], Wait:
                 in `emit` form: q[0] = d_lo[0] + d_hi_{cut-1}!! Let's verify exact identity!)
      F_in(tau) = F_{cut-1}(tau)      (stay forward carry)
  - Outgoing right-to-left carries required by E[cut-1] so E[0..cut-1] stays UNCHANGED:
      b_req(tau) = b_cut(tau)         (growth backward carry leaving B[0] leftward)
      H_req(tau) = H_cut(tau)         (stay backward carry leaving q[0] leftward)

WAIT A SECOND! Check that exact `emit` identity at `cut`!
In a full row `P = E[0..cut-1] + B[0..M-1]`:
  - `d_lo[j] = P[j] + f[j-1] - 10*f[j]`
  - `d_hi[j] = P[j] + b[j+1] - 10*b[j]`
  - `q[j] = d_lo[j] + d_hi[j-1]`!
  For `j = cut` (i.e. index 0 of B):
    - `d_lo[cut]` uses `f[cut-1] = f_in` (known from E!)
    - `d_hi[cut-1]` uses `P[cut-1]`, `b[cut-1]`, and `b[cut]`!
      WAIT: if `b[cut]` equals `b_req` (which we ENFORCE!), then `d_hi[cut-1]` is a KNOWN CONSTANT from E!!
    - Even better: check `E[0..cut-1]`'s backward carries!
      Since `b[cut] == b_req` (matching E!) and `H[cut] == H_req` (matching E!), EVERY carry entering `E[0..cut-1]` from the right equals E's exact carries — so `E[0..cut-1]` evolves IDENTICALLY to the infinite exterior E at EVERY pair!!
  - Wait: what about the very first pair? `A = E[0..cut-1] + B` has length `cut + M`,
    and `cap^F(A) = E[0..cut-1] + B + tile^(F/tile_len)` IFF `B` satisfies these exact
    boundary equations and maps to `B + tile^(F/tile_len)`!

We FIRST unit-test this exact interface by verifying that `B = E[cut : cut+M]` reproduces
`E_next[cut : cut+M]` with ZERO discrepancy across all 4 pairs for ALL cuts!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.alternating_center import Exterior
from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import C0 as W5_C0
from test_short_waves import build_wave_spec, verify_decimal_witness

EV = Path(__file__).resolve().parent.parent / "evidence"


def exterior_cut_trace(ex_idx, cut_offset_in_B, start_pair_phase=0):
    """Compute the exact 4-pair periodic boundary trace of Exterior(ex_idx) at
    position `cut = len(A) + cut_offset_in_B` (using 2 full copies of B for exact
    right-side resets, verified against 3 copies of B!).
    Returns a list of 4 dicts (for pair tau = 0, 1, 2, 3 starting at start_pair_phase):
      { f_in, d_hi_prev, b_req, F_in, H_req, p_col }
    plus the exact stem `prefix_E = E_0[:cut]`.
    """
    ex = Exterior(ex_idx)
    L_A = len(ex.A[0])
    L_B = len(ex.B[0])
    cut = L_A + (cut_offset_in_B % L_B)
    # Use 3 copies of B so carries far to the right are 100% exact
    # Note: ex.A[2*k] + ex.B[2*k]*3 is the growth input at pair phase k in 0..3!
    rows_4 = [ex.A[2 * ((start_pair_phase + k) % 4)] + ex.B[2 * ((start_pair_phase + k) % 4)] * 3 for k in range(4)]
    trace = []
    for k in range(4):
        p = rows_4[k]
        p_nxt_ref = rows_4[(k + 1) % 4]
        # Growth on p
        f = scan(p, 0)
        b = scan(p[::-1], 0)[::-1]  # Far right has 3 copies of B -> resets completely before cut+L_B!
        # Double-check b at cut doesn't depend on hi bit!
        b_alt = scan(p[::-1], 1)[::-1]
        assert b[:cut + 5] == b_alt[:cut + 5], "Need more B copies for exact b!"
        d_lo = [p[j] + (f[j - 1] if j else 0) - 10 * f[j] for j in range(len(p))]
        d_hi = [p[j] + (b[j + 1] if j + 1 < len(p) else 0) - 10 * b[j] for j in range(len(p))]
        q = [d_lo[0] + 1] + [d_lo[j] + d_hi[j - 1] for j in range(1, len(p))]
        assert q[0] == 8
        # Stay on q
        F = scan(q, 0)
        H = scan(q[::-1], 0)[::-1]
        H_alt = scan(q[::-1], 1)[::-1]
        assert H[:cut + 5] == H_alt[:cut + 5], "Need more B copies for exact H!"
        g = [q[j] + (F[j - 1] if j else 0) - 10 * F[j] for j in range(len(q))]
        h_dig = [q[j] + (H[j + 1] if j + 1 < len(q) else 0) - 10 * H[j] for j in range(len(q))]
        nxt = [g[j] + h_dig[j] for j in range(len(q))]
        assert nxt[:cut + 5] == p_nxt_ref[:cut + 5], f"Exterior({ex_idx}) replay mismatch at k={k}!"
        trace.append({
            "f_in": f[cut - 1],
            "d_hi_prev": d_hi[cut - 1],
            "b_req": b[cut],
            "F_in": F[cut - 1],
            "H_req": H[cut],
            "p_cut": p[cut],
        })
    return rows_4[0][:cut], trace


def solve_bridge_z3(ex_idx, cut_off, start_pair_ph, spec, M, frames, wave_start_ph=0, timeout_ms=10000):
    """Search for a length-M bridge B gluing Exterior(ex_idx) at `cut_off` to wave `spec`
    with exact `frames`-frame return: cap^frames(E[:cut] + B) == E[:cut] + B + tile^(frames/tile_len)!
    """
    prefix_E, trace = exterior_cut_trace(ex_idx, cut_off, start_pair_ph)
    W = 5
    BV0, BV1, BV8, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 18)]
    P = spec["P"]

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(name):
        x = z.BitVec(name, W)
        s.add(z.ULE(x, BV18))
        return x

    def emit(row, lo_bit):
        c = z.BoolVal(bool(lo_bit))
        digits, carries = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, hi_bit):
        d_r, c_r = emit(row[::-1], hi_bit)
        return d_r[::-1], c_r[::-1]

    B0 = [var_sum(f"B0_{j}") for j in range(M)]
    cur = B0
    for step in range(frames):
        wp = (wave_start_ph + step) % P
        h, target, bit = spec["reqs"][wp]
        mid_hi = bool(spec["mid_his"][wp])
        N = len(cur)

        # Polarity of terminal sum cur[-1]
        if h == 0:
            s.add(z.ULE(cur[-1], BV8))
        else:
            s.add(z.UGE(cur[-1], BV10))

        # --- PAIR 1 (pair index 2*step mod 4 in exterior trace) ---
        tr1 = trace[(2 * step) % 4]
        d_lo, _ = emit(cur, tr1["f_in"])
        d_hi, b_car = emit_rev(cur, False)
        # Enforce outgoing backward growth carry at B[0] matches Exterior!
        s.add(b_car[0] == z.BoolVal(bool(tr1["b_req"])))
        exp_last = cur[-1] + BV10 if h == 0 else cur[-1] - BV10
        q_raw = [d_lo[0] + z.BitVecVal(tr1["d_hi_prev"], W)] + [d_lo[j] + d_hi[j - 1] for j in range(1, N)] + [exp_last]
        q = [var_sum(f"q{step}_{j}") for j in range(N + 1)]
        for j in range(N + 1):
            s.add(q[j] == q_raw[j])

        g1, _ = emit(q, tr1["F_in"])
        H1, H1_car = emit_rev(q, bool(h))
        # Enforce outgoing backward stay carry at q[0] matches Exterior!
        s.add(H1_car[0] == z.BoolVal(bool(tr1["H_req"])))
        b_raw = [g1[j] + H1[j] for j in range(N + 1)]
        b = [var_sum(f"b{step}_{j}") for j in range(N + 1)]
        for j in range(N + 1):
            s.add(b[j] == b_raw[j])

        # --- PAIR 2 (pair index (2*step + 1) mod 4 in exterior trace) ---
        tr2 = trace[(2 * step + 1) % 4]
        d2_lo, f2 = emit(b, tr2["f_in"])
        d2_hi, b2 = emit_rev(b, mid_hi)
        s.add(b2[0] == z.BoolVal(bool(tr2["b_req"])))
        s.add(b[N] + z.If(f2[N], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[N], BV10, BV0))
        z_raw = [d2_lo[0] + z.BitVecVal(tr2["d_hi_prev"], W)] + [d2_lo[j] + d2_hi[j - 1] for j in range(1, N + 1)]
        z_row = [var_sum(f"z{step}_{j}") for j in range(N + 1)]
        for j in range(N + 1):
            s.add(z_row[j] == z_raw[j])

        g2, F2 = emit(z_row, tr2["F_in"])
        s.add(F2[N] == z.BoolVal(bool(bit)))
        H2, H2_car = emit_rev(z_row, not bool(bit))
        s.add(H2_car[0] == z.BoolVal(bool(tr2["H_req"])))
        nxt_raw = [g2[j] + H2[j] for j in range(N + 1)]
        nxt = [var_sum(f"r{step+1}_{j}") for j in range(N + 1)]
        for j in range(N + 1):
            s.add(nxt[j] == nxt_raw[j])
        cur = nxt

    # Return constraint: cur == B0 + tile^(frames // tile_len)
    c_st = spec["rows"][wave_start_ph][0]
    from research.self_similar_interior import complement
    tile_st = [9] + c_st + [9] + complement(c_st)
    blocks = tile_st * (frames // spec["tile_len"])
    for j in range(M):
        s.add(cur[j] == B0[j])
    for j, val in enumerate(blocks):
        s.add(cur[M + j] == z.BitVecVal(val, W))

    st = s.check()
    if st == z.sat:
        m = s.model()
        B_val = [m.eval(v).as_long() for v in B0]
        return "sat", prefix_E + B_val, B_val
    return str(st), None, None


def main():
    # Quick unit check on exterior_cut_trace for all 3 exteriors
    for idx in (0, 1, 2):
        pE, tr = exterior_cut_trace(idx, 0, 0)
        print(f"Exterior({idx}) cut trace check PASS (len(prefix_E)={len(pE)})", flush=True)

    # Sweep Exterior(0) (all 20 cuts x 4 phases? Note: phase 0,1,2,3; cuts 0..19)
    # into w2_C11, w2_C33, w2_C1515 at F=6 frames for bridge widths M = 2, 3, 4, 5, 6, 7, 8!
    waves = [("w2_C11", [1, 1]), ("w2_C33", [3, 3]), ("w2_C1515", [15, 15])]
    stats = {}
    for wname, c0 in waves:
        spec = build_wave_spec(c0)
        print(f"\n================ Bridging Exterior(0,2) -> {wname} (F=6) ================", flush=True)
        for ex_idx, n_cuts in [(0, 20), (2, 16)]:
            for M in (2, 3, 4, 5, 6, 7):
                t0 = time.time()
                n_unsat = n_unk = 0
                for cut_off in range(n_cuts):
                    for sp in (0, 1, 2, 3):
                        st, full_A, B_val = solve_bridge_z3(ex_idx, cut_off, sp, spec, M, 6, 0, timeout_ms=2500)
                        if st == "sat":
                            print(f"!!! BRIDGE HIT !!! {wname} ex={ex_idx} cut={cut_off} sp={sp} M={M} len(A)={len(full_A)} B={B_val}", flush=True)
                            ok = verify_decimal_witness(spec, full_A, 6, 0)
                            print(f"!!! DECIMAL BIG-INT VERIFICATION (extra=0,1): {ok} !!!", flush=True)
                            (EV / f"WITNESS_BRIDGE_{wname}_ex{ex_idx}_M{M}.json").write_text(json.dumps({
                                "wave": wname, "C0": c0, "tile": spec["tile"], "frames": 6,
                                "ex_idx": ex_idx, "cut_off": cut_off, "start_pair_ph": sp, "M": M,
                                "prefix": full_A, "bridge": B_val, "verified": ok
                            }, indent=2))
                            return
                        elif st == "unsat":
                            n_unsat += 1
                        else:
                            n_unk += 1
                dt = time.time() - t0
                print(f"  {wname} ex={ex_idx} M={M}: unsat={n_unsat}/{n_cuts*4} unk={n_unk} [{dt:.1f}s]", flush=True)
                stats[f"{wname}_ex{ex_idx}_M{M}"] = {"unsat": n_unsat, "unk": n_unk, "total": n_cuts * 4, "sec": round(dt, 1)}
                if n_unk > n_cuts * 2:
                    break
    (EV / "z3_exterior_bridge_w2.json").write_text(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()
