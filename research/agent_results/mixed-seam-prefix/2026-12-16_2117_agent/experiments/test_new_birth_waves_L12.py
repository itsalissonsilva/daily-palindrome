"""Test the newly discovered SEAM-BIRTH and INTERNAL-9 periodic waves from
classify_birth_waves_L6_12.cjs (especially L12_birth_P24 — period 24 pairs = 12 frames,
half the period of primary w5_I0, with genuine q=4/14 seam births!!):
  - L12_birth_P24:     [8,10,10,14,5,13, 10,8,8,4,13,5] (L=12, P=24, sum=108=0 mod 9, BIRTHS!)
  - L12_9wave_P24:     [9,5,14,12,12,15, 9,13,4,6,6,3]  (L=12, P=24, sum=108=0 mod 9)
  - L8_birth_P48_s72:  [9,16,12,16, 9,2,6,2]            (L=8,  P=48, sum=72=0 mod 9, BIRTHS!)
  - L8_birth_P16_A:    [17,0,17,8, 15,4,15,8]           (L=8,  P=16->48, sum=84->252=0 mod 9, BIRTHS!)
For each wave:
  1. Test exact 4-bit strip rigidity across spatial phases (at free = 6, 8)!
  2. Intersect ALL 1,144 physically-attached GSGSGSGS exterior states (M = 0, 1, 2, 3)!
  3. Also inspect the narrow pin=0 solitons `active=[5,7]` and `active=[6,7]` on PRIMARY w5_I0
     at free = 8, 10, 12 (checking whether those 12/48-cell narrow solitons die or extend)!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from audit_gaps_and_pin0_4bit import build_w5_exact_4bit_strip, cyclic_backward_scan
from priority2_1104_intersect import extract_all_1144_attached_states, intersect_1144_with_wave, wave_4bit_data
from research.exceptional_dynamics import scan
from research.seam_linear import cyclic_bits
from research.self_similar_interior import ring_pair

EV = Path(__file__).resolve().parent.parent / "evidence"


def test_exact_4bit_rigidity(name, tile, P_pairs, free_cols=6, j_pin=0, timeout_ms=25000):
    L = len(tile)
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(tile, P_pairs)
    W_cols = free_cols + 1
    j_test = free_cols - 1
    col_mod = [(j_pin - (free_cols - j)) % L for j in range(W_cols)]
    rn = (j_pin + 1) % L

    W = 5
    BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV18))
        return x

    def var_dig(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV9))
        return x

    def emit(row, lo_bool):
        c = lo_bool
        d_o, c_o = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d_o.append(z.If(f, sv - BV10, sv))
            c_o.append(f)
            c = f
        return d_o, c_o

    def emit_rev(row, hi_bool):
        dr, cr = emit(row[::-1], hi_bool)
        return dr[::-1], cr[::-1]

    rows = [[var_sum(f"p_{t}_{j}") for j in range(free_cols)] + [z.BitVecVal(hist[t][j_pin], W)] for t in range(P_pairs)]
    for t in range(P_pairs):
        p_r = rows[t]
        p_nxt = rows[(t + 1) % P_pairs]
        d_lo, f_out = emit(p_r, z.Bool(f"fin_{t}"))
        d_hi, _ = emit_rev(p_r, z.BoolVal(bool(b_car[t][rn])))
        s.add(f_out[-1] == z.BoolVal(bool(f_car[t][j_pin])))
        pen = var_dig(f"pen_{t}")
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        s.add(q[0] == d_lo[0] + pen)
        for j in range(1, W_cols):
            s.add(q[j] == d_lo[j] + d_hi[j - 1])
        g, F_out = emit(q, z.Bool(f"Fin_{t}"))
        h_d, _ = emit_rev(q, z.BoolVal(bool(H_car[t][rn])))
        s.add(F_out[-1] == z.BoolVal(bool(F_car[t][j_pin])))
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    # Positive control: true wave SAT!
    s.push()
    for t in range(P_pairs):
        for j in range(free_cols):
            s.add(rows[t][j] == z.BitVecVal(hist[t][col_mod[j]], W))
    assert s.check() == z.sat, f"Positive control failed for {name}"
    s.pop()

    jm = col_mod[j_test]
    s.add(z.Or(*[rows[t][j_test] != z.BitVecVal(hist[t][jm], W) for t in range(P_pairs)]))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    print(f"  4-BIT RIGID {name:16s} P={P_pairs:2d} free={free_cols} pin={j_pin:2d}: {str(st):7s} [{dt:5.2f}s]", flush=True)
    return str(st), round(dt, 2)


def inspect_pin0_narrow_solitons():
    print("\n=== BONUS: Inspecting narrow pin=0 solitons active=[5,7] and [6,7] on PRIMARY w5_I0 ===", flush=True)
    alt0 = {5: 17, 6: 1, 7: 4}
    out = {}
    for active in ([5, 7], [6, 7]):
        a_res = []
        for fr in (8, 10, 12, 14):
            s, rows, hist, cm, jt = build_w5_exact_4bit_strip(fr, 0, timeout_ms=35000)
            jm = cm[jt]
            for t in range(48):
                if t in active:
                    s.add(rows[t][jt] == z.BitVecVal(alt0[t], 5))
                else:
                    s.add(rows[t][jt] == z.BitVecVal(hist[t][jm], 5))
            t0 = time.time()
            st = s.check()
            dt = time.time() - t0
            rec = {"free": fr, "status": str(st), "sec": round(dt, 2)}
            if st == z.sat:
                m = s.model()
                rec["nz_per_col"] = [sum(1 for t in range(48) if m[rows[t][j]].as_long() != hist[t][cm[j]]) for j in range(fr)]
            print(f"  pin=0 soliton {active} free={fr:2d}: {str(st):7s} [{dt:5.2f}s] {rec.get('nz_per_col', '')}", flush=True)
            a_res.append(rec)
            if st != z.sat:
                break
        out[str(active)] = a_res
    return out


def main():
    states_list, _ = extract_all_1144_attached_states()
    waves = [
        ("L12_birth_P24",    [8, 10, 10, 14, 5, 13, 10, 8, 8, 4, 13, 5], 24),
        ("L12_9wave_P24",    [9, 5, 14, 12, 12, 15, 9, 13, 4, 6, 6, 3],  24),
        ("L8_birth_P48_s72", [9, 16, 12, 16, 9, 2, 6, 2],                48),
    ]
    out = {"waves": {}}
    for name, tile, P in waves:
        print(f"\n=== TESTING NEW BIRTH/9 WAVE: {name} (L={len(tile)}, P={P}) ===", flush=True)
        # Check exact 4-bit rigidity across half-period spatial phases (or all phases if fast!)
        L = len(tile)
        is_sc = (L % 2 == 0 and tile[:L // 2] == [18 - x for x in tile[L // 2:]])
        pins = range(L // 2) if is_sc else range(L)
        rig = []
        any_sat = False
        for jp in pins:
            st, dt = test_exact_4bit_rigidity(name, tile, P, free_cols=6, j_pin=jp, timeout_ms=20000)
            if st == "sat":
                st8, dt8 = test_exact_4bit_rigidity(name, tile, P, free_cols=8, j_pin=jp, timeout_ms=25000)
                rig.append({"pin": jp, "free6": st, "free8": st8, "sec": dt8})
                if st8 != "unsat":
                    any_sat = True
            else:
                rig.append({"pin": jp, "free6": st, "sec": dt})
                if st == "unknown":
                    any_sat = True
        bridges = None
        if any_sat:
            bridges = intersect_1144_with_wave(states_list, name, tile, P, M_list=(0, 1, 2, 3), timeout_ms=30000)
        out["waves"][name] = {"tile": tile, "P": P, "rigidity": rig, "bridges_1144": bridges}

    out["pin0_narrow_solitons"] = inspect_pin0_narrow_solitons()
    (EV / "new_birth_waves_and_solitons.json").write_text(json.dumps(out, indent=2))
    print("\nDONE! Saved evidence/new_birth_waves_and_solitons.json", flush=True)


if __name__ == "__main__":
    main()
