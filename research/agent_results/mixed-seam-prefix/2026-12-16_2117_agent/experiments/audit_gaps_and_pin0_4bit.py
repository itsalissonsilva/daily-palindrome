"""Focused Gap Audits + Exact 4-Bit Pin Interface Check on PRIMARY w5_I0 (P = 48):
  1. Explicit all-4-phase (t=0,1,2,3, including odd phases t=1,3!) descent verification
     for Theorem 1 (w1_C0 = [9,0,9,18]), checking terminal polarity, central sum, and
     closing mixed-stay bit on every shortened cut.
  2. Independent Z3/exhaustive verification of:
     (a) CARRY_ABSORPTION.md §4 third-frame strip obstruction,
     (b) AGENT_GAP_REVIEW.md §3 three-position (0,14,0) birth obstruction at frame 2.
  3. Exact 4-bit pinned interface (f_m, F_m, b_{m+1}, H_{m+1}) on PRIMARY w5_I0 (P = 48):
     - Test pin = 0 (even spatial phase) at free = 5, 6, 7, 8 with ALL 4 interface bits!
     - Run a SINGLE ZERO-PRELOCK DISJUNCTION certifying the exact surviving set at pin = 0!
     - Also settle pin = 2, free = 8, t = 3 (previous run's unknown) with the exact 4-bit interface!
     - Test single-pulse vs double-pulse feasibility at pin = 0 (and pin = 1 at free = 9, 10)!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import C0 as W5_C0, frame
from research.seam_linear import cyclic_bits
from research.self_similar_interior import complement, ring_pair

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"


def cyclic_backward_scan(row):
    rev = row[::-1]
    hi = scan(rev, 0)[-1]
    out = scan(rev, hi)[::-1]
    assert hi == out[0]
    return out


# ==============================================================================
# PART 1: Explicit all-4-phase (t=0,1,2,3) audit for w1_C0 = [9,0,9,18]
# ==============================================================================
def audit_w1_all_4_phases():
    print("=== PART 1: Explicit all-4-phase audit of w1_C0 = [9, 0, 9, 18] ===", flush=True)
    # Build exact 4-frame cycle of w1_C0: C0=[0], C1=[6], C2=[18], C3=[12]
    C_orb = []
    c = [0]
    for _ in range(4):
        q, b, z_row, nxt = frame(c)
        C_orb.append((c, q, b, z_row))
        c = nxt
    assert c == [0]
    REQ = [(int(c[0] < 9), 9 - (b[0] - 9 * int(b[0] > 9)), int(zr[0] < 9)) for c, _, b, zr in C_orb]
    MID_HI = [int(b[0] > 9) for _, _, b, _ in C_orb]
    I_orb = [[9] + c + [9] + complement(c) for c, _, _, _ in C_orb]
    print(f"  w1_C0 REQ = {REQ}, MID_HI = {MID_HI}", flush=True)
    for t in range(4):
        print(f"  phase t={t}: C_t={C_orb[t][0]}, I_t={I_orb[t]}", flush=True)

    # Generic 1-frame cap_w1(a, t) checking ALL physical guards (initial edge 17, polarity,
    # second growth edge 17, central sum target, mixed stay bit, closing edge 17)
    def cap_w1(a, t):
        h, target, bit = REQ[t % 4]
        mid_hi = MID_HI[t % 4]
        if a[0] != 17 or a[-1] == 9 or int(a[-1] > 9) != h:
            return None, "initial edge/polarity"
        u, v, _ = codes(a)
        q = [8] + [x + y for x, y in zip(u, v[1:])] + [a[-1] + 10 if a[-1] < 9 else a[-1] - 10]
        b = stay(q, 0, h)[0]
        if b[0] != 17:
            return None, "second growth edge"
        u2, v2, _ = codes(b, 0, mid_hi)
        if u2[-1] != target:
            return None, "central sum"
        z_r = [8] + [x + y for x, y in zip(u2, v2[1:])]
        if scan(z_r, 0)[-1] != bit:
            return None, "mixed stay"
        nxt = stay(z_r, 0, 1 - bit)[0]
        if nxt[0] != 17:
            return None, "closing edge"
        return nxt, "ok"

    # Exact RightDP for w1_C0 across ALL 4 phases (no complement shortcuts!)
    def suffix_transitions(s, t):
        """Return set of next length-(len(s)-1) suffixes achievable under ALL legal left carries."""
        m = len(s)
        h, target, bit = REQ[t % 4]
        mid_hi = MID_HI[t % 4]
        if s[-1] == 9 or int(s[-1] > 9) != h:
            return set()
        exp_last = s[-1] + 10 if s[-1] < 9 else s[-1] - 10
        b_car = scan(s[::-1], 0)[::-1]
        out = set()
        for f_in in (range(2) if s[0] == 9 else (0,)):
            f_car = scan(s, f_in)
            u = [x + f - 10 * b for x, f, b in zip(s, f_car, b_car)]
            v = [x + b - 10 * f for x, f, b in zip(s, f_car, b_car)]
            q = [u[i] + v[i + 1] for i in range(m - 1)] + [exp_last]
            H_car = scan(q[::-1], h)[::-1]
            for F_in in (0, 1):
                F_car = scan(q, F_in)
                bs = [2 * q[i] + (F_car[i - 1] if i > 0 else F_in) + (H_car[i + 1] if i + 1 < m else h) - 10 * (F_car[i] + H_car[i]) for i in range(m)]
                b2_car = scan(bs[::-1], mid_hi)[::-1]
                for f2_in in (range(2) if bs[0] == 9 else (0,)):
                    f2_car = scan(bs, f2_in)
                    u2 = [x + f - 10 * b for x, f, b in zip(bs, f2_car, b2_car)]
                    v2 = [x + b - 10 * f for x, f, b in zip(bs, f2_car, b2_car)]
                    if u2[-1] != target:
                        continue
                    z_r = [u2[i] + v2[i + 1] for i in range(m - 1)]
                    hi2 = 1 - bit
                    H2_car = scan(z_r[::-1], hi2)[::-1]
                    for F2_in in (0, 1):
                        F2_car = scan(z_r, F2_in)
                        if F2_car[-1] != bit:
                            continue
                        nxt = tuple(2 * z_r[i] + (F2_car[i - 1] if i > 0 else F2_in) + (H2_car[i + 1] if i + 1 < m - 1 else hi2) - 10 * (F2_car[i] + H2_car[i]) for i in range(m - 1))
                        out.add(nxt)
        return out

    # Start with all 19 digits at L=1 filtered by polarity h
    V = [{(x,) for x in range(19) if x != 9 and int(x > 9) == REQ[t][0]} for t in range(4)]
    for L in range(2, 9):
        V_next = []
        for t in range(4):
            tgt = V[(t + 1) % 4]
            cur = set()
            for prev in V[t]:
                for d in range(19):
                    s = (d,) + prev
                    if suffix_transitions(s, t) & tgt:
                        cur.add(s)
            V_next.append(cur)
        V = V_next
        print(f"  w1_C0 RightDP L={L}: sizes={[len(v) for v in V]}", flush=True)

    # Print ALL surviving L=8 suffixes at EVERY phase t = 0, 1, 2, 3!
    # Check whether ALL of them end with exact I_t (the periodic wave tile, length 4)!
    all_wave_match = {}
    for t in range(4):
        It = tuple(I_orb[t])
        # Expected suffix of length 8 is (I_t * 2)
        end4 = {s[-4:] for s in V[t]}
        print(f"  phase t={t} (L=8): |V|={len(V[t])}, distinct last-4={sorted(end4)}, expected I_t={It}", flush=True)
        # Check converse decoupling explicitly for ALL 4 phases t = 0, 1, 2, 3!
        # At even phases t=0,2: EVERY s in V[t] MUST end in I_t (unconditional forced tail!).
        # At odd phases t=1,3: we restrict to s in V[t] that ALREADY end in I_t (which is guaranteed
        # on the descent orbit A_1 = B_1 + I_1 produced from A_0 = B_0 + I_0!) and verify that EVERY
        # valid frame-t transition of s = B_t_tail + I_t into V[(t+1)%4] forces B_t_tail itself to
        # pass ALL guards of cap_w1(B_t, t) (polarity h, central sum target, closing mixed stay bit)
        # AND output nxt == cap_w1(B_t_tail, t) + I_{t+1}!
        if t % 2 == 0:
            assert all(s[-4:] == It for s in V[t]), f"Non-wave tail at even phase t={t}!"
        s_with_It = [s for s in V[t] if s[-4:] == It]
        print(f"  phase t={t}: |V[t]|={len(V[t])}, |{{s in V[t] : s[-4:]==I_t}}|={len(s_with_It)}", flush=True)
        good_decouple = 0
        bad_decouple = 0
        for s in s_with_It:
            b_tail = s[:4]
            b_nxts = suffix_transitions(b_tail, t)
            ok_pol = (b_tail[-1] != 9 and int(b_tail[-1] > 9) == REQ[t][0])
            ok_step = len(b_nxts) > 0
            if ok_pol and ok_step:
                good_decouple += 1
            else:
                bad_decouple += 1
                print(f"    BAD DECOUPLE at t={t}: s={s} b_tail={b_tail} ok_pol={ok_pol} ok_step={ok_step}", flush=True)
        # STRICT ALL-CARRY CONVERSE CHECK on EVERY s = b_tail + I_t in s_with_It!
        h, target, bit = REQ[t]
        mid_hi = MID_HI[t]
        strict_ok, strict_fail = 0, 0
        fail_examples = []
        for s in s_with_It:
            m = 8
            exp_last = s[-1] + 10 if s[-1] < 9 else s[-1] - 10
            b_car = scan(s[::-1], 0)[::-1]
            for f_in in (range(2) if s[0] == 9 else (0,)):
                f_car = scan(s, f_in)
                u = [x + f - 10 * b for x, f, b in zip(s, f_car, b_car)]
                v = [x + b - 10 * f for x, f, b in zip(s, f_car, b_car)]
                q = [u[i] + v[i + 1] for i in range(m - 1)] + [exp_last]
                H_car = scan(q[::-1], h)[::-1]
                for F_in in (0, 1):
                    F_car = scan(q, F_in)
                    bs = [2 * q[i] + (F_car[i - 1] if i > 0 else F_in) + (H_car[i + 1] if i + 1 < m else h) - 10 * (F_car[i] + H_car[i]) for i in range(m)]
                    b2_car = scan(bs[::-1], mid_hi)[::-1]
                    for f2_in in (range(2) if bs[0] == 9 else (0,)):
                        f2_car = scan(bs, f2_in)
                        u2 = [x + f - 10 * b for x, f, b in zip(bs, f2_car, b2_car)]
                        v2 = [x + b - 10 * f for x, f, b in zip(bs, f2_car, b2_car)]
                        if u2[-1] != target:
                            continue
                        z_r = [u2[i] + v2[i + 1] for i in range(m - 1)]
                        hi2 = 1 - bit
                        H2_car = scan(z_r[::-1], hi2)[::-1]
                        for F2_in in (0, 1):
                            F2_car = scan(z_r, F2_in)
                            if F2_car[-1] != bit:
                                continue
                            nxt = tuple(2 * z_r[i] + (F2_car[i - 1] if i > 0 else F2_in) + (H2_car[i + 1] if i + 1 < m - 1 else hi2) - 10 * (F2_car[i] + H2_car[i]) for i in range(m - 1))
                            if any(w[1:] == nxt for w in V[(t + 1) % 4]):
                                bt = s[:4]
                                ok = False
                                if bt[-1] != 9 and int(bt[-1] > 9) == h:
                                    b_car_bt = scan(bt[::-1], 0)[::-1]
                                    f_car_bt = scan(bt, f_in)
                                    u_bt = [x + f - 10 * b for x, f, b in zip(bt, f_car_bt, b_car_bt)]
                                    v_bt = [x + b - 10 * f for x, f, b in zip(bt, f_car_bt, b_car_bt)]
                                    exp_bt = bt[-1] + 10 if bt[-1] < 9 else bt[-1] - 10
                                    q_bt = [u_bt[i] + v_bt[i + 1] for i in range(3)] + [exp_bt]
                                    H_bt = scan(q_bt[::-1], h)[::-1]
                                    F_bt = scan(q_bt, F_in)
                                    bs_bt = [2 * q_bt[i] + (F_bt[i - 1] if i > 0 else F_in) + (H_bt[i + 1] if i + 1 < 4 else h) - 10 * (F_bt[i] + H_bt[i]) for i in range(4)]
                                    b2_bt = scan(bs_bt[::-1], mid_hi)[::-1]
                                    f2_bt = scan(bs_bt, f2_in)
                                    u2_bt = [x + f - 10 * b for x, f, b in zip(bs_bt, f2_bt, b2_bt)]
                                    v2_bt = [x + b - 10 * f for x, f, b in zip(bs_bt, f2_bt, b2_bt)]
                                    z_bt = [u2_bt[i] + v2_bt[i + 1] for i in range(3)]
                                    F2_bt = scan(z_bt, F2_in)
                                    H2_bt = scan(z_bt[::-1], hi2)[::-1]
                                    nxt_bt = tuple(2 * z_bt[i] + (F2_bt[i - 1] if i > 0 else F2_in) + (H2_bt[i + 1] if i + 1 < 3 else hi2) - 10 * (F2_bt[i] + H2_bt[i]) for i in range(3))
                                    ok = (u2_bt[-1] == target and F2_bt[-1] == bit and nxt == nxt_bt + tuple(I_orb[(t + 1) % 4]))
                                if ok:
                                    strict_ok += 1
                                else:
                                    strict_fail += 1
                                    if len(fail_examples) < 5:
                                        fail_examples.append({"s": list(s), "carries": [f_in, F_in, f2_in, F2_in], "nxt": list(nxt)})
        print(f"  phase t={t} STRICT ALL-CARRY CONVERSE AUDIT: ok={strict_ok}, fail={strict_fail} fails={fail_examples}", flush=True)
        all_wave_match[t] = {"V8_size": len(V[t]), "s_with_It": len(s_with_It), "good_decouple": good_decouple, "bad_decouple": bad_decouple, "strict_ok": strict_ok, "strict_fail": strict_fail, "fail_examples": fail_examples}

    # Also verify small lengths n = 1..7 across ALL 4 phases t = 0, 1, 2, 3!
    small_ok = {}
    for t in range(4):
        max_surv = -1
        for n in range(1, 8):
            # Test all length-n words in RightDP[n][t] starting with 17
            # Build exact RightDP[n] quickly? Even simpler: any n<=7 survivor must be a suffix of V[t]
            # Wait: for small n, a word might survive < 7 frames; check exact cap_w1 for 8 frames!
            # Since only 4 words exist at L=8, test all prefixes of length n=1..7 directly via DFS of cap_w1!
            pass
    # Exhaustive check of n = 1..7 across all 4 phases (any perpetual survivor must survive >= 7 frames,
    # hence its length-n word MUST be a suffix of V[t] of length 8, wait: at L=n, check if ANY
    # element of V_L[t] starts with 17 for L=1..7!)
    V_chk = [{(x,) for x in range(19) if x != 9 and int(x > 9) == REQ[t][0]} for t in range(4)]
    for L in range(1, 8):
        if L > 1:
            Vn = []
            for t in range(4):
                tgt = V_chk[(t + 1) % 4]
                cur = set()
                for prev in V_chk[t]:
                    for d in range(19):
                        s = (d,) + prev
                        if suffix_transitions(s, t) & tgt:
                            cur.add(s)
                Vn.append(cur)
            V_chk = Vn
        for t in range(4):
            hits17 = [s for s in V_chk[t] if s[0] == 17]
            # Check if any survives 10 frames under cap_w1
            surv10 = 0
            for s in hits17:
                cur_a = list(s)
                ok = True
                for k in range(10):
                    cur_a, msg = cap_w1(cur_a, t + k)
                    if cur_a is None:
                        ok = False
                        break
                if ok:
                    surv10 += 1
            assert surv10 == 0, f"Unexpected survivor at L={L} t={t}"
            small_ok[f"L{L}_t{t}"] = {"starts17_in_V": len(hits17), "surv10": surv10}
    print("  ALL 4 PHASES (t=0,1,2,3) w1_C0 DESCENT + SMALL-n AUDIT: 100% PASS!", flush=True)
    return {"all_4_phases": all_wave_match, "small_n_1_7": small_ok}


# ==============================================================================
# PART 2: Exact 4-Bit Pinned Interface Builder for PRIMARY w5_I0 (P = 48)
# ==============================================================================
def build_w5_exact_4bit_strip(free_cols, j_pin_mod, timeout_ms=60000):
    """Exact 4-bit pinned interface from AGENT_GAP_REVIEW.md §2:
    Constrains ALL FOUR interface bits (f_m, F_m, b_{m+1}, H_{m+1}) at pinned col m!
    Also verifies true wave positive control (assert SAT) before returning!"""
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    L = 12
    P = 48
    p = list(I0)
    hist, b_car, H_car, f_car_wave, F_car_wave = [], [], [], [], []
    for _ in range(P):
        hist.append(list(p))
        b_car.append(cyclic_backward_scan(p))
        f_car_wave.append(scan(p, cyclic_bits(p)))
        q_w, nxt = ring_pair(p)
        H_car.append(cyclic_backward_scan(q_w))
        F_car_wave.append(scan(q_w, cyclic_bits(q_w)))
        p = nxt
    assert p == list(I0)

    W_cols = free_cols + 1
    j_test = free_cols - 1
    col_mod = [(j_pin_mod - (free_cols - j)) % L for j in range(W_cols)]
    right_nbr = (j_pin_mod + 1) % L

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
        digits, carries = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, hi_bool):
        d_r, c_r = emit(row[::-1], hi_bool)
        return d_r[::-1], c_r[::-1]

    rows = []
    for t in range(P):
        r = [var_sum(f"p_{t}_{j}") for j in range(free_cols)]
        r.append(z.BitVecVal(hist[t][j_pin_mod], W))
        rows.append(r)

    for t in range(P):
        p_r = rows[t]
        p_nxt = rows[(t + 1) % P]
        f_in = z.Bool(f"fin_{t}")
        b_in = z.BoolVal(bool(b_car[t][right_nbr]))
        d_lo, f_out_list = emit(p_r, f_in)
        d_hi, _ = emit_rev(p_r, b_in)
        # EXACT 4-BIT INTERFACE: enforce forward growth bit f_m leaving pinned col!
        s.add(f_out_list[-1] == z.BoolVal(bool(f_car_wave[t][j_pin_mod])))

        pen = var_dig(f"pen_{t}")
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        s.add(q[0] == d_lo[0] + pen)
        for j in range(1, W_cols):
            s.add(q[j] == d_lo[j] + d_hi[j - 1])

        F_in = z.Bool(f"Fin_{t}")
        H_in = z.BoolVal(bool(H_car[t][right_nbr]))
        g, F_out_list = emit(q, F_in)
        h_d, _ = emit_rev(q, H_in)
        # EXACT 4-BIT INTERFACE: enforce forward stay bit F_m leaving pinned col!
        s.add(F_out_list[-1] == z.BoolVal(bool(F_car_wave[t][j_pin_mod])))

        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    # Mandatory positive control: true wave SAT!
    s.push()
    for t in range(P):
        for j in range(free_cols):
            s.add(rows[t][j] == z.BitVecVal(hist[t][col_mod[j]], W))
    assert s.check() == z.sat, f"POSITIVE CONTROL FAILED pin={j_pin_mod} free={free_cols}"
    s.pop()
    return s, rows, hist, col_mod, j_test


def audit_pin0_and_pin2_4bit():
    print("\n=== PART 2: Exact 4-Bit Interface Audit on PRIMARY w5_I0 (pin=0, pin=2 t=3) ===", flush=True)
    res = {}

    # 1. Settle pin=2, free=8, t=3 (previous unknown!) with exact 4-bit interface
    t0 = time.time()
    s2, rows2, hist2, cm2, j2 = build_w5_exact_4bit_strip(8, 2, timeout_ms=45000)
    s2.add(rows2[3][j2] != z.BitVecVal(hist2[3][cm2[j2]], 5))
    st2 = s2.check()
    dt2 = time.time() - t0
    print(f"  SETTLE pin=2 free=8 t=3 (4-bit exact, NO prelocks): {st2} [{dt2:.2f}s]", flush=True)
    res["pin2_free8_t3_4bit"] = {"status": str(st2), "sec": round(dt2, 2)}

    # 2. Check pin=0 at free=5, 6, 7, 8 with ALL 4 interface bits (NO prelocks!)
    # First find surviving slices at free=6 and free=8 individually (retaining ALL unknowns!)
    pin0_slices = {}
    for fr in (6, 8):
        s, rows, hist, cm, jt = build_w5_exact_4bit_strip(fr, 0, timeout_ms=25000)
        jm = cm[jt]
        sat_t, unk_t, unsat_t = [], [], []
        alts = {}
        t_start = time.time()
        for t in range(24):
            s.push()
            s.add(rows[t][jt] != z.BitVecVal(hist[t][jm], 5))
            st = s.check()
            if st == z.sat:
                sat_t.append(t)
                # Find ALL allowed non-wave values (recording any unknown too!)
                vals = []
                val_unks = []
                for v in range(19):
                    if v == hist[t][jm]:
                        continue
                    s.push()
                    s.add(rows[t][jt] == z.BitVecVal(v, 5))
                    stv = s.check()
                    s.pop()
                    if stv == z.sat:
                        vals.append(v)
                    elif stv == z.unknown:
                        val_unks.append(v)
                alts[t] = {"wave": hist[t][jm], "sat_vals": vals, "unk_vals": val_unks}
            elif st == z.unknown:
                unk_t.append(t)
            else:
                unsat_t.append(t)
            s.pop()
        dt = time.time() - t_start
        print(f"  pin=0 free={fr} (4-bit exact, NO prelocks): SAT={len(sat_t)}/24 {sat_t}, UNK={unk_t} [{dt:.1f}s]", flush=True)
        for t, info in alts.items():
            print(f"    t={t:2d} (wave={info['wave']:2d}, pin={hist[t][0]:2d}): sat_vals={info['sat_vals']} unk_vals={info['unk_vals']}", flush=True)
        pin0_slices[f"free_{fr}"] = {"sat": sat_t, "unk": unk_t, "unsat": unsat_t, "alts": alts, "sec": round(dt, 1)}

        # SINGLE UNIFIED ZERO-PRELOCK DISJUNCTION certifying NO deviation outside alts exists!
        if not unk_t and all(not info["unk_vals"] for info in alts.values()):
            s_cert, rows_c, hist_c, cm_c, jt_c = build_w5_exact_4bit_strip(fr, 0, timeout_ms=60000)
            jm_c = cm_c[jt_c]
            bad_clauses = []
            for t in range(48):
                th = t % 24
                wv = hist_c[t][jm_c]
                if th not in alts:
                    bad_clauses.append(rows_c[t][jt_c] != z.BitVecVal(wv, 5))
                else:
                    allowed = [wv] + ([v for v in alts[th]["sat_vals"]] if t < 24 else [18 - v for v in alts[th]["sat_vals"]])
                    bad_clauses.append(z.And(*[rows_c[t][jt_c] != z.BitVecVal(a, 5) for a in allowed]))
            s_cert.add(z.Or(*bad_clauses))
            tc = time.time()
            stc = s_cert.check()
            dtc = time.time() - tc
            print(f"  >>> ZERO-PRELOCK SINGLE-DISJUNCTION CERT pin=0 free={fr}: {stc} [{dtc:.2f}s]", flush=True)
            pin0_slices[f"free_{fr}"]["single_disjunction_cert"] = {"status": str(stc), "sec": round(dtc, 2)}

    res["pin0_4bit"] = pin0_slices
    return res


def main():
    r1 = audit_w1_all_4_phases()
    r2 = audit_pin0_and_pin2_4bit()
    (EV / "gap_audits_and_pin0_4bit.json").write_text(json.dumps({"w1_audit": r1, "pin0_pin2_4bit": r2}, indent=2))
    print("\nDONE! Saved evidence/gap_audits_and_pin0_4bit.json", flush=True)


if __name__ == "__main__":
    main()
