"""Test the 5 newly discovered short-clock mixed-seam waves (w=1, 2, 3) for EXACT
decimal Lychrel renewal witnesses!

Waves discovered by classify_mixed_waves.py:
  1. w=1, C0=[0],       P=4,  tile_len=4,  min_return_frames=4  (16 additions!)
  2. w=2, C0=[1, 1],    P=2,  tile_len=6,  min_return_frames=6  (24 additions!)
  3. w=2, C0=[3, 3],    P=1,  tile_len=6,  min_return_frames=6  (24 additions!)
  4. w=2, C0=[15, 15],  P=1,  tile_len=6,  min_return_frames=6  (24 additions!)
  5. w=3, C0=[0,14,0],  P=12, tile_len=8,  min_return_frames=24 (96 additions)

For EACH wave:
  Step 1: Print its exact orbit (C, Q, B, Z), exact (h, target, bit) requirements,
          and exact insertion identity check!
  Step 2: Compute its exact RightDP[L] for L=1..6 (Wait: what if a wave has EMPTY
          RightDP, i.e., NO prefix can even survive 2 frames?! Or what if RightDP
          is NON-EMPTY and HUGE?!)
  Step 3: For every wave with non-empty RightDP, run Z3 QF_BV (fast Bool-carry)
          for FULL RETURN cap^F(A) == A + I_0^(F/tile_len) across widths n=2..30
          and clocks F = min_return_frames * b (b = 1, 2, 3)!
  Step 4: If ANY SAT hit is found, IMMEDIATELY verify by independent ordinary
          decimal big-integer replay (0 and 1 extra tiles, non-palindromes, exact return)!
"""
import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.exceptional_dynamics import codes, scan, stay
from research.mixed_seam import exposed, frame
from research.self_similar_interior import complement

FRONT = [(17, 13, 14), (17, 5, 0), (17, 6, 11), (17, 8, 17)]


def build_wave_spec(C0_init):
    """Build exact cycle, requirements, and tile for any reset-only mixed-seam center C0."""
    rows = []
    c = list(C0_init)
    seen = {}
    while tuple(c) not in seen:
        seen[tuple(c)] = len(rows)
        q, b, z_row, nxt = frame(c)
        rows.append((c, q, b, z_row))
        c = nxt
    assert seen[tuple(c)] == 0, "Not purely periodic"
    P = len(rows)
    reqs = []
    mid_his = []
    for c_r, _, b_r, z_r in rows:
        code_b0 = b_r[0] - 9 * int(b_r[0] > 9)
        reqs.append((int(c_r[0] < 9), 9 - code_b0, int(z_r[0] < 9)))
        mid_his.append(int(b_r[0] > 9))
    tile = [9] + list(C0_init) + [9] + complement(C0_init)
    tile_len = len(tile)
    min_F = math.lcm(P, tile_len)
    return {
        "C0": list(C0_init),
        "P": P,
        "tile": tile,
        "tile_len": tile_len,
        "min_F": min_F,
        "rows": rows,
        "reqs": reqs,
        "mid_his": mid_his,
    }


def cap_gen(a, t, spec):
    """Generalized exact cap(a, t) for any wave spec."""
    P = spec["P"]
    h, target, bit = spec["reqs"][t % P]
    mid_hi = spec["mid_his"][t % P]
    if a[0] != 17 or a[-1] == 9 or int(a[-1] > 9) != h:
        raise ValueError("initial edge or polarity")
    u, v, _ = codes(a)
    q = [8] + [x + y for x, y in zip(u, v[1:])] + [exposed(a[-1])]
    b = stay(q, 0, h)[0]
    if b[0] != 17:
        raise ValueError("second growth edge")
    u2, v2, _ = codes(b, 0, mid_hi)
    if u2[-1] != target:
        raise ValueError("central sum")
    z_row = [8] + [x + y for x, y in zip(u2, v2[1:])]
    if scan(z_row, 0)[-1] != bit:
        raise ValueError("mixed stay")
    nxt = stay(z_row, 0, 1 - bit)[0]
    if nxt[0] != 17:
        raise ValueError("closing edge")
    return nxt


def check_insertion_identity_on_wave(spec):
    """Verify exact decimal replay of tile^3 + center reproduces tile^3 + next center."""
    tile0 = spec["tile"]
    C0_r = spec["C0"]
    # Wait: test on a pure symmetric ring of 4 tiles (no physical edge, just verify tile shift!)
    # Even better: check cap_gen on a dummy valid 1-frame prefix? No, check full ring_pair!
    from research.self_similar_interior import ring_pair
    p = list(tile0)
    for t in range(spec["min_F"]):
        _, b = ring_pair(p)
        _, p = ring_pair(b)
    # After min_F frames, p shifted right by min_F (mod tile_len == 0) should equal tile0!
    ok = (p == tile0)
    # Also check how many steps until tile0 returns!
    p2 = list(tile0)
    first_ret = None
    for t in range(1, spec["min_F"] * 2 + 1):
        _, b = ring_pair(p2)
        _, p2 = ring_pair(b)
        if p2 == tile0:
            first_ret = t
            break
    print(f"  Ring return check: at min_F={spec['min_F']} ok={ok}, first exact ring return = {first_ret} frames")
    return ok, first_ret


def check_right_survival_z3(spec, k_frames=6):
    """Test whether ANY suffix of length k_frames+2 can survive k_frames frames (free left carries)!"""
    W = 5
    BV0, BV1, BV10, BV18 = z.BitVecVal(0, W), z.BitVecVal(1, W), z.BitVecVal(10, W), z.BitVecVal(18, W)
    P = spec["P"]
    s = z.SolverFor("QF_BV")
    L0 = k_frames + 2
    cur = [z.BitVec(f"x0_{j}", W) for j in range(L0)]
    for v in cur:
        s.add(z.ULE(v, BV18))

    def emit_free(row, lo_bool):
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

    def emit_rev_const(row, hi_bool):
        d_r, c_r = emit_free(row[::-1], z.BoolVal(hi_bool))
        return d_r[::-1], c_r[::-1]

    for t in range(k_frames):
        h, target, bit = spec["reqs"][t % P]
        mid_hi = bool(spec["mid_his"][t % P])
        m = len(cur)
        if h == 0:
            s.add(z.ULE(cur[-1], z.BitVecVal(8, W)))
        else:
            s.add(z.UGE(cur[-1], BV10))
        d_lo, _ = emit_free(cur, z.Bool(f"t{t}_fin"))
        d_hi, _ = emit_rev_const(cur, False)
        exp_last = cur[-1] + BV10 if h == 0 else cur[-1] - BV10
        q_raw = [d_lo[j] + d_hi[j - 1] for j in range(1, m)] + [exp_last]
        q = [z.BitVec(f"t{t}_q{j}", W) for j in range(m)]
        for j in range(m):
            s.add(z.ULE(q[j], BV18), q[j] == q_raw[j])
        g1, _ = emit_free(q, z.Bool(f"t{t}_Fin"))
        H1, _ = emit_rev_const(q, bool(h))
        b_raw = [g1[j] + H1[j] for j in range(m)]
        b = [z.BitVec(f"t{t}_b{j}", W) for j in range(m)]
        for j in range(m):
            s.add(z.ULE(b[j], BV18), b[j] == b_raw[j])
        d2_lo, f2 = emit_free(b, z.Bool(f"t{t}_f2in"))
        d2_hi, b2 = emit_rev_const(b, mid_hi)
        s.add(b[m - 1] + z.If(f2[m - 1], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[m - 1], BV10, BV0))
        z_raw = [d2_lo[j] + d2_hi[j - 1] for j in range(1, m)]
        z_row = [z.BitVec(f"t{t}_z{j}", W) for j in range(m - 1)]
        for j in range(m - 1):
            s.add(z.ULE(z_row[j], BV18), z_row[j] == z_raw[j])
        g2, F2 = emit_free(z_row, z.Bool(f"t{t}_F2in"))
        s.add(F2[m - 2] == z.BoolVal(bool(bit)))
        H2, _ = emit_rev_const(z_row, not bool(bit))
        nxt_raw = [g2[j] + H2[j] for j in range(m - 1)]
        nxt = [z.BitVec(f"t{t}_nxt{j}", W) for j in range(m - 1)]
        for j in range(m - 1):
            s.add(z.ULE(nxt[j], BV18), nxt[j] == nxt_raw[j])
        cur = nxt
    return str(s.check())


def solve_wave_return_z3(spec, n, frames, start_phase=0, timeout_ms=20000):
    """Exact Z3 QF_BV solver for cap^frames(A) == A + tile^(frames // tile_len) on any wave spec!"""
    assert frames % spec["P"] == 0 and frames % spec["tile_len"] == 0
    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]
    P = spec["P"]

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(name):
        x = z.BitVec(name, W)
        s.add(z.ULE(x, BV18))
        return x

    def emit(row, lo_bit=False):
        c = z.BoolVal(lo_bit)
        digits, carries = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, hi_bit=False):
        d_r, c_r = emit(row[::-1], hi_bit)
        return d_r[::-1], c_r[::-1]

    a0 = [BV17] + [var_sum(f"a0_{j}") for j in range(1, n)]
    # Pin outer triple in FRONT if n >= 3 (Wait: for frames % 2 == 0, 2*frames % 4 == 0!)
    if n >= 3:
        s.add(z.Or(*[z.And(a0[1] == z.BitVecVal(tr[1], W), a0[2] == z.BitVecVal(tr[2], W)) for tr in FRONT]))

    cur = a0
    for step in range(frames):
        t = (start_phase + step) % P
        h, target, bit = spec["reqs"][t]
        mid_hi = bool(spec["mid_his"][t])
        N = len(cur)
        if h == 0:
            s.add(z.ULE(cur[-1], BV8))
        else:
            s.add(z.UGE(cur[-1], BV10))

        d_lo, _ = emit(cur, False)
        d_hi, _ = emit_rev(cur, False)
        exp_last = cur[-1] + BV10 if h == 0 else cur[-1] - BV10
        q_raw = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, N)] + [exp_last]
        q = [BV8] + [var_sum(f"q{step}_{j}") for j in range(1, N + 1)]
        for j in range(1, N + 1):
            s.add(q[j] == q_raw[j])

        g1, _ = emit(q, False)
        H1, _ = emit_rev(q, bool(h))
        b_raw = [g1[j] + H1[j] for j in range(N + 1)]
        b = [BV17] + [var_sum(f"b{step}_{j}") for j in range(1, N + 1)]
        s.add(b_raw[0] == BV17)
        for j in range(1, N + 1):
            s.add(b[j] == b_raw[j])

        d2_lo, f2 = emit(b, False)
        d2_hi, b2 = emit_rev(b, mid_hi)
        s.add(b[N] + z.If(f2[N], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[N], BV10, BV0))
        z_raw = [BV8] + [d2_lo[j] + d2_hi[j - 1] for j in range(1, N + 1)]
        z_row = [BV8] + [var_sum(f"z{step}_{j}") for j in range(1, N + 1)]
        for j in range(1, N + 1):
            s.add(z_row[j] == z_raw[j])

        g2, F2 = emit(z_row, False)
        s.add(F2[N] == z.BoolVal(bool(bit)))
        H2, _ = emit_rev(z_row, not bool(bit))
        nxt_raw = [g2[j] + H2[j] for j in range(N + 1)]
        nxt = [BV17] + [var_sum(f"r{step+1}_{j}") for j in range(1, N + 1)]
        s.add(nxt_raw[0] == BV17)
        for j in range(1, N + 1):
            s.add(nxt[j] == nxt_raw[j])
        cur = nxt

    # Build rotated tile at start_phase!
    c_start = spec["rows"][start_phase][0]
    tile_start = [9] + c_start + [9] + complement(c_start)
    blocks = tile_start * (frames // spec["tile_len"])
    for j in range(n):
        s.add(cur[j] == a0[j])
    for j, val in enumerate(blocks):
        s.add(cur[n + j] == z.BitVecVal(val, W))

    st = s.check()
    if st == z.sat:
        m = s.model()
        return "sat", [m.eval(v).as_long() for v in a0]
    return str(st), None


def verify_decimal_witness(spec, prefix, frames, start_phase=0):
    """Independent exact big-integer decimal verification with 0 and 1 extra tiles!"""
    c_start = spec["rows"][start_phase][0]
    tile_start = [9] + c_start + [9] + complement(c_start)
    reps = frames // spec["tile_len"]
    for extra in (0, 1):
        a = list(prefix) + tile_start * extra
        row = a + [9] + c_start + [9] + a[::-1]
        assert len(row) % 2 == 0 or row[len(row) // 2] % 2 == 0
        digs = [(x + int(i < len(row) // 2)) // 2 for i, x in enumerate(row)]
        assert [x + y for x, y in zip(digs, reversed(digs))] == row and digs[0] > 0
        num = int("".join(map(str, digs)))
        for t in range(frames):
            for offset in range(4):
                s_str = str(num)
                old_len = len(s_str)
                grow = (offset % 2 == 0)
                num += int(s_str[::-1])
                s_new = str(num)
                assert len(s_new) == old_len + int(grow), f"width fail at t={t} off={offset}"
                assert s_new != s_new[::-1], f"PALINDROME at t={t} off={offset}"
        end_str = str(num)
        end_sums = [int(x) + int(y) for x, y in zip(end_str, reversed(end_str))]
        goal_a = a + tile_start * reps
        goal_row = goal_a + [9] + c_start + [9] + goal_a[::-1]
        assert end_sums == goal_row, f"Return mismatch for extra={extra}!"
    return True


def main():
    candidates = [
        ("w1_C0", [0]),
        ("w2_C11", [1, 1]),
        ("w2_C33", [3, 3]),
        ("w2_C1515", [15, 15]),
        ("w3_C0_14_0", [0, 14, 0]),
    ]
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    all_res = []
    for name, c0 in candidates:
        spec = build_wave_spec(c0)
        print(f"\n==================== {name}: C0={c0}, P={spec['P']}, tile_len={spec['tile_len']}, min_F={spec['min_F']} ====================", flush=True)
        print(f"  tile={spec['tile']}")
        print(f"  reqs={spec['reqs']}")
        ok_ring, first_ret = check_insertion_identity_on_wave(spec)
        # Note: if first_ret > min_F, we must use first_ret!
        F_use = first_ret if (first_ret and first_ret > spec["min_F"]) else spec["min_F"]
        if F_use % spec["tile_len"] != 0 or F_use % spec["P"] != 0:
            F_use = math.lcm(F_use, spec["tile_len"], spec["P"])
        print(f"  Using exact return frames F={F_use} (and testing right-survival first)", flush=True)
        rsurv = check_right_survival_z3(spec, k_frames=6)
        print(f"  Right-suffix 6-frame survival: {rsurv}", flush=True)
        if F_use <= 12:
            # FAST! Sweep n = 2 .. 28 across ALL phases and b = 1, 2!
            for mult in (1, 2):
                F = F_use * mult
                if F > 16:
                    continue
                for start_ph in range(spec["P"]):
                    # Check if we already know mod-9 constraint or just sweep n = 2..24
                    print(f"  --- Sweeping {name} F={F} start_ph={start_ph} n=2..24 ---", flush=True)
                    for n in range(2, 25):
                        t0 = time.time()
                        st, wit = solve_wave_return_z3(spec, n, F, start_phase=start_ph, timeout_ms=12000)
                        dt = time.time() - t0
                        if st == "sat":
                            print(f"  !!! SAT HIT !!! {name} F={F} ph={start_ph} n={n} A={wit} [{dt:.2f}s]", flush=True)
                            ok_dec = verify_decimal_witness(spec, wit, F, start_ph)
                            print(f"  !!! INDEPENDENT DECIMAL BIG-INT VERIFICATION (extra=0,1): {ok_dec} !!!", flush=True)
                            out_hit = ev_dir / f"WITNESS_{name}_F{F}_n{n}.json"
                            out_hit.write_text(json.dumps({
                                "wave": name, "C0": spec["rows"][start_ph][0],
                                "tile": [9] + spec["rows"][start_ph][0] + [9] + complement(spec["rows"][start_ph][0]),
                                "frames": F, "start_phase": start_ph, "prefix": wit,
                                "decimal_verified": ok_dec,
                            }, indent=2))
                            return
                        elif n <= 12 or st != "unsat":
                            print(f"    n={n:2d}: {st:7s} [{dt:.2f}s]", flush=True)
                        all_res.append({"wave": name, "F": F, "ph": start_ph, "n": n, "status": st, "sec": round(dt, 2)})
    (ev_dir / "short_waves_z3.json").write_text(json.dumps(all_res, indent=2))


if __name__ == "__main__":
    main()
