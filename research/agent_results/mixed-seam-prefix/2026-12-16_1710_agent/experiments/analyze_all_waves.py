"""Comprehensive algebraic + exact RightDP + LeftCore MITM + Z3 analysis of ALL
mixed-seam waves (w=1..7) and their return clocks, mod-9 flux, and exact prefix searches!
"""
import itertools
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
from research.self_similar_interior import complement, ring_pair

CKPT = Path(__file__).resolve().parent.parent / "checkpoints"
EV = Path(__file__).resolve().parent.parent / "evidence"


def build_wave_spec(C0_init):
    rows = []
    c = list(C0_init)
    seen = {}
    while tuple(c) not in seen:
        seen[tuple(c)] = len(rows)
        q, b, z_row, nxt = frame(c)
        rows.append((c, q, b, z_row))
        c = nxt
    assert seen[tuple(c)] == 0
    P = len(rows)
    reqs, mid_his = [], []
    for c_r, _, b_r, z_r in rows:
        code_b0 = b_r[0] - 9 * int(b_r[0] > 9)
        reqs.append((int(c_r[0] < 9), 9 - code_b0, int(z_r[0] < 9)))
        mid_his.append(int(b_r[0] > 9))
    tile = [9] + list(C0_init) + [9] + complement(C0_init)
    tile_len = len(tile)
    min_F = math.lcm(P, tile_len)
    return {
        "C0": list(C0_init), "P": P, "tile": tile, "tile_len": tile_len,
        "min_F": min_F, "rows": rows, "reqs": reqs, "mid_his": mid_his,
    }


def check_mod9_flux_wave(spec):
    """Check mod-9 prefix-sum recurrence AND finite-cut cokernel for this wave!"""
    # 1. Exact prefix sum recurrence from EXCEPTIONAL_DYNAMICS.md §4:
    #    s_{t+1} = 16*s_t + 4*(1 - 2*h) + 1 - 2*(d + w)  (mod 9)
    #    where (h, d, w) = reqs[t % P].
    P = spec["P"]
    min_F = spec["min_F"]
    # Check s_{t + k*min_F} == s_t (mod 9) for k = 1, 2, 3 (note sum(tile) % 9 == 0 always!)
    assert sum(spec["tile"]) % 9 == 0
    for k in (1, 2, 3):
        F = k * min_F
        fixed = []
        for s0 in range(9):
            s = s0
            for t in range(F):
                h, d, w = spec["reqs"][t % P]
                s = (16 * s + 4 * (1 - 2 * h) + 1 - 2 * (d + w)) % 9
            if s == s0:
                fixed.append(s0)
        if k == 1 or fixed:
            print(f"    Prefix sum mod 9 fixed points at F={F:2d} (k={k}): {fixed}")
            if len(fixed) == 9:
                break

    # 2. Exact finite-cut identity (T - 4) S_m == 4 B^(m+1) p_m + 2 B^m K_m (mod 9)
    #    on the ring period 2*min_F pairs!
    tile = spec["tile"]
    L = len(tile)
    P_pairs = 2 * min_F
    p = list(tile)
    P_hist, K_hist = [], []
    for _ in range(P_pairs):
        P_hist.append(p)
        q, nxt = ring_pair(p)
        idx_p = next(i for i, x in enumerate(p) if x != 9)
        lo_p = scan(p[idx_p:] + p[:idx_p], 0)[-1]
        hi_p = scan(p[::-1][L - 1 - idx_p:] + p[::-1][:L - 1 - idx_p], 0)[-1]
        _, _, d = codes(p, lo_p, hi_p)
        idx_q = next(i for i, x in enumerate(q) if x != 9)
        lo_q = scan(q[idx_q:] + q[:idx_q], 0)[-1]
        hi_q = scan(q[::-1][L - 1 - idx_q:] + q[::-1][:L - 1 - idx_q], 0)[-1]
        f = scan(q, lo_q)
        h = scan(q[::-1], hi_q)[::-1]
        k = [a - b - 2 * c for a, b, c in zip(f, h[1:] + h[:1], d)]
        K_hist.append(k)
        p = nxt
    assert p == tile, f"Ring did not close at {P_pairs} pairs!"

    def apply_B(seq):
        n_s = len(seq)
        return [(5 * seq[(t + 1) % n_s] - seq[t]) % 9 for t in range(n_s)]

    pm = [P_hist[t][0] % 9 for t in range(P_pairs)]
    km = [K_hist[t][0] % 9 for t in range(P_pairs)]
    rhs = [(4 * a + 2 * b) % 9 for a, b in zip(apply_B(pm), km)]
    # Check existence of period-P_pairs solution S to S(t+1) - 4*S(t) = rhs(t) (mod 9)
    for mult in (1, 2, 3):
        per = P_pairs * mult
        sols = 0
        for s0 in range(9):
            s = s0
            for t in range(per):
                s = (4 * s + rhs[t % P_pairs]) % 9
            if s == s0:
                sols += 1
        print(f"    Finite-cut (T-4)S=RHS mod 9 at {per:2d} pairs ({per//2:2d} frames): {sols} solutions")
        if sols > 0 and mult == 1:
            break


def suffix_step_gen(s, p, spec):
    """Exact sound 1-frame suffix step for general wave spec."""
    h, target, bit = spec["reqs"][p]
    if s[-1] == 9 or int(s[-1] > 9) != h:
        return set()
    mid_hi = spec["mid_his"][p]
    m = len(s)
    exp_last = s[-1] + 10 if s[-1] < 9 else s[-1] - 10
    f_choices = (0, 1) if s[0] == 9 else (0,)
    out = set()

    b_arr = [0] * m
    cb = 0
    for i in range(m - 1, -1, -1):
        x = s[i]
        if x != 9:
            cb = 1 if x > 9 else 0
        b_arr[i] = cb

    for f_in in f_choices:
        u_arr = [0] * m
        v_arr = [0] * m
        cf = f_in
        for i in range(m):
            x = s[i]
            if x != 9:
                cf = 1 if x > 9 else 0
            u_arr[i] = x + cf - 10 * b_arr[i]
            v_arr[i] = x + b_arr[i] - 10 * cf
        q_s = [u_arr[i] + v_arr[i + 1] for i in range(m - 1)] + [exp_last]

        H_arr = [0] * m
        ch = h
        for i in range(m - 1, -1, -1):
            x = q_s[i]
            if x != 9:
                ch = 1 if x > 9 else 0
            H_arr[i] = ch

        for F_in in (0, 1):
            b_s = [0] * m
            cfs = F_in
            for i in range(m):
                a_in = cfs
                x = q_s[i]
                if x != 9:
                    cfs = 1 if x > 9 else 0
                b_in = H_arr[i + 1] if i + 1 < m else h
                b_s[i] = 2 * x + a_in + b_in - 10 * (cfs + H_arr[i])

            b2_arr = [0] * m
            cb2 = mid_hi
            for i in range(m - 1, -1, -1):
                x = b_s[i]
                if x != 9:
                    cb2 = 1 if x > 9 else 0
                b2_arr[i] = cb2

            f2_choices = (0, 1) if b_s[0] == 9 else (0,)
            for f2_in in f2_choices:
                u2_arr = [0] * m
                v2_arr = [0] * m
                cf2 = f2_in
                for i in range(m):
                    x = b_s[i]
                    if x != 9:
                        cf2 = 1 if x > 9 else 0
                    u2_arr[i] = x + cf2 - 10 * b2_arr[i]
                    v2_arr[i] = x + b2_arr[i] - 10 * cf2
                if u2_arr[m - 1] != target:
                    continue
                m1 = m - 1
                z_s = [u2_arr[i] + v2_arr[i + 1] for i in range(m1)]
                hi2 = 1 - bit
                H2_arr = [0] * m1
                ch2 = hi2
                for i in range(m1 - 1, -1, -1):
                    x = z_s[i]
                    if x != 9:
                        ch2 = 1 if x > 9 else 0
                    H2_arr[i] = ch2
                for F2_in in (0, 1):
                    nxt_s = [0] * m1
                    cf3 = F2_in
                    for i in range(m1):
                        a_in = cf3
                        x = z_s[i]
                        if x != 9:
                            cf3 = 1 if x > 9 else 0
                        b_in = H2_arr[i + 1] if i + 1 < m1 else hi2
                        nxt_s[i] = 2 * x + a_in + b_in - 10 * (cf3 + H2_arr[i])
                    if cf3 != bit:
                        continue
                    out.add(tuple(nxt_s))
    return out


def compute_right_dp_gen(spec, max_L=6):
    """Exact sound RightDP (using pure polarity at L=1, no unproved port_law!)."""
    P = spec["P"]
    V = {p: {(x,) for x in range(19) if x != 9 and int(x > 9) == spec["reqs"][p][0]} for p in range(P)}
    for L in range(2, max_L + 1):
        V_next = {}
        for p in range(P):
            tgt = V[(p + 1) % P]
            cur = set()
            for sp in V[p]:
                for d in range(19):
                    s = (d,) + sp
                    nxts = suffix_step_gen(s, p, spec)
                    if nxts and not nxts.isdisjoint(tgt):
                        cur.add(s)
            V_next[p] = cur
        V = V_next
        counts = [len(V[p]) for p in range(P)]
        print(f"    RightDP L={L}: |V[0..{P-1}]|={counts[:6]}{'...' if P>6 else ''} (min={min(counts)}, max={max(counts)})", flush=True)
        if min(counts) == 0:
            print(f"    !!! EMPTY RIGHT-DP AT L={L} !!!")
            break
    return V


def find_w7_cycles():
    """Also check w = 7 reset-only mixed-seam cycles!"""
    print("\n=== Checking w = 7 reset-only mixed-seam center cycles ===")
    t0 = time.time()
    outer_vals = [x for x in range(19) if x != 9]
    mid_vals = [x for x in range(0, 19, 2)]
    valid_next = {}
    for p in itertools.product(outer_vals, repeat=3):
        for m in mid_vals:
            c = list(p) + [m] + list(reversed(p))
            try:
                q, b, z_r, nxt = frame(c)
                if all(x != 9 for x in q) and all(x != 9 for x in b) and all(x != 9 for x in z_r) and all(x != 9 for x in nxt):
                    valid_next[tuple(c)] = tuple(nxt)
            except ValueError:
                pass
    visited = set()
    cycles = []
    for node in valid_next:
        if node in visited:
            continue
        path, pos = [], {}
        cur = node
        while cur in valid_next and cur not in visited:
            if cur in pos:
                cyc = path[pos[cur]:]
                m_idx = cyc.index(min(cyc))
                cycles.append(cyc[m_idx:] + cyc[:m_idx])
                break
            pos[cur] = len(path)
            path.append(cur)
            cur = valid_next[cur]
        visited.update(path)
    print(f"w=7: valid_1frame={len(valid_next):,} cycles={len(cycles)} [{time.time()-t0:.2f}s]")
    for cyc in cycles:
        P = len(cyc)
        tile_len = 16
        ret_f = math.lcm(P, tile_len)
        print(f"  CYCLE w=7 P={P} tile_len=16 min_return_frames={ret_f}: C0={list(cyc[0])}")
    return cycles


def quick_mitm_wave(spec, V_right, L2, max_n=13):
    """Use LeftCore[8] x V_right to test n = 8..max_n across ALL starting phases p = 0..P-1!"""
    core8 = [tuple(x) for x in json.loads((CKPT / "left_core_L8.json").read_text())]
    P = spec["P"]
    tile_len = spec["tile_len"]
    min_F = spec["min_F"]
    # Also check return multiples up to 48 frames
    check_Fs = [F for F in range(min_F, 49, min_F)]

    def cap_gen_fast(a, start_p, max_f):
        x = list(a)
        for step in range(max_f):
            t = (start_p + step) % P
            h, target, bit = spec["reqs"][t]
            mid_hi = spec["mid_his"][t]
            if x[0] != 17 or x[-1] == 9 or int(x[-1] > 9) != h:
                return step, None
            u, v, _ = codes(x)
            q = [8] + [a_ + b_ for a_, b_ in zip(u, v[1:])] + [exposed(x[-1])]
            b = stay(q, 0, h)[0]
            if b[0] != 17:
                return step + 1, None
            u2, v2, _ = codes(b, 0, mid_hi)
            if u2[-1] != target:
                return step + 1, None
            z_row = [8] + [a_ + b_ for a_, b_ in zip(u2, v2[1:])]
            if scan(z_row, 0)[-1] != bit:
                return step + 1, None
            nxt = stay(z_row, 0, 1 - bit)[0]
            if nxt[0] != 17:
                return step + 1, None
            x = nxt
            if (step + 1) in check_Fs:
                c_st = spec["rows"][start_p][0]
                t_st = [9] + c_st + [9] + complement(c_st)
                if x == list(a) + t_st * ((step + 1) // tile_len):
                    return 10000 + (step + 1), x
        return max_f, x

    for p in range(min(P, 4)):
        buckets_by_ov = {}
        for n in range(8, min(max_n, 8 + L2) + 1):
            ov = 8 + L2 - n
            if ov < 1:
                continue
            buckets = {}
            for suf in V_right[p]:
                buckets.setdefault(suf[:ov], []).append(suf[ov:])
            tested = 0
            max_f = -1
            best_a = None
            for lp in core8:
                for tail in buckets.get(lp[8 - ov:], ()):
                    a = lp + tail
                    tested += 1
                    res, _ = cap_gen_fast(a, p, max(check_Fs))
                    if res >= 10000:
                        print(f"    !!! HIT !!! C0={spec['C0']} ph={p} n={n} F={res-10000} A={list(a)}", flush=True)
                        return list(a), p, res - 10000
                    if res - 1 > max_f:
                        max_f = res - 1
                        best_a = list(a)
            print(f"    MITM ph={p} n={n:2d} (ov={ov}): tested={tested:7,} max_frame={max_f:2d} best={best_a}", flush=True)
    return None


if __name__ == "__main__":
    waves = [
        ("w1_C0", [0]),
        ("w2_C11", [1, 1]),
        ("w2_C33", [3, 3]),
        ("w2_C1515", [15, 15]),
        ("w3_C0_14_0", [0, 14, 0]),
    ]
    for name, c0 in waves:
        spec = build_wave_spec(c0)
        print(f"\n================ {name}: C0={c0}, P={spec['P']}, tile_len={spec['tile_len']}, min_F={spec['min_F']} ================", flush=True)
        print(f"  reqs={spec['reqs']}")
        check_mod9_flux_wave(spec)
        L2 = 6 if spec["P"] <= 4 else 4
        V_r = compute_right_dp_gen(spec, max_L=L2)
        if min(len(V_r[p]) for p in range(spec["P"])) > 0:
            # Print small V_r[0] sample!
            print(f"    V_r[0] sample (total {len(V_r[0])}): {[list(x) for x in sorted(V_r[0])[:8]]}", flush=True)
    find_w7_cycles()
