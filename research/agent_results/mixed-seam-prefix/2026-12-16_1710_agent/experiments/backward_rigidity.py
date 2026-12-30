"""Test exact backward rigidity of the periodic mixed wave I_t under cap(., t).

Question: Suppose at frame t+1, the last M entries of the prefix x_{t+1} equal
the periodic mixed wave W_{t+1} (length M, e.g. M=12 for I_0 or M=24 for I_0^2).
With COMPLETELY FREE left-boundary incoming carries (f_in, F_in, f2_in, F2_in)
and NO left-edge assumption (so valid for EVERY width n >= 1!), which positions
of x_t (length M+1 suffix) are UNIQUELY FORCED to match the wave W_t, and what
non-wave preimages exist?

Also tests multi-frame backward rigidity: if x_K ends in M wave letters (e.g.
M=24 for I_0^2), how many rightmost letters of x_0 are forced to match the wave?
"""
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.mixed_seam import C0, CYCLE, cap, complement, requirement

REQ = [requirement(t) for t in range(8)]
MID_HI = [int(CYCLE[t][2][0] > 9) for t in range(8)]
IT = [[9] + CYCLE[t][0] + [9] + complement(CYCLE[t][0]) for t in range(8)]


def wave_suffix(phase, M):
    """Last M entries of infinite wave ... I_phase I_phase."""
    w = IT[phase % 8]
    reps = (M // 12) + 2
    return (w * reps)[-M:]


def add_suffix_frame(s, cur, t, prefix, force_port_x=False):
    """Exact sound constraints relating length-m suffix `cur` at phase `t`
    to length-(m-1) suffix `nxt` at phase `t+1`, with ALL 4 left-boundary
    incoming carries completely FREE Bool variables!
    Matches suffix_frame_step_fast 100%.
    """
    W = 5
    BV0, BV1, BV10, BV18 = z.BitVecVal(0, W), z.BitVecVal(1, W), z.BitVecVal(10, W), z.BitVecVal(18, W)
    h, target, bit = REQ[t % 8]
    mid_hi = bool(MID_HI[t % 8])
    m = len(cur)

    # Polarity of terminal letter cur[-1]
    if h == 0:
        s.add(z.ULE(cur[-1], z.BitVecVal(8, W)))
    else:
        s.add(z.UGE(cur[-1], BV10))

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

    # 1. First growth on cur (length m): f_in free Bool, hi=False
    f_in = z.Bool(f"{prefix}_fin")
    d_lo, _ = emit_free(cur, f_in)
    d_hi, _ = emit_rev_const(cur, False)
    exp_last = cur[-1] + BV10 if h == 0 else cur[-1] - BV10
    q_raw = [d_lo[j] + d_hi[j - 1] for j in range(1, m)] + [exp_last]
    q = [z.BitVec(f"{prefix}_q{j}", W) for j in range(m)]
    for j in range(m):
        s.add(z.ULE(q[j], BV18), q[j] == q_raw[j])

    # 2. First stay on q (length m): F_in free Bool, hi=h
    F_in = z.Bool(f"{prefix}_Fin")
    g1, _ = emit_free(q, F_in)
    H1, _ = emit_rev_const(q, bool(h))
    b_raw = [g1[j] + H1[j] for j in range(m)]
    b = [z.BitVec(f"{prefix}_b{j}", W) for j in range(m)]
    for j in range(m):
        s.add(z.ULE(b[j], BV18), b[j] == b_raw[j])

    # 3. Second growth on b (length m): f2_in free Bool, hi=mid_hi
    f2_in = z.Bool(f"{prefix}_f2in")
    d2_lo, f2 = emit_free(b, f2_in)
    d2_hi, b2 = emit_rev_const(b, mid_hi)
    s.add(b[m - 1] + z.If(f2[m - 1], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[m - 1], BV10, BV0))
    z_raw = [d2_lo[j] + d2_hi[j - 1] for j in range(1, m)]
    z_row = [z.BitVec(f"{prefix}_z{j}", W) for j in range(m - 1)]
    for j in range(m - 1):
        s.add(z.ULE(z_row[j], BV18), z_row[j] == z_raw[j])

    # 4. Second stay on z_row (length m-1): F2_in free Bool, hi=1-bit
    F2_in = z.Bool(f"{prefix}_F2in")
    g2, F2 = emit_free(z_row, F2_in)
    s.add(F2[m - 2] == z.BoolVal(bool(bit)))
    H2, _ = emit_rev_const(z_row, not bool(bit))
    nxt_raw = [g2[j] + H2[j] for j in range(m - 1)]
    nxt = [z.BitVec(f"{prefix}_nxt{j}", W) for j in range(m - 1)]
    for j in range(m - 1):
        s.add(z.ULE(nxt[j], BV18), nxt[j] == nxt_raw[j])
    return nxt


def test_k_frame_rigidity(K, M, end_phase=0):
    """Given that x_K ends in wave_suffix(end_phase, M), test for EVERY distance
    d = 0..M+K-1 from the right end of x_0 whether x_0[-1-d] MUST equal wave_suffix(end_phase - K, M+K)[-1-d]!
    """
    W = 5
    start_phase = (end_phase - K) % 8
    L0 = M + K
    s = z.SolverFor("QF_BV")
    x0 = [z.BitVec(f"x0_{j}", W) for j in range(L0)]
    for v in x0:
        s.add(z.ULE(v, z.BitVecVal(18, W)))

    cur = x0
    for step in range(K):
        cur = add_suffix_frame(s, cur, (start_phase + step) % 8, f"s{step}")

    target_wave = wave_suffix(end_phase, M)
    assert len(cur) == M
    for j, val in enumerate(target_wave):
        s.add(cur[j] == z.BitVecVal(val, W))

    # First verify the true wave itself is SAT!
    expected_x0 = wave_suffix(start_phase, L0)
    s.push()
    for j, val in enumerate(expected_x0):
        s.add(x0[j] == z.BitVecVal(val, W))
    assert s.check() == z.sat, f"BUG: true wave was UNSAT for K={K}, M={M}!"
    s.pop()

    # Now check each distance d from the right end: can x0[L0 - 1 - d] != expected_x0[L0 - 1 - d]?
    forced = []
    free_examples = {}
    for d in range(L0):
        idx = L0 - 1 - d
        s.push()
        s.add(x0[idx] != z.BitVecVal(expected_x0[idx], W))
        st = s.check()
        if st == z.unsat:
            forced.append(d)
        elif st == z.sat:
            m = s.model()
            val = [m.eval(v).as_long() for v in x0]
            free_examples[d] = (expected_x0[idx], val[idx], val)
        else:
            free_examples[d] = ("unknown", None, None)
        s.pop()

    # Find largest r such that ALL d in 0..r-1 are forced
    r_contig = 0
    while r_contig in forced:
        r_contig += 1
    print(f"K={K:2d} frames, M={M:2d} end-wave (end_ph={end_phase}): "
          f"L0={L0:2d}, forced_rightmost_contig={r_contig:2d}, total_forced={len(forced):2d}/{L0}", flush=True)
    if r_contig < L0 and r_contig in free_examples:
        exp_v, got_v, full_ex = free_examples[r_contig]
        print(f"   First defect at dist d={r_contig} (idx {L0-1-r_contig}): wave={exp_v} vs alt={got_v}", flush=True)
        print(f"   Alt x0 (last {min(16, L0)}): {full_ex[-min(16, L0):]}", flush=True)
        print(f"   Exp x0 (last {min(16, L0)}): {expected_x0[-min(16, L0):]}", flush=True)
    return r_contig, forced, free_examples


if __name__ == "__main__":
    print("=== Testing 1-frame and multi-frame backward rigidity of I_t ===")
    for M in (12, 24):
        for K in (1, 2, 3, 4, 6, 8):
            t0 = time.time()
            test_k_frame_rigidity(K, M, end_phase=0)
            print(f"   [{time.time()-t0:.2f}s]", flush=True)
