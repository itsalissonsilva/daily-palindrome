"""5-Second Z3 Test: Backward Light-Cone Rigidity from X[24][-24:] == TILE * 2!
For ANY physical prefix X[r] at frame r = 23, 22, ..., 12 whose future image reaches
X[24][-24:] == TILE * 2 (with ZERO assumptions on the left columns of X[r], arbitrary carry-in bits!):
  - At r = 23 (1 frame before X[24]): which rightmost columns X[23][L-k] are FORCED to equal
    the exact wave value I_7[(L-k - n) % 12] (or a tiny set of values)?!
  - At r = 22 (2 frames before X[24]): which rightmost columns of X[22] are FORCED?!
  - Even better: check how far backward from X[24][-24:] = TILE*2 the wave is RIGIDLY FORCED!
"""
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.mixed_seam import C0 as W5_C0, CYCLE, cap, finite_prefix, requirement
from research.self_similar_interior import complement

TILE = [9] + list(W5_C0) + [9] + complement(W5_C0)
W = 5
BV0, BV1, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 10, 18)]


def emit_inline(row, lo_bool):
    c = lo_bool
    d_o, c_o = [], []
    for y in row:
        sv = y + z.If(c, BV1, BV0)
        f = z.UGE(sv, BV10)
        d_o.append(z.If(f, sv - BV10, sv))
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_inline(row, hi_bool):
    dr, cr = emit_inline(row[::-1], hi_bool)
    return dr[::-1], cr[::-1]


def compute_true_wave_rows():
    """Compute true exact wave rows X_w[r] at the right tail for r = 0..24 from finite_prefix(1) + TILE*2."""
    # Take finite_prefix(1), run 24 frames to get a genuine physical prefix ending in TILE*2?
    # Wait: finite_prefix(1) does NOT end in TILE*2 at r=24 unless it's a witness,
    # Wait: what IS the exact right suffix of the periodic wave I_t at frame r?
    # At frame r, the wave is I_{r%8} repeated, anchored so that at r=24 (phase 0) the last 24 cols are TILE*2!
    # Wait: each frame appends 1 col on the right! Let's check exact wave suffix alignment using cap on a huge wave prefix!
    # Wait: cap(A, r) works on ANY prefix, and for the periodic wave (CYCLE[r%8]), let's compute the exact tail
    # of T^r(TILE*6) for r = 0..24? No, TILE*6 doesn't have A_0=17, so let's compute the right-end transition
    # directly on 48 columns of TILE*4 with free left carries — or just use research.mixed_seam.CYCLE!
    wave = {}
    for p in range(8):
        # I_p = [9] + CYCLE[p][0] + [9] + CYCLE[(p+4)%8][0] ... check research.mixed_seam!
        pass
    from research.mixed_seam import C0
    C = [list(C0)]
    # Check CYCLE structure
    print("CYCLE[0]:", CYCLE[0])
    print("CYCLE[7]:", CYCLE[7])
    # Compute exact right-aligned wave suffix of length 24 for each frame r = 0..24 by starting with
    # a dummy left prefix of 40 copies of TILE and running the right-only half-step? Wait: just check
    # what exact length-24 suffix at r=23 maps to TILE*2 at r=24 with a 1-frame Z3 SAT query!


def test_backward_cone(num_frames=3, tail_len=24):
    """Build exact right-end suffix transition for `num_frames` ending at r=24 with X[24][-tail_len:] == TILE*2!
    Every frame r -> r+1 maps a suffix of length M to a suffix of length M-1 (since q1[j] uses j-1, z[j] uses j-1)!
    WAIT: in our exact suffix transition (proven in certify_exact_right_boundary.py!), a length-M suffix of X[r]
    determines the length-(M-1) suffix of X[r+1] given 4 free carry-in bits (f1, F1, f2, F2) in {0,1}^4!
    Wait: actually X[r+1] has length len(X[r]) + 1, so:
      len(X[24]) = n + 24. Last `tail_len = 24` cols of X[24] are indices n .. n+23.
      To determine X[24][n .. n+23] (24 cols!), we need X[23][n-1 .. n+22] (24 cols? Wait:
        q1[n .. n+23] needs X[23][n-1 .. n+22] -> 24 cols of X[23] gives 24 cols of q1 -> 24 cols of b_row
        -> 23 cols of z_row (n+1 .. n+23) -> 23 cols of X[24] (n+1 .. n+23)!
      So to cover ALL 24 cols of X[24] (n .. n+23), we need 25 cols of X[23] (n-2 .. n+22)!).
    Let's test `num_frames = 1, 2, 3, 4` frames backward from X[24][n .. n+23] = TILE*2!
    """
    t0 = time.time()
    # Start at r0 = 24 - num_frames. Need M0 = tail_len + num_frames columns in X[r0] to determine tail_len cols of X[24]!
    r0 = 24 - num_frames
    M0 = tail_len + num_frames
    s = z.SolverFor("QF_BV")
    X = [[z.BitVec(f"x_{r0}_{j}", W) for j in range(M0)]]
    for v in X[0]:
        s.add(z.ULE(v, BV18))

    for step in range(num_frames):
        r = r0 + step
        cur = X[step]
        M = len(cur)
        ph = r % 8
        h, target, bit = requirement(ph)
        mid_hi = int(CYCLE[ph][2][0] > 9)
        last = cur[M - 1]
        s.add(last != z.BitVecVal(9, W))
        if h == 0:
            s.add(z.ULT(last, z.BitVecVal(9, W)))
            q_last = last + BV10
        else:
            s.add(z.UGT(last, z.BitVecVal(9, W)))
            q_last = last - BV10

        f_in1 = z.Bool(f"fin1_{r}")
        d_lo1, _ = emit_inline(cur, f_in1)
        d_hi1, _ = emit_rev_inline(cur, z.BoolVal(False))
        # q1_suf has length M: indices 0..M-2 use d_lo1[i+1]+d_hi1[i], index M-1 is q_last
        q1 = [d_lo1[i + 1] + d_hi1[i] for i in range(M - 1)] + [q_last]

        f_in2 = z.Bool(f"fin2_{r}")
        g1, _ = emit_inline(q1, f_in2)
        h1, _ = emit_rev_inline(q1, z.BoolVal(bool(h)))
        b_row = [g1[i] + h1[i] for i in range(M)]

        f_in3 = z.Bool(f"fin3_{r}")
        d_lo2, f2 = emit_inline(b_row, f_in3)
        d_hi2, b2 = emit_rev_inline(b_row, z.BoolVal(bool(mid_hi)))
        s.add(b_row[M - 1] + z.If(f2[M - 1], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[M - 1], BV10, BV0))

        # z_row has length M - 1!
        z_row = [d_lo2[i + 1] + d_hi2[i] for i in range(M - 1)]
        f_in4 = z.Bool(f"fin4_{r}")
        g2, F2 = emit_inline(z_row, f_in4)
        s.add(F2[M - 2] == z.BoolVal(bool(bit)))
        h2, _ = emit_rev_inline(z_row, z.BoolVal(bool(1 - bit)))
        nxt = [g2[i] + h2[i] for i in range(M - 1)]
        X.append(nxt)

    # Pin X[-1] (length tail_len = 24) == TILE * 2!
    for j in range(tail_len):
        s.add(X[-1][j] == z.BitVecVal(TILE[j % 12], W))

    st = s.check()
    assert st == z.sat, f"Backward cone {num_frames} frames unexpectedly {st}!"
    m = s.model()
    sol0 = [m.eval(v, model_completion=True).as_long() for v in X[0]]
    print(f"\n=== BACKWARD CONE {num_frames} FRAMES (r={r0} -> 24, M0={M0} -> {tail_len}) [{time.time()-t0:.2f}s] ===", flush=True)
    print(f"  Sample X[{r0}]: {sol0}", flush=True)
    # Test which columns j of X[0] are UNIQUELY FORCED (can X[0][j] != sol0[j]?)!
    forced = []
    free_cols = []
    for j in range(M0):
        s.push()
        s.add(X[0][j] != z.BitVecVal(sol0[j], W))
        st2 = s.check()
        s.pop()
        if st2 == z.unsat:
            forced.append(j)
        else:
            free_cols.append(j)
    print(f"  UNIQUELY FORCED cols in X[{r0}] ({len(forced)}/{M0}): {forced}", flush=True)
    print(f"  FREE cols in X[{r0}] ({len(free_cols)}/{M0}): {free_cols}", flush=True)
    # Also check how many distinct values the right-most few free cols can take!
    for j in free_cols[-4:]:
        vals = [sol0[j]]
        s.push()
        s.add(X[0][j] != z.BitVecVal(sol0[j], W))
        while len(vals) < 6 and s.check() == z.sat:
            v = s.model().eval(X[0][j], model_completion=True).as_long()
            vals.append(v)
            s.add(X[0][j] != z.BitVecVal(v, W))
        s.pop()
        print(f"    col j={j} (offset -{M0-j} from right): vals={sorted(vals)}{'+' if len(vals)==6 else ''}", flush=True)


if __name__ == "__main__":
    for nf in (1, 2, 3, 4, 6, 8):
        test_backward_cone(num_frames=nf, tail_len=24)
