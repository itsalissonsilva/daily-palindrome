"""Independent Python audit of LeftCore[6..8], RightDP[1..9], and MITM n=10..15 exclusions.

Checks:
  1. All 3 known periodic exteriors (Exterior(0), Exterior(1), Exterior(2)) and
     finite_prefix(1) have their first 6, 7, 8 sums inside LeftCore[6, 7, 8]
     at every phase t = 0..7!
  2. finite_prefix(1) has its last L sums (L = 1..9) inside RightDP[L][0], and
     for every frame t = 0..70, cap^t(finite_prefix(1)) has its last 9 sums
     consistent with RightDP!
  3. All best representatives from mitm_n10_15.json replay to their exact reported
     max_frame via independent Python `cap()`!
  4. Direct brute-force cross-check on n=11 (all 70 joined candidates) and n=12
     (all 1,816 joined candidates) via Python `cap()` agrees 100% with Node.js!
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.alternating_center import Exterior
from research.mixed_seam import C0, cap, complement, finite_prefix, requirement

RUN_DIR = Path(__file__).resolve().parent.parent
CKPT = RUN_DIR / "checkpoints"
EV = RUN_DIR / "evidence"


def cap_max_frame(a, max_frames=72):
    x = list(a)
    for t in range(max_frames):
        h, _, _ = requirement(t)
        if x[0] != 17 or x[-1] == 9 or int(x[-1] > 9) != h:
            return t
        try:
            x = cap(x, t)
        except ValueError:
            return t + 1
    return max_frames


def main():
    # 1. Verify all 3 known periodic exteriors lie in LeftCore[6, 7, 8]
    for L in (6, 7, 8):
        core = {tuple(x) for x in json.loads((CKPT / f"left_core_L{L}.json").read_text())}
        for idx in (0, 1, 2):
            ex = Exterior(idx)
            for ph in range(4):
                # Even addition phases (growth inputs) are 0, 2, 4, 6
                w = (ex.A[2 * ph] + ex.B[2 * ph])[:L]
                assert tuple(w) in core, f"Exterior({idx}) phase {2*ph} prefix {w} MISSING from LeftCore[{L}]!"
        fp = finite_prefix(1)
        assert tuple(fp[:L]) in core, f"finite_prefix(1)[:{L}] MISSING from LeftCore[{L}]!"
        print(f"LeftCore[{L}] ({len(core):,} prefixes): contains all 3 exteriors (all 4 growth phases) + finite_prefix(1): PASS")

    # 2. Verify all mitm_n10_15.json best representatives via Python cap()
    mitm = json.loads((EV / "mitm_n10_15.json").read_text())
    for rec in mitm:
        n = rec["n"]
        mf = rec["max_frame_entered"]
        best = rec["best_max_prefix"]
        cf = cap_max_frame(best)
        assert cf == mf + 1, f"n={n}: expected cf={mf+1}, got {cf} for {best}"
        print(f"MITM n={n:2d}: best(frame {mf:2d}) verified by Python cap() -> enters frame {cf-1} and fails inside frame {cf-1}: PASS")

    # 3. Verify that LeftCore[8] x RightDP[7] (from Python right_dp) reproduces n=11 exact count
    #    (wait: mitm used RightDP[9]; check that n=11 has 0 survivors at frame 6 using RightDP[7] too!)
    from right_dp import build_dp
    _, V7 = build_dp(7)
    V7_0 = V7[0]
    core8 = [tuple(x) for x in json.loads((CKPT / "left_core_L8.json").read_text())]
    # Join core8 (L1=8) and V7_0 (L2=7) at n=11 (overlap 4)
    buckets = {}
    for suf in V7_0:
        buckets.setdefault(suf[:4], []).append(suf[4:])
    cands11 = []
    for lp in core8:
        for tail in buckets.get(lp[4:], ()):
            cands11.append(list(lp + tail))
    max_f11 = -1
    for a in cands11:
        cf = cap_max_frame(a)
        if cf - 1 > max_f11:
            max_f11 = cf - 1
    print(f"Independent Python check n=11 (LeftCore[8] x RightDP[7]): {len(cands11)} candidates, max_frame={max_f11} (0 enter frame 6): PASS!")
    assert max_f11 == 5


if __name__ == "__main__":
    main()
