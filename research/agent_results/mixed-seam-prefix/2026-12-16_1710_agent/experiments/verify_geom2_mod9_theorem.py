"""Verify exact mod-9 structural theorem on ALL 15-letter v >= 1 outer shells
for Geometry 2 (alternating_center.py reduced_pair(i, core))!
Also inspect whether ANY shell has a non-mod-9 difference from B_i[0..14],
and compute the exact product formula for the shell counts (1600 and 2560)!
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from research.alternating_center import Exterior, reduced_pair

EV = Path(__file__).resolve().parent.parent / "evidence"


def solve_shells_py(i):
    e_cur = Exterior(i)
    e_nxt = Exterior(1 - i)
    B_cur = e_cur.B[0]
    B_nxt = e_nxt.B[0]
    a, s, carry = ((1, 6, 1), (14, 8, 1))[i]
    target = B_nxt[4:20]
    aHi, aLo = divmod(a, 10)
    c2lo0, in0 = divmod(s + carry, 10)

    shells = set()
    cur = [0] * 15

    def dfs(k, c_lo, c_hi_need, d_hi_prev, c2_lo, c2_hi_need):
        for x in range(19):
            nc_lo, d_lo = divmod(x + c_lo, 10)
            for c_hi_in in (0, 1):
                c_hi_out, d_hi = divmod(x + c_hi_in, 10)
                if c_hi_out != c_hi_need:
                    continue
                qk = (d_lo + aLo + c_hi_need) if k == 0 else (d_lo + d_hi_prev)
                nc2_lo, in_lo = divmod(qk + c2_lo, 10)
                for c2_hi_in in (0, 1):
                    c2_hi_out, in_hi = divmod(qk + c2_hi_in, 10)
                    if c2_hi_out != c2_hi_need:
                        continue
                    if in_lo + in_hi != target[1 + k]:
                        continue
                    cur[k] = x
                    if k == 14:
                        shells.add(tuple(cur))
                    else:
                        dfs(k + 1, nc_lo, c_hi_in, d_hi, nc2_lo, c2_hi_in)

    for c2_hi0 in (0, 1):
        in_hi0 = (s + c2_hi0) % 10
        if in0 + in_hi0 != target[0]:
            continue
        for end in (0, 1):
            dfs(0, aHi, end, 0, c2lo0, c2_hi0)
    return sorted(shells), B_cur[:15]


def main():
    summary = {}
    for i in (0, 1):
        shells, B15 = solve_shells_py(i)
        per_pos = [sorted({sh[k] for sh in shells}) for k in range(15)]
        non_mod9 = [sh for sh in shells if any((sh[k] - B15[k]) % 9 != 0 for k in range(15))]
        prod_card = 1
        for vals in per_pos:
            prod_card *= len(vals)
        print(f"\n=== Phase i={i}: {len(shells)} unique 15-letter shells (B_{i}[0..14]={B15}) ===")
        print(f"  Per-position allowed values:")
        for k in range(15):
            diffs = [v - B15[k] for v in per_pos[k]]
            print(f"    pos {k:2d} (B={B15[k]:2d}): vals={per_pos[k]} diffs={diffs}")
        print(f"  Cartesian product size = {prod_card} vs actual = {len(shells)}")
        print(f"  Shells with ANY non-mod-9 diff from B_{i}[0..14]: {len(non_mod9)}")
        if non_mod9:
            print(f"    Sample non-mod-9: {non_mod9[:5]}")
        summary[i] = {
            "B15": B15, "count": len(shells), "cartesian_prod": prod_card,
            "per_pos": per_pos, "non_mod9_count": len(non_mod9),
            "sample_non_mod9": [list(x) for x in non_mod9[:5]],
        }
    (EV / "geom2_shell_theorem.json").write_text(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
