"""Independently verify the 3 Base-10 `GSGSGSGS` self-reproducing outer half-rows on ACTUAL
SYMMETRIC decimal integers N (using Python exact big-integer `N + int(str(N)[::-1])`)!
Watch T^8, T^16, T^24, ..., T^80(N) reproduce `A0 + B0^k` column-for-column in Base 10!
Also check the exact parity & center-closing behavior of all 3 cycles!
"""

from __future__ import annotations

import json
from pathlib import Path


def row_to_decimal_int(row: list[int]) -> int:
    """Realize ANY valid symmetric row (p_0 >= 1, p_i in 0..18, p_mid even if odd width) as an actual decimal integer N."""
    W = len(row)
    assert row == row[::-1], "Row must be symmetric!"
    assert row[0] >= 1
    digs = [0] * W
    for i in range((W + 1) // 2):
        p = row[i]
        j = W - 1 - i
        if i == j:
            assert p % 2 == 0, "Odd center must be even!"
            digs[i] = p // 2
        else:
            # Put larger half at MSB (index 0 in string = MSB, wait: row[0] is outer pair d_0 + d_{W-1})
            # Ensure MSB >= 1!
            a = min(9, p)
            b = p - a
            if i == 0 and a == 0:
                a, b = b, a
            digs[i] = a
            digs[j] = b
    n = int("".join(str(d) for d in digs))
    # Verify row(n) == row!
    s = str(n)
    assert len(s) == W
    r_check = [int(s[i]) + int(s[W - 1 - i]) for i in range(W)]
    assert r_check == row
    return n


def raw_row(n: int) -> list[int]:
    s = str(n)
    W = len(s)
    return [int(s[i]) + int(s[W - 1 - i]) for i in range(W)]


def main() -> None:
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    data = json.loads((ev_dir / "base10_gsgsgsgs_cycles.json").read_text(encoding="utf-8"))

    for idx, rec in enumerate(data["extracted"]):
        A0 = rec["A0"]
        B0 = rec["B0"]
        scc_sz = rec["scc_size"]
        # Build SYMMETRIC full row: half = A0 + B0 * 12, full = half + half[::-1] (even width!)
        half = A0 + B0 * 12
        full_row = half + half[::-1]
        N = row_to_decimal_int(full_row)
        print(f"\n=== Cycle #{idx+1} (SCC size={scc_sz}, len(A)={len(A0)}, len(B)={len(B0)}, startW={len(full_row)}) ===")

        cur = N
        for cycle_k in range(1, 16):
            sched = ""
            hit_pal = False
            for _ in range(8):
                s = str(cur)
                nxt = cur + int(s[::-1])
                sched += "G" if len(str(nxt)) > len(s) else "S"
                cur = nxt
                sn = str(cur)
                if sn == sn[::-1]:
                    hit_pal = True
            r_cur = raw_row(cur)
            # Measure how many outer columns STILL match `A0 + B0 * 100`!
            target = A0 + B0 * 20
            match_len = 0
            for a, b in zip(r_cur, target):
                if a == b:
                    match_len += 1
                else:
                    break
            # Compute center defect length (distance from center W//2 back to match_len)
            half_W = len(r_cur) // 2
            center_defect = half_W - match_len
            print(
                f"  t={8*cycle_k:3d} W={len(r_cur):3d} sched={sched} hit_pal={str(hit_pal):5s} | "
                f"outer_match={match_len:3d}/{half_W:3d} (center_defect={center_defect:3d})",
                flush=True,
            )
            if sched != "GSGSGSGS":
                break


if __name__ == "__main__":
    main()
