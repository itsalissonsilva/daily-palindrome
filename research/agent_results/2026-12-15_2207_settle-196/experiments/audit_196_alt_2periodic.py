"""Verify finite 196 avoidance (t = 1..30) of ALL 180 2-periodic targets Alt(a, b) (both even and odd widths >= 4)."""

from __future__ import annotations

from odd_q_explorer import dec_row, dec_step


def is_alt_2periodic(row: tuple[int, ...]) -> tuple[bool, tuple[int, int] | None]:
    if len(row) < 4:
        return False, None
    h = len(row) // 2
    a, b = row[0], row[1]
    if a > 9 or b > 9:
        return False, None
    for i in range(h):
        if row[i] != (a if i % 2 == 0 else b):
            return False, None
    if len(row) % 2 == 1:
        exp_c = a if h % 2 == 0 else b
        if row[h] != exp_c:
            return False, None
    return True, (a, b)


def main() -> None:
    n = 196
    hits = []
    for t in range(1, 31):
        n = dec_step(n)
        r = dec_row(n)
        ok, ab = is_alt_2periodic(r)
        if ok:
            hits.append((t, len(r), ab))
    print(f"196 hits on ANY 2-periodic Alt(a,b) in F (W >= 4) for t = 1..30: {hits}", flush=True)
    assert not hits


if __name__ == "__main__":
    main()
