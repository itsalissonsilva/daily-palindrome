"""Compute exact `Continuum.Flat.St` invariant pool for `Q^(2)_{2m} = (2, 4, ..., 4, 2)`
(G-parent has odd width 2m-1, outer = 11, all entries in {2, 11}, slow 11 = 3 => k in {0, 1, 2, 3})
using the EXACT `Flat.move`, `Flat.mid`, `Flat.init` definitions of `formal/Continuum/FlatTable.lean`!
"""

from __future__ import annotations

from typing import List, Set, Tuple

Frame = Tuple[int, int, int]
St = Tuple[Tuple[Frame, ...], int]


def swap_edge(x: int) -> int:
    if x == 0:
        return 11
    if x == 11:
        return 0
    return x


def strip_next(i: int, q: int, f: Frame) -> List[Tuple[int, Frame]]:
    a, b, h = f
    is_g = h != 10
    lo = 1 if i == 0 else 0
    out: List[Tuple[int, Frame]] = []
    for u in range(lo, 19):
        f_out, l = divmod(u + a, 10)
        for e in (0, 1):
            b2, z = divmod(u + e, 10)
            if b2 == b and ((l + h) if is_g else (l + z)) == q:
                out.append((u, (f_out, e, z if is_g else 10)))
    return out


def flat_next(i: int, q: int, z: int, frames: Tuple[Frame, ...]) -> List[St]:
    if not frames:
        if z <= q + 2 <= z + 11:
            return [((), swap_edge(q + 2 - z))]
        return []
    a = frames[0]
    rest = frames[1:]
    out: List[St] = []
    for u, b in strip_next(i, q, a):
        for v, c in flat_next(i, u, z, rest):
            out.append(((b,) + v, c))
    return out


def flat_mid(z: int, frames: Tuple[Frame, ...]) -> int:
    if not frames:
        return (2 * z - 2) if (1 <= z <= 10) else 19
    a, b, _ = frames[0]
    p = flat_mid(z, frames[1:])
    if p < 19 and (p + a) // 10 == b:
        return 2 * ((p + a) % 10)
    return 19


def check_flat_family(label: str, q0: int, q_set: Tuple[int, ...], max_k: int = 4) -> List[St]:
    init_states = [(tuple((0, 0, 10) for _ in range(k)), 1) for k in range(max_k)]
    pool: Set[St] = set()
    frontier: Set[St] = set()
    for st in init_states:
        frontier.update(flat_next(0, q0, st[1], st[0]))
    while frontier:
        pool |= frontier
        nxt: Set[St] = set()
        for frs, z in frontier:
            for q in q_set:
                nxt.update(flat_next(1, q, z, frs))
        frontier = nxt - pool
    pool_list = sorted(pool, key=lambda s: (len(s[0]), s[0], s[1]))
    bad = [s for s in pool_list if flat_mid(s[1], s[0]) in q_set]
    print(f"  {label:12s}: pool_size={len(pool_list):4d} | bad_center_matches={len(bad)} (sample={bad[:3]})", flush=True)
    return pool_list


def main() -> None:
    print("=== Exact `Continuum.Flat.St` Pool Check ===", flush=True)
    check_flat_family("Q1_{1,10}", 10, (1, 10), max_k=4)
    p2 = check_flat_family("Q2_{2,11}", 11, (2, 11), max_k=4)
    check_flat_family("Q3_{3,12}", 12, (3, 12), max_k=4)
    check_flat_family("Q4_{4,13}", 13, (4, 13), max_k=4)


if __name__ == "__main__":
    main()
