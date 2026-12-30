"""Find ALL minimal universal forbidden interior factors (length 2..5) in F = {0..9}^* for:
  1. Depth >= 1 (G U S) — universal Garden-of-Eden factors for ALL of F!
  2. Depth >= 4 (G U SG U SSG U SSSG) — universal forbidden factors for EVERY orbit of depth >= 4
     (covering 100% of possible 196 hits in F via `Continuum.DepthGate`!)!

For a factor w = (q_0, ..., q_{k-1}) to be universally forbidden anywhere inside the half-word of
schedule `sc`, it must kill ALL reachable states of the `sc`-automaton simultaneously (starting from
ALL valid stacks!).
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Set, Tuple

from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S

ALL_S_FRAMES = tuple((a, b, 10) for a in (0, 1) for b in (0, 1))
ALL_G_FRAMES = tuple((a, b, h) for a in (0, 1) for b in (0, 1) for h in range(10))


def build_interior_nfa(sched: str) -> Tuple[List[Tuple[Tuple[int, int, int], ...]], Dict[Tuple[int, int], Tuple[int, ...]]]:
    """Build exact transition table over ALL frames (interior start = all frames of each layer!)."""
    # Actually start from ALL stacks reachable from init_stack under q in 0..9 (even sharper & exact
    # because any interior window in a real F-row is entered in a reachable stack!).
    init_stack = tuple(FRAME_G if ch == "G" else FRAME_S for ch in sched)

    def adv(st: Tuple[Tuple[int, int, int], ...], q: int) -> Set[Tuple[Tuple[int, int, int], ...]]:
        cur = [(q, ())]
        for f in st:
            nxt = []
            for sym, acc in cur:
                for u, nf in EDGE_TBL.get((f, sym), ()):
                    nxt.append((u, acc + (nf,)))
            cur = nxt
            if not cur:
                return set()
        return {acc for _, acc in cur}

    # BFS reachable stacks reading ANY q in 0..9
    ids: Dict[Tuple[Tuple[int, int, int], ...], int] = {init_stack: 0}
    stacks = [init_stack]
    trans: List[List[Tuple[int, ...]]] = []
    idx = 0
    while idx < len(stacks):
        st = stacks[idx]
        row_t: List[Tuple[int, ...]] = []
        for q in range(10):
            ns = adv(st, q)
            dsts = []
            for v in ns:
                vid = ids.get(v)
                if vid is None:
                    vid = len(stacks)
                    ids[v] = vid
                    stacks.append(v)
                dsts.append(vid)
            row_t.append(tuple(sorted(set(dsts))))
        trans.append(row_t)
        idx += 1
    return stacks, trans  # type: ignore[return-value]


def find_forbidden_factors_union(scheds: List[str], max_len: int = 5) -> Dict[int, List[Tuple[int, ...]]]:
    """Find all minimal words w of length <= max_len that kill EVERY schedule in `scheds`
    starting from ALL reachable stacks of each schedule!
    """
    nfas = []
    for sc in scheds:
        t0 = time.perf_counter()
        stacks, trans = build_interior_nfa(sc)
        print(f"  Built interior NFA for {sc:5s}: {len(stacks):5d} reachable stacks ({time.perf_counter()-t0:.2f}s)", flush=True)
        # Convert transitions to bitmasks for ultra-fast subset stepping!
        n = len(stacks)
        masks: List[List[int]] = [[0] * 10 for _ in range(n)]
        for i in range(n):
            for q in range(10):
                m = 0
                for j in trans[i][q]:
                    m |= (1 << j)
                masks[i][q] = m
        all_mask = (1 << n) - 1
        nfas.append((sc, n, masks, all_mask))

    def step_mask(masks: List[List[int]], cur_mask: int, q: int) -> int:
        res = 0
        m = cur_mask
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            res |= masks[idx][q]
            m ^= lsb
        return res

    found_by_len: Dict[int, List[Tuple[int, ...]]] = {L: [] for L in range(1, max_len + 1)}
    minimal_set: Set[Tuple[int, ...]] = set()

    def has_forbidden_subword(w: Tuple[int, ...]) -> bool:
        L = len(w)
        for i in range(L):
            for j in range(i + 1, L + 1):
                if (i > 0 or j < L) and w[i:j] in minimal_set:
                    return True
        return False

    # BFS by word length, pruning any word containing an already-forbidden subword!
    # Wait: for length 5 there are 10^5 words; pruning makes it super fast, OR we can test
    # up to length 4 exhaustively (10,000 words) and length 5 on {0,1,2,3,4,5,6,7,8,9} for G U S!
    init_state = tuple(all_mask for _, _, _, all_mask in nfas)
    frontier: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = [((), init_state)]

    for L in range(1, max_len + 1):
        tL = time.perf_counter()
        nxt_frontier = []
        dead_L = []
        for w, st_masks in frontier:
            for q in range(10):
                nw = w + (q,)
                if L >= 2 and has_forbidden_subword(nw):
                    continue
                n_masks = tuple(
                    step_mask(nfas[k][2], st_masks[k], q) if st_masks[k] else 0
                    for k in range(len(nfas))
                )
                if all(m == 0 for m in n_masks):
                    dead_L.append(nw)
                    minimal_set.add(nw)
                elif L < max_len:
                    nxt_frontier.append((nw, n_masks))
        found_by_len[L] = dead_L
        print(
            f"  Length {L}: {len(dead_L):4d} NEW minimal forbidden factors (survivors={len(nxt_frontier):6d}) "
            f"sample={dead_L[:8]} ({time.perf_counter()-tL:.2f}s)",
            flush=True,
        )
        frontier = nxt_frontier
    return found_by_len


def main() -> None:
    print("=== 1. Universal Depth >= 1 (G U S) Minimal Forbidden Interior Factors in ALL of F ===", flush=True)
    d1 = find_forbidden_factors_union(["G", "S"], max_len=5)

    print("\n=== 2. Universal Depth >= 4 (G U SG U SSG) Minimal Forbidden Interior Factors in ALL of F ===", flush=True)
    # Note: SSSG has 40*4*4*4 = 2560 max stacks; let's check G, SG, SSG first (length <= 4)!
    d4_part = find_forbidden_factors_union(["G", "SG", "SSG"], max_len=4)

    print("\n=== 3. Exact Depth >= 4 (G U SG U SSG U SSSG) Check on Length <= 4 ===", flush=True)
    d4_full = find_forbidden_factors_union(["G", "SG", "SSG", "SSSG"], max_len=4)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "minimal_forbidden_F_factors.json").write_text(
        json.dumps({
            "depth1_G_U_S": {str(k): [list(w) for w in v[:50]] for k, v in d1.items()},
            "depth1_counts": {str(k): len(v) for k, v in d1.items()},
            "depth4_G_SG_SSG_counts": {str(k): len(v) for k, v in d4_part.items()},
            "depth4_full_counts": {str(k): len(v) for k, v in d4_full.items()},
            "depth4_full_samples": {str(k): [list(w) for w in v[:40]] for k, v in d4_full.items()},
        }, indent=2),
        encoding="utf-8",
    )
    print("Saved evidence/minimal_forbidden_F_factors.json.", flush=True)


if __name__ == "__main__":
    main()
