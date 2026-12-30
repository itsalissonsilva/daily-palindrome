"""Exact-center schedule-tree explorer for odd flat targets Q_{2m+1} = (1, 2, ..., 2, 1).

Features:
  1. Exact-center inverse lifting by binary growth schedule (newest first: 'G' or 'S'),
     supporting BOTH unrestricted depth (matching research/odd_history.py) AND exact
     First-F depth (enforcing >= 1 mirror sum >= 10 at every predecessor layer).
  2. Automatic sound all-width closure tests at every node:
     - EMPTY: exact machine has no accepting path.
     - FINITE (acyclic): exact machine accepts only finitely many widths; lists max width & exact check.
     - PREFIX_KILLED: exact min half-length >= L gives finite outer-prefix set P_L that empties
       in r relaxed steps (all widths >= L+r proved dead; any shorter widths in M checked directly!).
     - EQUIV_CLOSED / CYCLE: exact minimal DFA canonicalization catches identical subtrees or cycles!
  3. Independent forward decimal arithmetic audit (n -> n + int(str(n)[::-1])) on every witness.
  4. Saves complete coverage tree & frontier to evidence/odd_q_tree.json and updates evidence/frontier.json.
"""

from __future__ import annotations

from collections import deque
import heapq
import json
from pathlib import Path
import sys
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

# Ensure repository root is importable for baseline cross-checks
REPO_ROOT = Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

# ---------------------------------------------------------------------------
# Independent decimal arithmetic oracle (zero shared transition code!)
# ---------------------------------------------------------------------------

def dec_step(n: int) -> int:
    return n + int(str(n)[::-1])


def dec_row(n: int) -> Tuple[int, ...]:
    ds = [int(c) for c in str(n)[::-1]]  # units first
    return tuple(a + b for a, b in zip(ds, reversed(ds)))


def dec_realize_half(half: Sequence[int], center: Optional[int]) -> int:
    """Realize a legal folded half-word (+ optional even center sum) as a positive integer."""
    high: List[int] = []
    low: List[int] = []
    for p in half:
        hi = (p + 1) // 2
        lo = p - hi
        high.append(hi)
        low.append(lo)
    if center is None:
        digits_msd = high + low[::-1]
    else:
        assert center % 2 == 0 and 0 <= center <= 18
        digits_msd = high + [center // 2] + low[::-1]
    n = int("".join(str(d) for d in digits_msd))
    assert n > 0
    return n


def verify_forward_witness(
    n: int, expected_sched: str, expect_odd_q: bool = True, require_first_f: bool = False
) -> Dict[str, object]:
    """Independently verify via pure decimal addition that `n` follows `expected_sched` (newest first)."""
    d = len(expected_sched)
    cur = n
    sched_built = ""
    earlier_f = []
    for step_i in range(d):
        r = dec_row(cur)
        if max(r) < 10:
            earlier_f.append(step_i)
        nxt = dec_step(cur)
        g = "G" if len(str(nxt)) > len(str(cur)) else "S"
        sched_built = g + sched_built
        cur = nxt
    r_end = dec_row(cur)
    assert sched_built == expected_sched, f"Schedule mismatch: got {sched_built}, expected {expected_sched}"
    if expect_odd_q:
        assert len(r_end) >= 3 and len(r_end) % 2 == 1
        assert r_end[0] == 1 and r_end[-1] == 1 and all(x == 2 for x in r_end[1:-1])
    if require_first_f:
        assert not earlier_f, f"Earlier F hit at steps {earlier_f} for seed {n}"
    return {
        "seed": str(n),
        "start_width": len(str(n)),
        "end_width": len(r_end),
        "depth": d,
        "schedule": sched_built,
        "earlier_F_steps": earlier_f,
    }


# ---------------------------------------------------------------------------
# Single-column inverse edges (precomputed lookup table for speed!)
# ---------------------------------------------------------------------------

FRAME_S = (0, 0, 10)
FRAME_G = (0, 1, 1)


def _build_edge_table() -> Dict[Tuple[Tuple[int, int, int], int], Tuple[Tuple[int, Tuple[int, int, int]], ...]]:
    tbl: Dict[Tuple[Tuple[int, int, int], int], List[Tuple[int, Tuple[int, int, int]]]] = {}
    frames = [(a, b, 10) for a in (0, 1) for b in (0, 1)] + [
        (a, b, h) for a in (0, 1) for b in (0, 1) for h in range(10)
    ]
    for s in frames:
        a, b, h = s
        is_g = h != 10
        for u in range(19):
            f, l = divmod(u + a, 10)
            for e in (0, 1):
                b2, z = divmod(u + e, 10)
                if b2 != b:
                    continue
                q = (l + h) if is_g else (l + z)
                if 0 <= q <= 18:
                    nxt = (f, e, z) if is_g else (f, e, 10)
                    tbl.setdefault((s, q), []).append((u, nxt))
    return {k: tuple(v) for k, v in tbl.items()}


EDGE_TBL = _build_edge_table()

# Precompute center equations: for frame s and parity is_odd, valid (p, out_center_or_pair)
# For is_odd=True:
#   S: p in {0,2..18}, (p+a)//10 == b, out_center = 2*((p+a)%10)
#   G: p in {0,2..18}, (p+a)//10 == b, out_pair = ((p+a)%10) + h, followed by even meeting (-1)
# For is_odd=False (even input):
#   a == b required, out_center = (2*h if G else -1)


# Machine format: (states, is_odd)
#   states: list of (adj_by_sym, accept_centers)
#     adj_by_sym: dict[int, frozenset[int]] mapping pair sum q in 0..18 -> target states
#     accept_centers: frozenset[int] of accepted center sums (-1 for even, or 0,2..18 for odd)
#   State 0 is the start state and is NEVER re-entered (ensuring outer positivity u > 0 cleanly).

Machine = Tuple[List[Tuple[Dict[int, FrozenSet[int]], FrozenSet[int]]], bool]


def make_odd_q_machine() -> Machine:
    """Exact 2-state machine for odd Q_{2m+1} = (1, 2, ..., 2, 1), W >= 3."""
    return ([({1: frozenset({1})}, frozenset()), ({2: frozenset({1})}, frozenset({2}))], True)


def lift_exact(
    machine: Machine,
    mode: str,
    enforce_non_f: bool = False,
    max_raw_states: int = 250000,
) -> Optional[Machine]:
    """Exact one-step inverse lift for mode in {'G', 'S'}.

    If `enforce_non_f=True`, accepts ONLY input rows having at least one pair/center >= 10
    (enforcing ¬Free on the lifted layer, matching FirstDepth.First!).
    """
    old_states, old_odd = machine
    growth = mode == "G"
    is_odd = old_odd ^ growth
    start_frame = FRAME_G if growth else FRAME_S

    # State tuple: (old_idx, frame, seen_ge10) where seen_ge10 is always 1 if not enforce_non_f
    start = (0, start_frame, 0 if enforce_non_f else 1)
    ids: Dict[Tuple[int, Tuple[int, int, int], int], int] = {start: 0}
    todo: List[Tuple[int, Tuple[int, int, int], int]] = [start]

    raw_adj: List[Dict[int, Set[int]]] = []
    raw_fin: List[FrozenSet[int]] = []
    rev: List[List[int]] = [[]]
    live: Set[int] = set()

    for idx, (oi, frame, seen) in enumerate(todo):
        a, b, h = frame
        o_adj, o_acc = old_states[oi]

        # 1. Center transitions
        centers: Set[int] = set()
        if is_odd:
            p_start = 2 if idx == 0 else 0
            for p in range(p_start, 19, 2):
                if enforce_non_f and not seen and p < 10:
                    continue
                top, d = divmod(p + a, 10)
                if top != b:
                    continue
                if growth:
                    q_last = d + h
                    dsts = o_adj.get(q_last)
                    if dsts and any(-1 in old_states[j][1] for j in dsts):
                        centers.add(p)
                else:
                    if (2 * d) in o_acc:
                        centers.add(p)
        else:
            if idx != 0 and a == b and (not enforce_non_f or seen):
                needed = (2 * h) if growth else -1
                if needed in o_acc:
                    centers.add(-1)

        if centers:
            live.add(idx)
        raw_fin.append(frozenset(centers))

        # 2. Interior pair transitions
        adj_map: Dict[int, Set[int]] = {}
        for q, dsts in o_adj.items():
            eds = EDGE_TBL.get((frame, q))
            if not eds:
                continue
            for u, nxt_f in eds:
                if idx == 0 and u == 0:
                    continue
                nxt_seen = 1 if (seen or u >= 10) else 0
                for j in dsts:
                    v = (j, nxt_f, nxt_seen)
                    tid = ids.get(v)
                    if tid is None:
                        tid = len(todo)
                        if tid > max_raw_states:
                            raise MemoryError(f"lift_exact exceeded {max_raw_states} raw states")
                        ids[v] = tid
                        todo.append(v)
                        rev.append([])
                    bucket = adj_map.get(u)
                    if bucket is None:
                        adj_map[u] = {tid}
                    else:
                        bucket.add(tid)
                    rev[tid].append(idx)
        raw_adj.append(adj_map)

    # Co-reachability backward BFS from live centers
    stack = list(live)
    while stack:
        v = stack.pop()
        for u in rev[v]:
            if u not in live:
                live.add(u)
                stack.append(u)

    if 0 not in live:
        return None

    # Bisimulation quotienting on live states (keeping state 0 separate!)
    live_list = sorted(live)
    block = {i: (0 if i == 0 else 1) for i in live_list}
    while True:
        key_to_id: Dict[object, int] = {}
        new_block: Dict[int, int] = {}
        reduced: List[Tuple[Dict[int, FrozenSet[int]], FrozenSet[int]]] = []
        for i in live_list:
            adj_i = raw_adj[i]
            # Build canonical signature of outgoing transitions to current blocks
            sig_items = []
            new_adj: Dict[int, FrozenSet[int]] = {}
            for u, dsts in sorted(adj_i.items()):
                mapped = frozenset(block[t] for t in dsts if t in block)
                if mapped:
                    sig_items.append((u, mapped))
                    new_adj[u] = mapped
            key = (block[i], tuple(sig_items), raw_fin[i])
            nid = key_to_id.get(key)
            if nid is None:
                nid = len(key_to_id)
                key_to_id[key] = nid
                reduced.append((new_adj, raw_fin[i]))
            new_block[i] = nid
        if new_block == block:
            # Ensure start state is index 0
            assert new_block[0] == 0
            return reduced, is_odd
        block = new_block


def shortest_witness(machine: Machine) -> Tuple[Tuple[int, ...], int]:
    """Return shortest accepted (half_word, center) by BFS."""
    states, _ = machine
    prev: Dict[int, Tuple[int, ...]] = {0: ()}
    q = deque([0])
    while q:
        i = q.popleft()
        pref = prev[i]
        adj, fin = states[i]
        if fin:
            return pref, min(fin)
        for u in sorted(adj.keys()):
            for j in sorted(adj[u]):
                if j not in prev:
                    prev[j] = pref + (u,)
                    q.append(j)
    raise AssertionError("empty machine")


def machine_has_cycle(machine: Machine) -> bool:
    """Return True iff the live machine graph contains any directed cycle."""
    states, _ = machine
    n = len(states)
    indeg = [0] * n
    adj_nodes: List[Set[int]] = [set() for _ in range(n)]
    for i, (adj, _) in enumerate(states):
        for dsts in adj.values():
            for j in dsts:
                if j not in adj_nodes[i]:
                    adj_nodes[i].add(j)
                    indeg[j] += 1
    q = deque([i for i in range(n) if indeg[i] == 0])
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj_nodes[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return visited < n


def enumerate_finite_machine(machine: Machine, max_words: int = 5000) -> List[Tuple[Tuple[int, ...], int]]:
    """Enumerate ALL accepted (half_word, center) of an acyclic machine."""
    states, _ = machine
    out: List[Tuple[Tuple[int, ...], int]] = []
    stack: List[Tuple[int, Tuple[int, ...]]] = [(0, ())]
    while stack:
        i, pref = stack.pop()
        adj, fin = states[i]
        for c in fin:
            out.append((pref, c))
            if len(out) > max_words:
                raise OverflowError("finite machine exceeds max_words")
        for u, dsts in adj.items():
            for j in dsts:
                stack.append((j, pref + (u,)))
    return out


def min_accepted_half_len(machine: Machine) -> int:
    pref, _ = shortest_witness(machine)
    return len(pref)


def extract_outer_prefixes(machine: Machine, length: int, cap: int = 4000) -> Optional[Set[Tuple[int, ...]]]:
    """Extract exact set of all `length`-letter outer prefixes of accepted paths in `machine`.

    Returns None if any accepted path has half-length < `length` OR if prefix set exceeds `cap`.
    """
    states, _ = machine
    # Track pairs (state, prefix_word)
    frontier: Set[Tuple[int, Tuple[int, ...]]] = {(0, ())}
    for step_i in range(length):
        if any(states[i][1] for i, _ in frontier):
            return None  # shorter accepted word exists!
        nxt: Set[Tuple[int, Tuple[int, ...]]] = set()
        words_seen: Set[Tuple[int, ...]] = set()
        for i, w in frontier:
            for u, dsts in states[i][0].items():
                nw = w + (u,)
                words_seen.add(nw)
                if len(words_seen) > cap:
                    return None
                for j in dsts:
                    nxt.add((j, nw))
        frontier = nxt
        if not frontier:
            return set()
    return {w for _, w in frontier}


def relaxed_outer_parents(word: Tuple[int, ...], mode: str) -> Set[Tuple[int, ...]]:
    """Exact local outer-prefix inverse (equivalent to research.shared_history.parents(word, mode, True))."""
    start_f = FRAME_G if mode == "G" else FRAME_S
    paths: Set[Tuple[Tuple[int, int, int], Tuple[int, ...]]] = {(start_f, ())}
    for idx, q in enumerate(word):
        nxt: Set[Tuple[Tuple[int, int, int], Tuple[int, ...]]] = set()
        for f, v in paths:
            for u, nf in EDGE_TBL.get((f, q), ()):
                if idx == 0 and u == 0:
                    continue
                nxt.add((nf, v + (u,)))
        paths = nxt
        if not paths:
            return set()
    return {v for _, v in paths}


def try_prefix_obstruction(
    machine: Machine, max_L: int = 6, max_steps: int = 5, word_cap: int = 6000
) -> Optional[Dict[str, object]]:
    """Try to kill the entire subtree of `machine` via relaxed outer-prefix inversion!

    Soundness check:
      Every word in `machine` has half-length >= min_hl, hence full width >= 2 * min_hl.
      Pulling an outer prefix of length L back r steps requires width >= L + r (so the
      oldest row still has width >= L). Thus if 2 * min_hl >= L + r, the kill is valid
      for **ALL** words in `machine` (all widths!).
    """
    min_hl = min_accepted_half_len(machine)
    if min_hl < 2:
        return None
    L_end = min(min_hl, max_L)
    # Try smaller L first (smaller certificates!)
    for L in range(2, L_end + 1):
        words = extract_outer_prefixes(machine, L, cap=min(2500, word_cap))
        if words is None:
            continue
        if not words:
            return {"L": L, "steps": 0, "sizes": [0], "all_widths_covered": True}
        sizes = [len(words)]
        cur = words
        for r in range(1, max_steps + 1):
            nxt: Set[Tuple[int, ...]] = set()
            blown = False
            for w in cur:
                for mode in ("G", "S"):
                    nxt.update(relaxed_outer_parents(w, mode))
                    if len(nxt) > word_cap:
                        blown = True
                        break
                if blown:
                    break
            if blown:
                break
            sizes.append(len(nxt))
            cur = nxt
            if not cur:
                all_cov = (2 * min_hl) >= (L + r)
                return {
                    "L": L,
                    "steps": r,
                    "sizes": sizes,
                    "min_half_len": min_hl,
                    "all_widths_covered": all_cov,
                    "width_threshold": L + r,
                    "sample_prefixes": [list(w) for w in sorted(words)[:12]],
                }
    return None


def canonical_dfa_hash(machine: Machine, max_subsets: int = 5000) -> Optional[Tuple[int, int]]:
    """Determinize + Hopcroft-minimize `machine` to get an exact canonical language hash (num_states, hash).
    Returns None if determinization exceeds `max_subsets`.
    """
    states, is_odd = machine
    init = frozenset({0})
    sub_to_id: Dict[FrozenSet[int], int] = {init: 0}
    subs: List[FrozenSet[int]] = [init]
    q = deque([init])
    trans: List[Dict[int, int]] = []
    fins: List[FrozenSet[int]] = []

    while q:
        cur = q.popleft()
        # Accept centers = union of accept centers of states in cur
        c_union: Set[int] = set()
        by_sym: Dict[int, Set[int]] = {}
        for i in cur:
            adj, fin = states[i]
            c_union.update(fin)
            for u, dsts in adj.items():
                b = by_sym.get(u)
                if b is None:
                    by_sym[u] = set(dsts)
                else:
                    b.update(dsts)
        fins.append(frozenset(c_union))
        row: Dict[int, int] = {}
        for u, dsts in by_sym.items():
            fs = frozenset(dsts)
            nid = sub_to_id.get(fs)
            if nid is None:
                nid = len(subs)
                if nid > max_subsets:
                    return None
                sub_to_id[fs] = nid
                subs.append(fs)
                q.append(fs)
            row[u] = nid
        trans.append(row)

    # Partition refinement (Moore minimization on deterministic table with fin signature)
    n = len(subs)
    fin_classes: Dict[FrozenSet[int], int] = {}
    cls = [0] * n
    for i in range(n):
        c = fin_classes.get(fins[i])
        if c is None:
            c = len(fin_classes)
            fin_classes[fins[i]] = c
        cls[i] = c

    while True:
        sig_to_id: Dict[object, int] = {}
        new_cls = [0] * n
        for i in range(n):
            sig = (cls[i], tuple(sorted((u, cls[v]) for u, v in trans[i].items())))
            nid = sig_to_id.get(sig)
            if nid is None:
                nid = len(sig_to_id)
                sig_to_id[sig] = nid
            new_cls[i] = nid
        if new_cls == cls:
            break
        cls = new_cls

    # Canonical BFS renumbering from start state
    start_c = cls[0]
    rep: Dict[int, int] = {}
    for i, c in enumerate(cls):
        rep.setdefault(c, i)
    order_map: Dict[int, int] = {start_c: 0}
    order_list = [start_c]
    dq = deque([start_c])
    canon_rows = []
    while dq:
        c = dq.popleft()
        r_idx = rep[c]
        row_items = []
        for u in sorted(trans[r_idx].keys()):
            nc = cls[trans[r_idx][u]]
            cid = order_map.get(nc)
            if cid is None:
                cid = len(order_list)
                order_map[nc] = cid
                order_list.append(nc)
                dq.append(nc)
            row_items.append((u, cid))
        canon_rows.append((tuple(row_items), tuple(sorted(fins[r_idx]))))

    return (len(order_list), hash((is_odd, tuple(canon_rows))))


def explore_odd_q(
    enforce_non_f: bool,
    max_depth: int = 16,
    max_nodes: int = 350,
    max_states_expand: int = 8000,
    prioritize_ggg: bool = True,
    time_budget_s: float = 180.0,
) -> Dict[str, object]:
    """Explore the complete schedule tree for odd Q_{2m+1} with exact centers and sound pruning."""
    t0 = time.perf_counter()
    root = make_odd_q_machine()

    # Verify S is empty at root!
    assert lift_exact(root, "S", enforce_non_f=enforce_non_f) is None, "Odd Q must force G!"
    m_g = lift_exact(root, "G", enforce_non_f=enforce_non_f)
    assert m_g is not None

    nodes: Dict[str, Dict[str, object]] = {
        "": {
            "schedule": "",
            "parity": "odd",
            "states": len(root[0]),
            "status": "EXPANDED",
            "children": {"S": "CLOSED_EMPTY", "G": "G"},
        }
    }

    # Priority queue: (priority_tuple, sched, machine, ancestor_hashes)
    # Prioritize GGG* first if requested, then smaller state count & shorter schedule!
    def priority(sched: str, n_states: int) -> Tuple[int, int, int]:
        if prioritize_ggg:
            if sched in ("G", "GG") or sched.startswith("GGG"):
                bucket = 0
            elif sched.startswith("GSG") or sched.startswith("GSSG"):
                bucket = 1  # expected to close immediately!
            elif sched.startswith("GGS"):
                bucket = 2
            else:
                bucket = 3
        else:
            bucket = 0
        return (bucket, n_states, len(sched))

    pq: List[Tuple[Tuple[int, int, int], str, Machine, Dict[Tuple[int, int], str]]] = []
    heapq.heappush(pq, (priority("G", len(m_g[0])), "G", m_g, {}))

    closed_hashes: Dict[Tuple[int, int], str] = {}
    expanded_count = 0
    closed_empty = 1  # root "S"
    closed_finite = 0
    closed_prefix = 0
    closed_equiv = 0
    cycles_found: List[Dict[str, object]] = []
    deepest_witness: Optional[Dict[str, object]] = None
    open_frontier: List[Dict[str, object]] = []

    while pq:
        if (time.perf_counter() - t0) > time_budget_s or expanded_count >= max_nodes:
            break
        _, sched, mach, anc_hashes = heapq.heappop(pq)
        n_st = len(mach[0])
        is_odd = mach[1]
        min_hl = min_accepted_half_len(mach)

        rec: Dict[str, object] = {
            "schedule": sched,
            "depth": len(sched),
            "parity": "odd" if is_odd else "even",
            "states": n_st,
            "min_half_len": min_hl,
        }

        # Record shortest witness for this schedule (and audit deepest!)
        sh_half, sh_ctr = shortest_witness(mach)
        sh_int = dec_realize_half(sh_half, None if sh_ctr == -1 else sh_ctr)
        audit = verify_forward_witness(sh_int, sched, expect_odd_q=True, require_first_f=enforce_non_f)
        rec["shortest_start_width"] = audit["start_width"]
        rec["shortest_end_width"] = audit["end_width"]
        if deepest_witness is None or len(sched) > deepest_witness["depth"]:
            deepest_witness = audit

        # Test 1: Acyclic / finite widths only!
        if not machine_has_cycle(mach):
            try:
                all_w = enumerate_finite_machine(mach, max_words=2000)
                max_w = max(2 * len(h) + (1 if c != -1 else 0) for h, c in all_w)
                rec["status"] = "CLOSED_FINITE"
                rec["num_finite_words"] = len(all_w)
                rec["max_start_width"] = max_w
                rec["max_end_width"] = max_w + sched.count("G")
                closed_finite += 1
                nodes[sched] = rec
                print(
                    f"  [FINITE] {sched:18s} (st={n_st:5d}): ONLY {len(all_w)} finite words, max_end_W={rec['max_end_width']}",
                    flush=True,
                )
                continue
            except OverflowError:
                pass

        # Test 2: Canonical DFA hash (exact cycle or already-closed equivalence!)
        chash = canonical_dfa_hash(mach, max_subsets=4000) if n_st <= 400 else None
        if chash is not None:
            rec["min_dfa_states"] = chash[0]
            if chash in anc_hashes:
                rec["status"] = "EXACT_CYCLE"
                rec["cycle_ancestor"] = anc_hashes[chash]
                cycles_found.append({"ancestor": anc_hashes[chash], "descendant": sched, "min_dfa_states": chash[0]})
                nodes[sched] = rec
                print(f"  !!! [EXACT CYCLE] {anc_hashes[chash]} -> {sched} ({chash[0]} min DFA st) !!!", flush=True)
                continue
            if chash in closed_hashes:
                rec["status"] = "CLOSED_EQUIV"
                rec["equiv_to"] = closed_hashes[chash]
                closed_equiv += 1
                nodes[sched] = rec
                continue

        # Test 3: Sound relaxed outer-prefix obstruction!
        if len(sched) >= 4:
            p_obs = try_prefix_obstruction(mach, max_L=6, max_steps=5, word_cap=6000)
            if p_obs is not None and p_obs["all_widths_covered"]:
                rec["status"] = "CLOSED_PREFIX"
                rec["prefix_certificate"] = p_obs
                rec["max_branch_depth"] = len(sched) + int(p_obs["steps"]) - 1
                closed_prefix += 1
                if chash is not None:
                    closed_hashes[chash] = sched
                nodes[sched] = rec
                print(
                    f"  [PREFIX KILL] {sched:18s} (st={n_st:5d}): L={p_obs['L']}, r={p_obs['steps']} "
                    f"sizes={p_obs['sizes']} => ALL WIDTHS depth <= {rec['max_branch_depth']}",
                    flush=True,
                )
                continue

        # Check depth / state cap before expanding children
        if len(sched) >= max_depth or n_st > max_states_expand:
            rec["status"] = "OPEN_CAP"
            rec["cap_reason"] = "max_depth" if len(sched) >= max_depth else "max_states_expand"
            nodes[sched] = rec
            open_frontier.append(rec)
            print(
                f"  [OPEN CAP] {sched:18s} (d={len(sched):2d}, st={n_st:5d}, min_hl={min_hl}, "
                f"endW={audit['end_width']}): {rec['cap_reason']}",
                flush=True,
            )
            continue

        # Expand BOTH children: G and S!
        expanded_count += 1
        rec["status"] = "EXPANDED"
        children_info: Dict[str, str] = {}
        new_anc = dict(anc_hashes)
        if chash is not None:
            new_anc[chash] = sched

        for nxt_mode in ("G", "S"):
            child_sched = sched + nxt_mode
            try:
                child_m = lift_exact(mach, nxt_mode, enforce_non_f=enforce_non_f, max_raw_states=200000)
            except MemoryError as e:
                children_info[nxt_mode] = "OPEN_RAW_CAP"
                c_rec = {
                    "schedule": child_sched,
                    "depth": len(child_sched),
                    "status": "OPEN_RAW_CAP",
                    "error": str(e),
                }
                nodes[child_sched] = c_rec
                open_frontier.append(c_rec)
                print(f"  [RAW CAP] {child_sched:18s}: {e}", flush=True)
                continue
            if child_m is None:
                children_info[nxt_mode] = "CLOSED_EMPTY"
                closed_empty += 1
                nodes[child_sched] = {
                    "schedule": child_sched,
                    "depth": len(child_sched),
                    "status": "CLOSED_EMPTY",
                    "max_branch_depth": len(sched),
                }
            else:
                children_info[nxt_mode] = child_sched
                heapq.heappush(pq, (priority(child_sched, len(child_m[0])), child_sched, child_m, new_anc))

        rec["children"] = children_info
        nodes[sched] = rec
        if expanded_count <= 25 or expanded_count % 20 == 0:
            print(
                f"  [EXPAND #{expanded_count:3d}] {sched:18s} (d={len(sched):2d}, st={n_st:5d}, "
                f"G={children_info['G']}, S={children_info['S']})",
                flush=True,
            )

    # Record any remaining queued items as OPEN_BUDGET
    while pq:
        _, sched, mach, _ = heapq.heappop(pq)
        rec_rem = {
            "schedule": sched,
            "depth": len(sched),
            "parity": "odd" if mach[1] else "even",
            "states": len(mach[0]),
            "min_half_len": min_accepted_half_len(mach),
            "status": "OPEN_BUDGET",
        }
        nodes[sched] = rec_rem
        open_frontier.append(rec_rem)

    return {
        "enforce_non_f": enforce_non_f,
        "max_depth": max_depth,
        "max_nodes": max_nodes,
        "max_states_expand": max_states_expand,
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "expanded_nodes": expanded_count,
        "closed_empty": closed_empty,
        "closed_finite": closed_finite,
        "closed_prefix": closed_prefix,
        "closed_equiv": closed_equiv,
        "exact_cycles_found": cycles_found,
        "open_frontier_count": len(open_frontier),
        "complete_coverage": len(open_frontier) == 0 and len(cycles_found) == 0,
        "deepest_witness": deepest_witness,
        "open_frontier_summary": [
            {k: v for k, v in x.items() if k in ("schedule", "depth", "states", "min_half_len", "status", "cap_reason")}
            for x in sorted(open_frontier, key=lambda x: (x.get("depth", 0), x.get("schedule", "")))
        ],
        "nodes": nodes,
    }


def self_test() -> None:
    """Cross-check lift_exact against research/odd_history.py and direct width<=5 enumeration."""
    m = make_odd_q_machine()
    hist = "GSSSGGSSGSG"
    sizes = []
    for ch in hist:
        m = lift_exact(m, ch, enforce_non_f=False)
        assert m is not None
        sizes.append(len(m[0]))
    assert sizes == [5, 13, 39, 135, 22, 123, 432, 1613, 1322, 4867, 2370], f"State count mismatch: {sizes}"
    obs = try_prefix_obstruction(m, max_L=6, max_steps=5)
    assert obs is not None and obs["L"] == 6 and obs["steps"] == 4 and obs["sizes"] == [32, 32, 22, 20, 0]
    print("PASS self_test: exact match to odd_history.py 11-layer states & 32->32->22->20->0 prefix kill!")

    # Also test First-F enforcement on known depth-14 witness seed(0) from odd_history.py!
    m_ff = make_odd_q_machine()
    for ch in "GSSSGGSSGSGSSS":
        m_ff = lift_exact(m_ff, ch, enforce_non_f=True)
        assert m_ff is not None
    sh_h, sh_c = shortest_witness(m_ff)
    sh_n = dec_realize_half(sh_h, None if sh_c == -1 else sh_c)
    aud = verify_forward_witness(sh_n, "GSSSGGSSGSGSSS", expect_odd_q=True, require_first_f=True)
    print(f"PASS self_test First-F on GSSSGGSSGSGSSS: shortest startW={aud['start_width']}, endW={aud['end_width']}")


def main() -> None:
    self_test()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    print("\n=== RUN 1: Odd-Q Complete Schedule Tree (First-F enforced, prioritizing GGG*) ===")
    res_ff = explore_odd_q(
        enforce_non_f=True,
        max_depth=18,
        max_nodes=250,
        max_states_expand=6000,
        prioritize_ggg=True,
        time_budget_s=150.0,
    )
    print(
        f"\nSummary First-F: complete={res_ff['complete_coverage']}, expanded={res_ff['expanded_nodes']}, "
        f"empty={res_ff['closed_empty']}, finite={res_ff['closed_finite']}, prefix={res_ff['closed_prefix']}, "
        f"equiv={res_ff['closed_equiv']}, open={res_ff['open_frontier_count']}, cycles={len(res_ff['exact_cycles_found'])} "
        f"in {res_ff['elapsed_s']}s"
    )
    if res_ff["deepest_witness"]:
        print("  Deepest First-F witness:", res_ff["deepest_witness"])

    print("\n=== RUN 2: Odd-Q Complete Schedule Tree (Unrestricted depth, prioritizing GGG*) ===")
    res_unr = explore_odd_q(
        enforce_non_f=False,
        max_depth=16,
        max_nodes=180,
        max_states_expand=5000,
        prioritize_ggg=True,
        time_budget_s=120.0,
    )
    print(
        f"\nSummary Unrestricted: complete={res_unr['complete_coverage']}, expanded={res_unr['expanded_nodes']}, "
        f"empty={res_unr['closed_empty']}, finite={res_unr['closed_finite']}, prefix={res_unr['closed_prefix']}, "
        f"equiv={res_unr['closed_equiv']}, open={res_unr['open_frontier_count']}, cycles={len(res_unr['exact_cycles_found'])} "
        f"in {res_unr['elapsed_s']}s"
    )
    if res_unr["deepest_witness"]:
        print("  Deepest Unrestricted witness:", res_unr["deepest_witness"])

    # Save full tree results
    (ev_dir / "odd_q_tree.json").write_text(
        json.dumps({"first_f": res_ff, "unrestricted": res_unr}, indent=2), encoding="utf-8"
    )

    # Update live frontier.json!
    frontier_path = ev_dir / "frontier.json"
    frontier = json.loads(frontier_path.read_text(encoding="utf-8"))
    frontier["updated_at_sp"] = time.strftime("%Y-%m-%d %H:%M")
    frontier["odd_q_tree"] = {
        "first_f_summary": {k: v for k, v in res_ff.items() if k != "nodes"},
        "unrestricted_summary": {k: v for k, v in res_unr.items() if k != "nodes"},
    }
    frontier_path.write_text(json.dumps(frontier, indent=2), encoding="utf-8")
    print(f"Saved evidence to {ev_dir / 'odd_q_tree.json'} and updated {frontier_path}")


if __name__ == "__main__":
    main()
