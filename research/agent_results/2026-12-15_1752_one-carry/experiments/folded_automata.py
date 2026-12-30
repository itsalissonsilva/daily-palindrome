"""Exact folded-word finite transducer and DFA verification engine for decimal 196.

Encoding of a positive integer n of decimal width W >= 1 with units-first digits d_0..d_{W-1}:
  Mirror sums p_i = d_i + d_{W-1-i} in 0..18, read from outside (i=0) to center.
  Alphabet SIGMA (size 30):
    0..18  : interior pair sum P(0)..P(18)
    19     : even center marker E  (when W = 2m, m >= 1)
    20..29 : odd center marker O(2k) for k = 0..9 (symbol 20+k represents center sum 2k)
  Legal folded words W_LEGAL:
    - Width 1 (m=0): single symbol O(2k) with k in 1..9 (symbols 21..29)
    - Width >= 2: P(p_0) with p_0 in 1..18, followed by zero or more P(p_i) with p_i in 0..18,
      terminated by E (19) or O(2k) (20..29).
"""

from __future__ import annotations

from collections import deque
import json
import time
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

ALPHA_SIZE = 30
PAIR_SYMS = tuple(range(19))          # 0..18 -> P(0)..P(18)
EVEN_SYM = 19                         # E
ODD_SYMS = tuple(range(20, 30))       # 20+k -> O(2k), k = 0..9
CENTER_SYMS = (EVEN_SYM,) + ODD_SYMS  # 19..29


def odd_sym(center_sum: int) -> int:
    if center_sum < 0 or center_sum > 18 or center_sum % 2 != 0:
        raise ValueError(f"invalid odd center sum: {center_sum}")
    return 20 + (center_sum // 2)


def sym_name(sym: int) -> str:
    if 0 <= sym <= 18:
        return str(sym)
    if sym == EVEN_SYM:
        return "E"
    if 20 <= sym <= 29:
        return f"O{(sym - 20) * 2}"
    raise ValueError(f"invalid symbol: {sym}")


def format_word(word: Sequence[int]) -> str:
    return " ".join(sym_name(s) for s in word)


def word_width(word: Sequence[int]) -> int:
    if not word:
        raise ValueError("empty word")
    last = word[-1]
    m = len(word) - 1
    if last == EVEN_SYM:
        return 2 * m
    if 20 <= last <= 29:
        return 2 * m + 1
    raise ValueError(f"word does not end with center marker: {word}")


def is_legal_word(word: Sequence[int]) -> bool:
    if not word:
        return False
    if len(word) == 1:
        return 21 <= word[0] <= 29
    if not (1 <= word[0] <= 18):
        return False
    for s in word[1:-1]:
        if not (0 <= s <= 18):
            return False
    return 19 <= word[-1] <= 29


def encode_int(n: int) -> Tuple[int, ...]:
    if n <= 0:
        raise ValueError("n must be positive")
    s = str(n)
    w = len(s)
    # Units-first mirror sums: index i pairs low digit s[w-1-i] and high digit s[i].
    m = w // 2
    out = [int(s[i]) + int(s[w - 1 - i]) for i in range(m)]
    if w % 2 == 0:
        out.append(EVEN_SYM)
    else:
        out.append(odd_sym(2 * int(s[m])))
    return tuple(out)


def encode_pairs_row(p: Sequence[int]) -> Tuple[int, ...]:
    """Encode a full symmetric mirror-sum row p of width W >= 1."""
    w = len(p)
    if w == 0:
        raise ValueError("empty row")
    m = w // 2
    out = list(p[:m])
    if w % 2 == 0:
        out.append(EVEN_SYM)
    else:
        out.append(odd_sym(p[m]))
    return tuple(out)


def word_to_full_pairs(word: Sequence[int]) -> List[int]:
    if not is_legal_word(word):
        raise ValueError(f"illegal word: {word}")
    head = list(word[:-1])
    last = word[-1]
    if last == EVEN_SYM:
        return head + head[::-1]
    center = (last - 20) * 2
    return head + [center] + head[::-1]


def decode_one_int(word: Sequence[int]) -> int:
    """Construct one canonical positive integer n with encode_int(n) == word."""
    if not is_legal_word(word):
        raise ValueError(f"illegal word: {word}")
    if len(word) == 1:
        return word[0] - 20
    m = len(word) - 1
    high = [0] * m
    low = [0] * m
    # Outer pair: ensure leading digit high[0] >= 1.
    p0 = word[0]
    high[0] = min(9, p0)
    low[0] = p0 - high[0]
    for i in range(1, m):
        pi = word[i]
        high[i] = min(9, pi)
        low[i] = pi - high[i]
    if word[-1] == EVEN_SYM:
        digits_msd = high + low[::-1]
    else:
        mid = word[-1] - 20
        digits_msd = high + [mid] + low[::-1]
    return int("".join(str(d) for d in digits_msd))


def step_int(n: int) -> int:
    return n + int(str(n)[::-1])


def orbit_196_list(max_t: int) -> List[int]:
    xs = [196]
    cur = 196
    for _ in range(max_t):
        cur = step_int(cur)
        xs.append(cur)
    return xs


class FoldedTransducer:
    """Exact 46-state finite transducer for one decimal reverse-and-add step on folded words.

    States (indexed 0..45):
      0         : START (column i=0, enforces p_0 >= 1 and branches to g=0 or g=1)
      1..4      : NG(a, b) for a, b in {0, 1}         [state id = 1 + 2*a + b]
      5..44     : GR(a, b, s) for a, b in {0,1}, s in 0..9 [id = 5 + 20*a + 10*b + s]
      45        : ACCEPT (logical sink after center transition)

    Interior transitions (strictly 1-to-1 on P(0)..P(18)):
      interior_edges[u] = list of (in_sym, out_sym, v)
    Center transitions (terminating to ACCEPT, emitting 1 or 2 symbols):
      center_edges[u] = list of (in_center, out_tuple)
    """

    START = 0
    ACCEPT = 45
    NUM_ACTIVE = 45
    NUM_STATES = 46

    def __init__(self) -> None:
        self.state_names: List[str] = ["START"]
        for a in (0, 1):
            for b in (0, 1):
                self.state_names.append(f"NG({a},{b})")
        for a in (0, 1):
            for b in (0, 1):
                for s in range(10):
                    self.state_names.append(f"GR({a},{b},{s})")
        self.state_names.append("ACCEPT")

        self.interior_edges: List[List[Tuple[int, int, int]]] = [[] for _ in range(self.NUM_ACTIVE)]
        self.center_edges: List[List[Tuple[int, Tuple[int, ...]]]] = [[] for _ in range(self.NUM_ACTIVE)]

        self._build()

        # Indexed views for fast lookup
        self.interior_by_in: List[Dict[int, List[Tuple[int, int]]]] = [{} for _ in range(self.NUM_ACTIVE)]
        for u in range(self.NUM_ACTIVE):
            d: Dict[int, List[Tuple[int, int]]] = {}
            for inp, outp, v in self.interior_edges[u]:
                d.setdefault(inp, []).append((outp, v))
            self.interior_by_in[u] = d

        self.center_by_in: List[Dict[int, List[Tuple[int, ...]]]] = [{} for _ in range(self.NUM_ACTIVE)]
        for u in range(self.NUM_ACTIVE):
            d2: Dict[int, List[Tuple[int, ...]]] = {}
            for inp, out_tup in self.center_edges[u]:
                d2.setdefault(inp, []).append(out_tup)
            self.center_by_in[u] = d2

    @staticmethod
    def ng_id(a: int, b: int) -> int:
        return 1 + 2 * a + b

    @staticmethod
    def gr_id(a: int, b: int, s: int) -> int:
        return 5 + 20 * a + 10 * b + s

    def _add_ng_step(self, u: int, a: int, b: int, is_start: bool) -> None:
        p_min = 1 if is_start else 0
        for p in range(p_min, 19):
            f, low_d = divmod(p + a, 10)
            for e in (0, 1):
                h_out, high_d = divmod(p + e, 10)
                if h_out == b:
                    self.interior_edges[u].append((p, low_d + high_d, self.ng_id(f, e)))

        if not is_start and a == b:
            self.center_edges[u].append((EVEN_SYM, (EVEN_SYM,)))

        k_min = 1 if is_start else 0
        for k in range(k_min, 10):
            p = 2 * k
            c_out, y_mid = divmod(p + a, 10)
            if c_out == b:
                self.center_edges[u].append((20 + k, (odd_sym(2 * y_mid),)))

    def _add_gr_step(self, u: int, a: int, b: int, s: int, is_start: bool) -> None:
        p_min = 1 if is_start else 0
        for p in range(p_min, 19):
            f, low_d = divmod(p + a, 10)
            for e in (0, 1):
                h_out, high_d = divmod(p + e, 10)
                if h_out == b:
                    self.interior_edges[u].append((p, low_d + s, self.gr_id(f, e, high_d)))

        if not is_start and a == b:
            self.center_edges[u].append((EVEN_SYM, (odd_sym(2 * s),)))

        k_min = 1 if is_start else 0
        for k in range(k_min, 10):
            p = 2 * k
            c_out, y_mid = divmod(p + a, 10)
            if c_out == b:
                self.center_edges[u].append((20 + k, (y_mid + s, EVEN_SYM)))

    def _build(self) -> None:
        # START branches nondeterministically into g=0 (0,0) and g=1 (0,1,1) at i=0
        self._add_ng_step(self.START, 0, 0, is_start=True)
        self._add_gr_step(self.START, 0, 1, 1, is_start=True)

        for a in (0, 1):
            for b in (0, 1):
                self._add_ng_step(self.ng_id(a, b), a, b, is_start=False)
                for s in range(10):
                    self._add_gr_step(self.gr_id(a, b, s), a, b, s, is_start=False)

    def stats(self) -> Dict[str, int]:
        num_int = sum(len(es) for es in self.interior_edges)
        num_ctr = sum(len(es) for es in self.center_edges)
        return {
            "states": self.NUM_STATES,
            "active_states": self.NUM_ACTIVE,
            "interior_edges": num_int,
            "center_edges": num_ctr,
            "total_edges": num_int + num_ctr,
        }

    def apply_all_paths(self, word: Sequence[int]) -> List[Tuple[int, ...]]:
        """Return ALL output words produced by accepting runs on `word` (including duplicates)."""
        if not word:
            return []
        frontier: List[Tuple[int, List[int]]] = [(self.START, [])]
        for sym in word[:-1]:
            nxt: List[Tuple[int, List[int]]] = []
            for u, acc in frontier:
                for out_sym, v in self.interior_by_in[u].get(sym, ()):
                    nxt.append((v, acc + [out_sym]))
            frontier = nxt
            if not frontier:
                return []
        last = word[-1]
        outputs: List[Tuple[int, ...]] = []
        for u, acc in frontier:
            for out_tup in self.center_by_in[u].get(last, ()):
                outputs.append(tuple(acc) + out_tup)
        return outputs

    def apply(self, word: Sequence[int]) -> Tuple[int, ...]:
        outs = self.apply_all_paths(word)
        if len(outs) != 1:
            raise AssertionError(f"Expected exactly 1 accepting run on {format_word(word)}, got {len(outs)}")
        return outs[0]


class DFA:
    """Complete deterministic finite automaton over SIGMA (0..29)."""

    def __init__(
        self,
        num_states: int,
        start: int,
        transitions: List[List[int]],
        accept: Set[int],
    ) -> None:
        self.num_states = num_states
        self.start = start
        self.transitions = transitions
        self.accept = set(accept)
        self._validate()

    def _validate(self) -> None:
        if not (0 <= self.start < self.num_states):
            raise ValueError("invalid start state")
        if len(self.transitions) != self.num_states:
            raise ValueError("transition table length mismatch")
        for row in self.transitions:
            if len(row) != ALPHA_SIZE:
                raise ValueError("alphabet size mismatch")
            for dst in row:
                if not (0 <= dst < self.num_states):
                    raise ValueError(f"invalid target state {dst}")
        for q in self.accept:
            if not (0 <= q < self.num_states):
                raise ValueError(f"invalid accept state {q}")

    def run_state(self, word: Sequence[int], start_state: Optional[int] = None) -> int:
        q = self.start if start_state is None else start_state
        trans = self.transitions
        for s in word:
            q = trans[q][s]
        return q

    def trace(self, word: Sequence[int]) -> List[int]:
        q = self.start
        out = [q]
        for s in word:
            q = self.transitions[q][s]
            out.append(q)
        return out

    def accepts(self, word: Sequence[int]) -> bool:
        return self.run_state(word) in self.accept

    def complement_sigma(self) -> "DFA":
        """Exact complement over SIGMA^* (valid because DFA is complete & deterministic)."""
        return DFA(
            self.num_states,
            self.start,
            [row[:] for row in self.transitions],
            set(range(self.num_states)) - self.accept,
        )

    def shortest_word(self) -> Optional[Tuple[int, ...]]:
        """BFS for a shortest accepted word, or None if language is empty."""
        if self.start in self.accept:
            return ()
        parent: Dict[int, Tuple[int, int]] = {self.start: (-1, -1)}
        q = deque([self.start])
        while q:
            u = q.popleft()
            row = self.transitions[u]
            for s in range(ALPHA_SIZE):
                v = row[s]
                if v not in parent:
                    parent[v] = (u, s)
                    if v in self.accept:
                        # Reconstruct
                        w: List[int] = []
                        cur = v
                        while cur != self.start:
                            pu, ps = parent[cur]
                            w.append(ps)
                            cur = pu
                        w.reverse()
                        return tuple(w)
                    q.append(v)
        return None

    def is_empty(self) -> bool:
        return self.shortest_word() is None

    def reachable_trim(self) -> "DFA":
        """Remove unreachable states (keeping DFA complete)."""
        seen = {self.start}
        order = [self.start]
        q = deque([self.start])
        while q:
            u = q.popleft()
            for v in self.transitions[u]:
                if v not in seen:
                    seen.add(v)
                    order.append(v)
                    q.append(v)
        idx = {old: new for new, old in enumerate(order)}
        new_trans = [[idx[v] for v in self.transitions[old]] for old in order]
        new_acc = {idx[old] for old in order if old in self.accept}
        return DFA(len(order), 0, new_trans, new_acc)

    def minimize(self) -> "DFA":
        """Exact Hopcroft partition refinement on reachable complete DFA."""
        d = self.reachable_trim()
        n = d.num_states
        acc = d.accept
        non_acc = set(range(n)) - acc

        # Build inverse transitions: inv[sym][dst] -> list of src
        inv: List[List[List[int]]] = [[[] for _ in range(n)] for _ in range(ALPHA_SIZE)]
        for u in range(n):
            row = d.transitions[u]
            for s in range(ALPHA_SIZE):
                inv[s][row[s]].append(u)

        partitions: List[Set[int]] = []
        if acc:
            partitions.append(set(acc))
        if non_acc:
            partitions.append(set(non_acc))
        if len(partitions) <= 1:
            is_acc = bool(acc)
            return DFA(1, 0, [[0] * ALPHA_SIZE], {0} if is_acc else set())

        # Block index for each state
        state_block = [0] * n
        for bi, blk in enumerate(partitions):
            for u in blk:
                state_block[u] = bi

        # Worklist of block indices
        worklist: deque[int] = deque()
        smaller = 0 if len(partitions[0]) <= len(partitions[1]) else 1
        worklist.append(smaller)
        in_work = {smaller}

        while worklist:
            b_idx = worklist.popleft()
            in_work.discard(b_idx)
            splitter = partitions[b_idx]
            for s in range(ALPHA_SIZE):
                # Find all predecessors of splitter under symbol s
                touched: Dict[int, List[int]] = {}
                inv_s = inv[s]
                for dst in splitter:
                    for src in inv_s[dst]:
                        bi = state_block[src]
                        if bi in touched:
                            touched[bi].append(src)
                        else:
                            touched[bi] = [src]
                for bi, hits in touched.items():
                    blk = partitions[bi]
                    if len(hits) < len(blk):
                        hit_set = set(hits)
                        rem_set = blk - hit_set
                        new_bi = len(partitions)
                        # Keep larger in bi, put smaller in new_bi (or vice versa)
                        if len(hit_set) <= len(rem_set):
                            partitions[bi] = rem_set
                            partitions.append(hit_set)
                            for u in hit_set:
                                state_block[u] = new_bi
                        else:
                            partitions[bi] = hit_set
                            partitions.append(rem_set)
                            for u in rem_set:
                                state_block[u] = new_bi
                        if bi in in_work:
                            worklist.append(new_bi)
                            in_work.add(new_bi)
                        else:
                            # Add the smaller half (which is always new_bi!)
                            worklist.append(new_bi)
                            in_work.add(new_bi)

        # Canonical BFS ordering from start block
        start_blk = state_block[d.start]
        rep = [next(iter(blk)) for blk in partitions]
        blk_trans = [[state_block[d.transitions[rep[bi]][s]] for s in range(ALPHA_SIZE)] for bi in range(len(partitions))]
        blk_acc = {bi for bi in range(len(partitions)) if rep[bi] in acc}

        raw_min = DFA(len(partitions), start_blk, blk_trans, blk_acc)
        return raw_min.reachable_trim()

    @staticmethod
    def product(a: "DFA", b: "DFA", mode: str) -> "DFA":
        """Exact reachable product DFA for mode in {'and', 'or', 'diff', 'xor'}."""
        start_pair = (a.start, b.start)
        pair_to_id: Dict[Tuple[int, int], int] = {start_pair: 0}
        pairs: List[Tuple[int, int]] = [start_pair]
        q = deque([start_pair])
        trans: List[List[int]] = []

        while q:
            u, v = q.popleft()
            row_a = a.transitions[u]
            row_b = b.transitions[v]
            row_out = [0] * ALPHA_SIZE
            for s in range(ALPHA_SIZE):
                nxt = (row_a[s], row_b[s])
                nid = pair_to_id.get(nxt)
                if nid is None:
                    nid = len(pairs)
                    pair_to_id[nxt] = nid
                    pairs.append(nxt)
                    q.append(nxt)
                row_out[s] = nid
            trans.append(row_out)

        acc: Set[int] = set()
        for pid, (u, v) in enumerate(pairs):
            in_a = u in a.accept
            in_b = v in b.accept
            if (
                (mode == "and" and in_a and in_b)
                or (mode == "or" and (in_a or in_b))
                or (mode == "diff" and in_a and not in_b)
                or (mode == "xor" and (in_a != in_b))
            ):
                acc.add(pid)
        return DFA(len(pairs), 0, trans, acc)

    def intersect(self, other: "DFA") -> "DFA":
        return DFA.product(self, other, "and").minimize()

    def union(self, other: "DFA") -> "DFA":
        return DFA.product(self, other, "or").minimize()

    def difference(self, other: "DFA") -> "DFA":
        return DFA.product(self, other, "diff").minimize()

    def equals(self, other: "DFA") -> bool:
        return DFA.product(self, other, "xor").is_empty()

    def is_subset_of(self, other: "DFA") -> bool:
        return DFA.product(self, other, "diff").is_empty()

    def complement_legal(self) -> "DFA":
        return dfa_W().difference(self)

    def live_sccs(self) -> Dict[str, int]:
        """Tarjan SCC analysis restricted to states that can reach an accepting state."""
        # Reverse BFS from accept states to get co-reachable states
        n = self.num_states
        rev: List[List[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in set(self.transitions[u]):
                rev[v].append(u)
        coreach = set(self.accept)
        q = deque(self.accept)
        while q:
            u = q.popleft()
            for p in rev[u]:
                if p not in coreach:
                    coreach.add(p)
                    q.append(p)

        # Compute SCCs on coreach subgraph (iterative Tarjan)
        index_counter = 0
        indices: Dict[int, int] = {}
        lowlink: Dict[int, int] = {}
        on_stack: Set[int] = set()
        stack: List[int] = []
        sccs: List[List[int]] = []

        for root in coreach:
            if root in indices:
                continue
            call_stack: List[Tuple[int, int, List[int]]] = [
                (root, 0, [v for v in set(self.transitions[root]) if v in coreach])
            ]
            indices[root] = lowlink[root] = index_counter
            index_counter += 1
            stack.append(root)
            on_stack.add(root)
            while call_stack:
                v, ei, nbrs = call_stack[-1]
                if ei < len(nbrs):
                    call_stack[-1] = (v, ei + 1, nbrs)
                    w = nbrs[ei]
                    if w not in indices:
                        indices[w] = lowlink[w] = index_counter
                        index_counter += 1
                        stack.append(w)
                        on_stack.add(w)
                        call_stack.append((w, 0, [x for x in set(self.transitions[w]) if x in coreach]))
                    elif w in on_stack:
                        if indices[w] < lowlink[v]:
                            lowlink[v] = indices[w]
                else:
                    call_stack.pop()
                    if call_stack:
                        parent = call_stack[-1][0]
                        if lowlink[v] < lowlink[parent]:
                            lowlink[parent] = lowlink[v]
                    if lowlink[v] == indices[v]:
                        comp = []
                        while True:
                            w = stack.pop()
                            on_stack.discard(w)
                            comp.append(w)
                            if w == v:
                                break
                        sccs.append(comp)

        nontrivial = []
        for comp in sccs:
            if len(comp) > 1:
                nontrivial.append(len(comp))
            else:
                u = comp[0]
                if u in self.transitions[u]:
                    nontrivial.append(1)

        nontrivial.sort(reverse=True)
        return {
            "total_states": n,
            "coreachable_states": len(coreach),
            "nontrivial_scc_count": len(nontrivial),
            "largest_scc_size": nontrivial[0] if nontrivial else 0,
            "top_scc_sizes": nontrivial[:10],
        }

    def export_dict(self) -> Dict[str, object]:
        return {
            "alphabet_size": ALPHA_SIZE,
            "num_states": self.num_states,
            "start": self.start,
            "accept": sorted(self.accept),
            "transitions": self.transitions,
        }

    @staticmethod
    def from_dict(data: Dict[str, object]) -> "DFA":
        return DFA(
            int(data["num_states"]),
            int(data["start"]),
            [list(row) for row in data["transitions"]],
            set(int(x) for x in data["accept"]),
        )


def nfa_to_min_dfa(
    start_states: Iterable[int],
    nfa_trans: List[Dict[int, List[int]]],
    nfa_accept: Set[int],
    max_subset_states: int = 120000,
    timeout_s: float = 90.0,
) -> DFA:
    """Exact subset construction (no epsilon transitions) followed by Hopcroft minimization."""
    t0 = time.perf_counter()
    init = frozenset(start_states)
    state_to_id: Dict[frozenset[int], int] = {init: 0}
    subsets: List[frozenset[int]] = [init]
    q = deque([init])
    trans: List[List[int]] = []

    while q:
        if len(trans) & 2047 == 0 and (time.perf_counter() - t0) > timeout_s:
            raise TimeoutError(
                f"Subset construction exceeded {timeout_s}s at {len(subsets)} subsets ({len(trans)} expanded)"
            )
        cur = q.popleft()
        # Accumulate outgoing transitions per symbol
        by_sym: Dict[int, Set[int]] = {}
        for u in cur:
            for s, dsts in nfa_trans[u].items():
                bucket = by_sym.get(s)
                if bucket is None:
                    by_sym[s] = set(dsts)
                else:
                    bucket.update(dsts)

        row = [0] * ALPHA_SIZE
        for s in range(ALPHA_SIZE):
            dst_set = by_sym.get(s)
            nxt = frozenset(dst_set) if dst_set else frozenset()
            nid = state_to_id.get(nxt)
            if nid is None:
                nid = len(subsets)
                if nid > max_subset_states:
                    raise MemoryError(f"Subset construction exceeded {max_subset_states} states")
                state_to_id[nxt] = nid
                subsets.append(nxt)
                q.append(nxt)
            row[s] = nid
        trans.append(row)

    acc = {sid for sid, sub in enumerate(subsets) if not sub.isdisjoint(nfa_accept)}
    return DFA(len(subsets), 0, trans, acc).minimize()


def preimage_dfa(
    T: FoldedTransducer,
    target: DFA,
    max_subset_states: int = 120000,
    timeout_s: float = 90.0,
) -> DFA:
    """Compute exact minimal complete DFA for T^{-1}(target) = {w in W_LEGAL : T(w) in target}."""
    # First prune target to co-reachable states to keep product NFA tiny!
    n_t = target.num_states
    rev: List[List[int]] = [[] for _ in range(n_t)]
    for u in range(n_t):
        for v in set(target.transitions[u]):
            rev[v].append(u)
    live_target = set(target.accept)
    dq = deque(target.accept)
    while dq:
        u = dq.popleft()
        for p in rev[u]:
            if p not in live_target:
                live_target.add(p)
                dq.append(p)

    # Build reachable NFA states (t_u, q_out) with q_out in live_target
    pair_to_id: Dict[Tuple[int, int], int] = {}
    nfa_trans: List[Dict[int, List[int]]] = []
    acc_id = 0
    nfa_trans.append({})  # state 0 = ACCEPT sink

    def get_id(pair: Tuple[int, int]) -> int:
        pid = pair_to_id.get(pair)
        if pid is None:
            pid = len(nfa_trans)
            pair_to_id[pair] = pid
            nfa_trans.append({})
        return pid

    if target.start not in live_target:
        return dfa_empty()

    start_pair = (T.START, target.start)
    start_id = get_id(start_pair)
    bfs = deque([start_pair])
    visited = {start_pair}

    t_trans = target.transitions
    t_acc = target.accept

    while bfs:
        tu, qo = bfs.popleft()
        uid = pair_to_id[(tu, qo)]
        adj = nfa_trans[uid]

        # Interior transitions
        for in_sym, out_sym, tv in T.interior_edges[tu]:
            qn = t_trans[qo][out_sym]
            if qn in live_target:
                nxt_pair = (tv, qn)
                vid = get_id(nxt_pair)
                adj.setdefault(in_sym, []).append(vid)
                if nxt_pair not in visited:
                    visited.add(nxt_pair)
                    bfs.append(nxt_pair)

        # Center transitions
        for in_ctr, out_tup in T.center_edges[tu]:
            q_end = qo
            for osym in out_tup:
                q_end = t_trans[q_end][osym]
            if q_end in t_acc:
                adj.setdefault(in_ctr, []).append(acc_id)

    return nfa_to_min_dfa(
        [start_id], nfa_trans, {acc_id}, max_subset_states=max_subset_states, timeout_s=timeout_s
    )


def forward_image_dfa(
    T: FoldedTransducer,
    source: DFA,
    max_subset_states: int = 120000,
    timeout_s: float = 90.0,
) -> DFA:
    """Compute exact minimal complete DFA for T(source) = {T(w) : w in source ∩ W_LEGAL}."""
    n_s = source.num_states
    rev: List[List[int]] = [[] for _ in range(n_s)]
    for u in range(n_s):
        for v in set(source.transitions[u]):
            rev[v].append(u)
    live_src = set(source.accept)
    dq = deque(source.accept)
    while dq:
        u = dq.popleft()
        for p in rev[u]:
            if p not in live_src:
                live_src.add(p)
                dq.append(p)

    if source.start not in live_src:
        return dfa_empty()

    acc_id = 0
    flush_e_id = 1
    nfa_trans: List[Dict[int, List[int]]] = [{}, {EVEN_SYM: [acc_id]}]
    pair_to_id: Dict[Tuple[int, int], int] = {}

    def get_id(pair: Tuple[int, int]) -> int:
        pid = pair_to_id.get(pair)
        if pid is None:
            pid = len(nfa_trans)
            pair_to_id[pair] = pid
            nfa_trans.append({})
        return pid

    start_pair = (T.START, source.start)
    start_id = get_id(start_pair)
    bfs = deque([start_pair])
    visited = {start_pair}

    s_trans = source.transitions
    s_acc = source.accept

    while bfs:
        tu, qi = bfs.popleft()
        uid = pair_to_id[(tu, qi)]
        adj = nfa_trans[uid]

        for in_sym, out_sym, tv in T.interior_edges[tu]:
            qn = s_trans[qi][in_sym]
            if qn in live_src:
                nxt_pair = (tv, qn)
                vid = get_id(nxt_pair)
                adj.setdefault(out_sym, []).append(vid)
                if nxt_pair not in visited:
                    visited.add(nxt_pair)
                    bfs.append(nxt_pair)

        for in_ctr, out_tup in T.center_edges[tu]:
            if s_trans[qi][in_ctr] in s_acc:
                if len(out_tup) == 1:
                    adj.setdefault(out_tup[0], []).append(acc_id)
                elif len(out_tup) == 2:
                    assert out_tup[1] == EVEN_SYM
                    adj.setdefault(out_tup[0], []).append(flush_e_id)
                else:
                    raise AssertionError("unexpected output tuple length")

    return nfa_to_min_dfa(
        [start_id], nfa_trans, {acc_id}, max_subset_states=max_subset_states, timeout_s=timeout_s
    )


def check_closure_exact(
    T: FoldedTransducer,
    dfa_in: DFA,
    dfa_out: Optional[DFA] = None,
) -> Dict[str, object]:
    """Exact all-width product-reachability check for T(L_in ∩ W_LEGAL) ⊆ L_out.

    Returns dict:
      - closed: bool
      - reachable_product_states: int
      - counterexample_in: Optional[Tuple[int, ...]] (GUARANTEED SHORTEST word length)
      - counterexample_out: Optional[Tuple[int, ...]]
    """
    if dfa_out is None:
        dfa_out = dfa_in

    start = (T.START, dfa_in.start, dfa_out.start)
    # parent[state] = (prev_state, in_sym, out_sym)
    parent: Dict[Tuple[int, int, int], Optional[Tuple[Tuple[int, int, int], int, int]]] = {start: None}
    q = deque([start])

    in_trans = dfa_in.transitions
    in_acc = dfa_in.accept
    out_trans = dfa_out.transitions
    out_acc = dfa_out.accept

    while q:
        tu, qi, qo = q.popleft()

        # Check terminating center edges first -> guarantees shortest word length!
        for in_ctr, out_tup in T.center_edges[tu]:
            if in_trans[qi][in_ctr] in in_acc:
                q_end = qo
                for osym in out_tup:
                    q_end = out_trans[q_end][osym]
                if q_end not in out_acc:
                    # Reconstruct shortest counterexample!
                    w_in: List[int] = [in_ctr]
                    w_out: List[int] = list(out_tup)
                    cur = (tu, qi, qo)
                    in_prefix: List[int] = []
                    out_prefix: List[int] = []
                    while parent[cur] is not None:
                        prev, isym, osym = parent[cur]
                        in_prefix.append(isym)
                        out_prefix.append(osym)
                        cur = prev
                    in_prefix.reverse()
                    out_prefix.reverse()
                    cex_in = tuple(in_prefix + w_in)
                    cex_out = tuple(out_prefix + w_out)
                    return {
                        "closed": False,
                        "reachable_product_states": len(parent),
                        "counterexample_in": cex_in,
                        "counterexample_out": cex_out,
                    }

        # Expand interior edges
        for in_sym, out_sym, tv in T.interior_edges[tu]:
            nxt = (tv, in_trans[qi][in_sym], out_trans[qo][out_sym])
            if nxt not in parent:
                parent[nxt] = ((tu, qi, qo), in_sym, out_sym)
                q.append(nxt)

    return {
        "closed": True,
        "reachable_product_states": len(parent),
        "counterexample_in": None,
        "counterexample_out": None,
    }


def verify_three_checks(
    T: FoldedTransducer,
    L: DFA,
    anchor_n: int,
    anchor_label: str = "x_1999",
) -> Dict[str, object]:
    """Run all three exact checks from Section 1 of ONE_CARRY_AGENT_BRIEF.md."""
    W = dfa_W()
    F = dfa_F()
    L_legal = L.intersect(W)
    anchor_w = encode_int(anchor_n)

    # Check 1: anchor membership
    c1_pass = L_legal.accepts(anchor_w)
    c1_trace = L_legal.trace(anchor_w)

    # Check 2: L ∩ F = empty
    inter_F = L_legal.intersect(F)
    f_witness = inter_F.shortest_word()
    c2_pass = f_witness is None

    # Check 3: T(L) ⊆ L via exact product reachability
    c3 = check_closure_exact(T, L_legal, L_legal)
    c3_pass = bool(c3["closed"])

    return {
        "all_passed": c1_pass and c2_pass and c3_pass,
        "dfa_states": L_legal.num_states,
        "anchor_label": anchor_label,
        "anchor_width": len(str(anchor_n)),
        "check1_anchor_in_L": c1_pass,
        "check1_trace_end_state": c1_trace[-1],
        "check2_disjoint_F": c2_pass,
        "check2_witness": format_word(f_witness) if f_witness is not None else None,
        "check3_closed_under_T": c3_pass,
        "check3_reachable_product_states": c3["reachable_product_states"],
        "check3_cex_in": format_word(c3["counterexample_in"]) if c3["counterexample_in"] else None,
        "check3_cex_out": format_word(c3["counterexample_out"]) if c3["counterexample_out"] else None,
        "check3_cex_in_raw": c3["counterexample_in"],
        "check3_cex_out_raw": c3["counterexample_out"],
    }


# ---------------------------------------------------------------------------
# Built-in exact DFAs
# ---------------------------------------------------------------------------

def dfa_empty() -> DFA:
    return DFA(1, 0, [[0] * ALPHA_SIZE], set())


def dfa_W() -> DFA:
    """Exact minimal DFA for all legal folded words W_LEGAL (width >= 1)."""
    # States: 0=START, 1=INTERIOR, 2=ACCEPT, 3=DEAD
    dead = [3] * ALPHA_SIZE
    row0 = [3] * ALPHA_SIZE
    for p in range(1, 19):
        row0[p] = 1
    for k in range(1, 10):
        row0[20 + k] = 2

    row1 = [3] * ALPHA_SIZE
    for p in range(0, 19):
        row1[p] = 1
    row1[EVEN_SYM] = 2
    for k in range(0, 10):
        row1[20 + k] = 2

    return DFA(4, 0, [row0, row1, dead[:], dead[:]], {2}).minimize()


def dfa_F() -> DFA:
    """Exact minimal DFA for carry-free legal words F (all mirror sums <= 9)."""
    # States: 0=START, 1=INTERIOR, 2=ACCEPT, 3=DEAD
    dead = [3] * ALPHA_SIZE
    row0 = [3] * ALPHA_SIZE
    for p in range(1, 10):
        row0[p] = 1
    for k in range(1, 5):  # 2k in {2, 4, 6, 8}
        row0[20 + k] = 2

    row1 = [3] * ALPHA_SIZE
    for p in range(0, 10):
        row1[p] = 1
    row1[EVEN_SYM] = 2
    for k in range(0, 5):  # 2k in {0, 2, 4, 6, 8}
        row1[20 + k] = 2

    return DFA(4, 0, [row0, row1, dead[:], dead[:]], {2}).minimize()


def dfa_Special() -> DFA:
    """Exact minimal DFA for Case II overflow-palindrome inputs (all mirror sums in {0, 11})."""
    # Positive outer sum -> p_0 = 11 (width 1 impossible since 11 is odd!).
    # Interior pairs -> 0 or 11. Center -> E or O(0) (since 0 is even, 11 is odd).
    dead = [3] * ALPHA_SIZE
    row0 = [3] * ALPHA_SIZE
    row0[11] = 1

    row1 = [3] * ALPHA_SIZE
    row1[0] = 1
    row1[11] = 1
    row1[EVEN_SYM] = 2
    row1[20] = 2  # O(0)

    return DFA(4, 0, [row0, row1, dead[:], dead[:]], {2}).minimize()


def dfa_mod9(target_residue: int) -> DFA:
    """Exact minimal DFA for legal words w whose integer value satisfies n == target_residue (mod 9)."""
    # For even width: sum d_i = sum_{i=0}^{m-1} p_i (mod 9).
    # For odd width:  sum d_i = sum_{i=0}^{m-1} p_i + (p_m / 2) (mod 9).
    r_goal = target_residue % 9
    # States: 0=START, 1..9 = INTERIOR with running sum r=0..8, 10=ACCEPT, 11=DEAD
    ACCEPT, DEAD = 10, 11
    trans = [[DEAD] * ALPHA_SIZE for _ in range(12)]

    # START
    for p in range(1, 19):
        trans[0][p] = 1 + (p % 9)
    for k in range(1, 10):
        if k % 9 == r_goal:
            trans[0][20 + k] = ACCEPT

    # INTERIOR
    for r in range(9):
        u = 1 + r
        for p in range(0, 19):
            trans[u][p] = 1 + ((r + p) % 9)
        if r == r_goal:
            trans[u][EVEN_SYM] = ACCEPT
        for k in range(0, 10):
            if (r + k) % 9 == r_goal:
                trans[u][20 + k] = ACCEPT

    return DFA(12, 0, trans, {ACCEPT}).minimize()


def dfa_odd_div11() -> DFA:
    """Exact minimal DFA for legal words that are either even width OR odd width with 11 | n.

    At odd width W = 2m+1, n mod 11 = sum_{i=0}^{m-1} (-1)^i p_i + (-1)^m d_m (mod 11).
    (Note: even-width folded words do NOT determine n mod 11, so all even-width words are accepted.)
    """
    # States:
    #   0: START
    #   1..22: INTERIOR(sign_idx in {0 (+1), 1 (-1)}, r in 0..10) -> id = 1 + 11*sign_idx + r
    #   23: ACCEPT, 24: DEAD
    ACCEPT, DEAD = 23, 24
    trans = [[DEAD] * ALPHA_SIZE for _ in range(25)]

    def st(sgn_idx: int, r: int) -> int:
        return 1 + 11 * sgn_idx + (r % 11)

    # START (i = 0, sign = +1)
    for p in range(1, 19):
        trans[0][p] = st(1, p % 11)  # next column i=1 has sign -1
    # Width 1 (m=0, sign=+1): n = k in 1..9, never 0 mod 11 -> DEAD

    # INTERIOR
    for sgn_idx, sgn in ((0, 1), (1, -1)):
        for r in range(11):
            u = st(sgn_idx, r)
            for p in range(0, 19):
                trans[u][p] = st(1 - sgn_idx, (r + sgn * p) % 11)
            # Even width: always accepted!
            trans[u][EVEN_SYM] = ACCEPT
            # Odd width: center digit k gets sign sgn
            for k in range(0, 10):
                if (r + sgn * k) % 11 == 0:
                    trans[u][20 + k] = ACCEPT

    return DFA(25, 0, trans, {ACCEPT}).minimize()
