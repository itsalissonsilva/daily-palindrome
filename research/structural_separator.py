"""Exact all-width closure test for any fixed finite partition of folded rows.

Run python -B -m research.structural_separator from the project root.
The archived transducer handles the middle of both odd and even rows.
"""
from collections import deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

SOURCE = (Path(__file__).resolve().parent / "agent_results" /
          "2026-12-15_1752_one-carry" / "experiments" / "folded_automata.py")
spec = spec_from_file_location("folded_automata", SOURCE)
fa = module_from_spec(spec)
spec.loader.exec_module(fa)


def features(*machines, phase=True):
    """Compile a vector of Boolean DFA answers, optionally with residue and width parity.

    While reading pairs retain all machine states. At the center expose only
    their final answers and the requested phase. Illegal words are irrelevant.
    """
    root = (tuple(d.start for d in machines), 0)
    states, ids, rows, labels = [root], {root: 0}, [], {}

    def index(s):
        if s not in ids:
            ids[s] = len(states)
            states.append(s)
        return ids[s]

    for s in states:
        if s[0] is None:
            labels[ids[s]] = s[1]
            rows.append([ids[s]]*fa.ALPHA_SIZE)
            continue
        vector, residue = s
        line = []
        for sym in range(fa.ALPHA_SIZE):
            v = tuple(d.transitions[j][sym] for j, d in zip(vector, machines))
            if sym < 19:
                new = (v, (residue+sym) % 9 if phase else 0)
            else:
                answers = tuple(int(j in d.accept) for j, d in zip(v, machines))
                if phase:
                    answers += ((residue+max(0, sym-20)) % 9, int(sym != 19))
                new = (None, answers)
            line.append(index(new))
        rows.append(line)
    return fa.DFA(len(rows), 0, rows, set()), labels


def decide(partition, anchor, bad=None):
    """Find the smallest closed union containing the anchor, or exhibit a conflict.

    Partition colors are the FINAL states of a deterministic automaton.
    A rejected proof can change representatives at each color. It is NOT
    evidence that the anchor itself reaches the target.
    """
    t = fa.FoldedTransducer()
    if bad is None:
        bad = fa.dfa_F()
    # Each path reads both a legal input and its actual successor.
    root = (t.START, partition.start, partition.start, bad.start)
    parent = {root: None}
    queue = deque([root])
    edges, forbidden = {}, {}
    tr, br = partition.transitions, bad.transitions
    while queue:
        node = queue.popleft()
        r, i, j, u = node
        for center, emitted in t.center_edges[r]:
            a, b = tr[i][center], partition.run_state(emitted, j)
            edges.setdefault(a, {}).setdefault(b, (node, center))
            if br[u][center] in bad.accept:
                forbidden.setdefault(a, (node, center))
        for x, y, nr in t.interior_edges[r]:
            child = nr, tr[i][x], tr[j][y], br[u][x]
            if child not in parent:
                parent[child] = (node, x)
                queue.append(child)

    def witness(tail):
        node, center = tail
        word = [center]
        while parent[node] is not None:
            node, symbol = parent[node]
            word.append(symbol)
        return tuple(reversed(word))

    start = partition.run_state(fa.encode_int(anchor))
    reached = {start: None}
    queue = deque([start])
    while queue:
        a = queue.popleft()
        if a in forbidden:
            terminal = witness(forbidden[a])
            chain = []
            while reached[a] is not None:
                prev = reached[a]
                chain.append(witness(edges[prev][a]))
                a = prev
            chain.reverse()
            # Replay each representative by plain arithmetic to check the obstruction.
            color = start
            for w in chain:
                if partition.run_state(w) != color:
                    raise ArithmeticError("disconnected edge")
                n = fa.decode_one_int(w)
                color = partition.run_state(fa.encode_int(fa.step_int(n)))
            if partition.run_state(terminal) != color or not bad.accepts(terminal):
                raise ArithmeticError("missing terminal")
            return dict(closed=False, chain=chain, terminal=terminal)
        for b in edges[a]:
            if b not in reached:
                reached[b] = a
                queue.append(b)
    result = fa.DFA(partition.num_states, partition.start, tr, set(reached))
    legal = result.intersect(fa.dfa_W())
    if (not legal.accepts(fa.encode_int(anchor)) or not legal.intersect(bad).is_empty()
            or not fa.check_closure_exact(t, legal)["closed"]):
        raise ArithmeticError("certificate")
    return dict(closed=True, invariant=legal, colors=len(reached))


def demo():
    # Positive control. A unit modulo nine cannot become zero under doubling.
    phase, _ = features()
    positive = decide(phase, 196, fa.dfa_mod9(0))
    if not positive["closed"]:
        raise ArithmeticError("positive control")
    print("Avoid residue 0 mod 9 from 196:", positive["colors"], "reachable colors")
    free = fa.dfa_F()
    next_free = fa.preimage_dfa(fa.FoldedTransducer(), free)
    partition, labels = features(free, next_free)
    anchor = 196
    for _ in range(2115):
        anchor = fa.step_int(anchor)
    failed = decide(partition, anchor)
    if failed["closed"]:
        raise ArithmeticError("unexpected separator, audit independently")
    print("Colors (free now, free next, residue mod 9, odd width)")
    print("196 at 2115:", labels[partition.run_state(fa.encode_int(anchor))])
    for w in failed["chain"]:
        n = fa.decode_one_int(w)
        y = fa.step_int(n)
        print(n, labels[partition.run_state(w)], "->", y,
              labels[partition.run_state(fa.encode_int(y))])
    print("terminal representative", fa.decode_one_int(failed["terminal"]))


if __name__ == "__main__":
    demo()
