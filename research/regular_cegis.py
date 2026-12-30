"""Counterexample-guided synthesis for decimal reverse and add.

A reader has a transition table on pair sums, initial state zero and one
accept bit for each state/end combination. Illegal rows are always rejected.
All terminal bits are solved simultaneously by a finite reachability test.
"""
from collections import defaultdict, deque
from functools import cache
from research.masked_flow import START, scan
from research.survival_minor import folded, realize
from research.singular_certificate import free, add

SEED = folded(196)
ENDS = range(19, 30)


def legal(w):
    return (w and w[-1] in ENDS and all(0 <= v < 19 for v in w[:-1])
            and w[0] not in (0, 19, 20))


def follow(delta, u):
    i = 0
    for s in u:
        i = delta[i][s]
    return i


def cell(delta, w):
    assert legal(w)
    return (follow(delta, w[:-1]), w[-1])


def image(w):
    return folded(add(realize(w)))


def bad_rows(delta, low=True):
    """Least witnesses reaching each terminal cell from a free or legal input."""
    first = tuple(range(1, 10 if low else 19))
    alphabet = (0,) + first
    reached = {}
    for s in first:
        reached.setdefault(delta[0][s], (s,))
    out = {(0, e): (e,) for e in range(21, 25 if low else 30)}
    queue = list(reached)
    for i in queue:
        for e in range(19, 25 if low else 30):
            out.setdefault((i,e), reached[i]+(e,))
        for s in alphabet:
            j = delta[i][s]
            if j not in reached:
                reached[j] = reached[i]+(s,)
                queue.append(j)
    return out


@cache
def transitions(t):
    ordinary, terminal = [], []
    for s in range(30):
        for _, q, nxt in scan(t,s):
            if nxt is None:
                terminal.append((s, q[-1], q[0] if len(q) == 2 else None))
            else:
                ordinary.append((s, q[0], nxt))
    return ordinary, terminal


def check_trace(trace, delta=None):
    """Only ordinary addition is needed to validate an obstruction clause."""
    w = SEED
    assert trace
    for x in trace:
        assert legal(x) and x[-1] == w[-1]
        if delta is not None:
            assert cell(delta, w) == cell(delta, x)
        w = image(x)
    assert free(realize(trace[-1]))
    return True


def clause(trace):
    w = SEED
    disjunction = set()
    for x in trace:
        if x != w:
            disjunction.add(tuple(sorted((w[:-1], x[:-1]))))
        w = image(x)
    return tuple(sorted(disjunction))


def analyze(delta, anchor=SEED, forbidden=None, exhaust=False):
    """Return reachable cells, a path to a forbidden cell, and scanned cut count.

    Paths consist of concrete representative inputs. Between steps only the
    cell of the output needs to equal the cell of the next representative.
    """
    assert delta and all(len(row) == 19 and all(0 <= i < len(delta) for i in row)
                         for row in delta)
    if forbidden is None:
        forbidden = bad_rows(delta)
    source = cell(delta, anchor)
    reached = {source: ()}
    if source in forbidden:
        return set(reached), (forbidden[source],), 0
    waiting = defaultdict(dict)
    seen = {(START, 0, 0)}
    work = deque([(START, 0, 0, ())])
    failure = None
    while work:
        t, i, j, word = work.popleft()
        ordinary, ends = transitions(t)
        for a, b, extra in ends:
            u = (i, a)
            v = (j if extra is None else delta[j][extra], b)
            if v in reached:
                continue
            if u not in reached:
                waiting[u].setdefault(v, word+(a,))
                continue
            queue = [(v, reached[u]+(word+(a,),))]
            for z,path in queue:
                if z in reached:
                    continue
                reached[z] = path
                if z in forbidden and failure is None:
                    failure = path+(forbidden[z],)
                    if not exhaust:
                        return set(reached), failure, len(seen)
                for target,x in waiting.pop(z, {}).items():
                    if target not in reached:
                        queue.append((target, path+(x,)))
        for s,q,nxt in ordinary:
            key = (nxt, delta[i][s], delta[j][q])
            if key not in seen:
                seen.add(key)
                work.append((*key, word+(s,)))
    return set(reached), failure, len(seen)


def witness_controls():
    # A row integral modulo 9 remains so under T, since reversal fixes n mod 9.
    # For soundness only the residue of the complete mirrored sum is needed.
    mod = [[(i+2*s)%9 for s in range(19)] for i in range(9)]
    all_cells = bad_rows(mod, low=False)
    forbidden = {(i,e):w for (i,e),w in all_cells.items()
                 if (i + (0 if e == 19 else 2*(e-20))) % 9}
    closed, fail, count = analyze(mod, folded(99), forbidden, True)
    assert not fail and not (closed & forbidden.keys()) and len(closed)>1
    # A nonfree test by itself is unsafe. The input 5 is a direct example.
    test = [[int(bool(i) or s >= 10) for s in range(19)] for i in (0,1)]
    _, trace, _ = analyze(test)
    assert check_trace(trace, test)
    return len(closed), count


class MergeSearch:
    """Complete search of K-state readers satisfying a finite set of trace clauses.

    A clause is a disjunction of pairs of prefixes that must be distinguished.
    Assign states to prefix nodes in dictionary order. On the first use
    of an unknown state its number is forced by renaming symmetry.
    """
    def __init__(self, required, size, core=()):
        words = {()}
        for rule in required:
            for u,v in rule:
                for w in (u,v):
                    words.update(w[:i] for i in range(1,len(w)+1))
        prefix = sorted(words)
        index = {w:i for i,w in enumerate(prefix)}
        self.arcs = [(index[w[:-1]], w[-1]) for w in prefix[1:]]
        self.at = [[] for w in prefix]
        for rule in required:
            if not rule:
                raise ValueError("An actual free orbit row has been reached")
            c = tuple((index[u], index[v]) for u,v in rule)
            self.at[max(max(p) for p in c)].append(c)
        self.size = size
        self.num = len(prefix)
        # A certified clique can be assigned distinct names without loss.
        self.pins = {index[u]:j for j,u in enumerate(sorted(set(core) | {()}))}
        self.preassigned = [(self.pins[parent],s,self.pins[i])
                            for i,(parent,s) in enumerate(self.arcs,1)
                            if parent in self.pins and i in self.pins]
        self.demands = defaultdict(dict)
        for i,(parent,s) in enumerate(self.arcs,1):
            if i in self.pins:
                self.demands[parent][s] = self.pins[i]

    def search(self, budget=None):
        # Iterative backtracking avoids a recursion bound on the number of prefixes.
        colors = [0]*self.num
        table = [[-1]*19 for _ in range(self.size)]
        self.trials = 0
        if len(self.pins) > self.size:
            return None
        for parent,s,child in self.preassigned:
            table[parent][s] = child
        stack = []
        i,used = 1,len(self.pins)
        while True:
            if i == self.num:
                return [[max(0, j) for j in row] for row in table[:used]]
            if len(stack) < i:
                parent, symbol = self.arcs[i-1]
                row = table[colors[parent]]
                fixed = row[symbol]
                if i in self.pins:
                    pin = self.pins[i]
                    candidates = iter((pin,) if fixed in (-1,pin) else ())
                else:
                    candidates = iter((fixed,)) if fixed >= 0 else iter(range(min(self.size,used+1)))
                stack.append((row,symbol,fixed,used,candidates))
            row,symbol,fixed,used,candidates = stack[-1]
            val = next(candidates,None)
            if val is None:
                stack.pop()
                row[symbol] = fixed
                if i == 1:
                    return None
                i -= 1
                continue
            self.trials += 1
            if budget is not None and self.trials > budget:
                raise TimeoutError("Transition search budget exhausted")
            row[symbol] = fixed
            if any(table[val][s] not in (-1,pin) for s,pin in self.demands[i].items()):
                continue
            colors[i] = val
            if any(all(colors[a] == colors[b] for a,b in c) for c in self.at[i]):
                continue
            row[symbol] = val
            used = max(used,val+1)
            i += 1


def learn(size, rounds, warm=(), budget=500000, core=()):
    required = set(warm)
    log = []
    for j in range(rounds):
        model = MergeSearch(required, size, core)
        try:
            table = model.search(budget)
        except TimeoutError:
            return "search limit", log, required
        if table is None:
            return "infeasible", log, required
        reached, trace, scanned = analyze(table)
        if trace is None:
            return "inductive", (table, sorted(reached)), required
        check_trace(trace, table)
        rule = clause(trace)
        if not rule:
            return "free on orbit", trace, required
        assert rule not in required
        log.append((len(table), len(trace), len(rule), scanned, model.trials))
        required.add(rule)
    return "round limit", log, required


def merge_model(required, core):
    """Heuristic DFA learner. Every proposed table is checked on all clauses."""
    # Start from the prefix tree. A deterministic fold identifies two nodes
    # and recursively identifies children on every common letter.
    nodes = {()}
    for rule in required:
        for pair in rule:
            for w in pair:
                nodes.update(w[:i] for i in range(1,len(w)+1))
    words = sorted(nodes,key=lambda w:(len(w),w))
    ids = {w:i for i,w in enumerate(words)}
    children = {i:{} for i in range(len(words))}
    for u in words[1:]:
        children[ids[u[:-1]]][u[-1]] = ids[u]
    reps = list(range(len(words)))
    red = sorted({ids[p] for p in core} | {0})
    redset = set(red)
    ban = [0]*len(words)
    multi = []
    for rule in required:
        if len(rule) == 1:
            (a,b), = rule
            i,j = ids[a], ids[b]
            ban[i] |= 1 << j
            ban[j] |= 1 << i
        else:
            multi.append(tuple((ids[a],ids[b]) for a,b in rule))
    groups = [1<<i for i in reps]
    def attempt(a,b):
        # Track equivalence closure for this trial without changing the tree.
        link, local, masks, blocks = {}, {}, {}, {}
        agenda = [(a,b)]
        def rep(i):
            i = reps[i]
            while i in link:
                i = link[i]
            return i
        for x,y in agenda:
            x,y = rep(x),rep(y)
            if x == y:
                continue
            if y in redset:
                if x in redset:
                    return False
                x,y = y,x
            if masks.get(x,groups[x]) & blocks.get(y,ban[y]):
                return False
            link[y] = x
            masks[x] = masks.get(x,groups[x]) | masks.get(y,groups[y])
            blocks[x] = blocks.get(x,ban[x]) | blocks.get(y,ban[y])
            if x not in local:
                local[x] = children[x].copy()
            for s,w in local.get(y,children[y]).items():
                if s in local[x]:
                    agenda.append((local[x][s],w))
                else:
                    local[x][s] = w
        if any(all(rep(i)==rep(j) for i,j in c) for c in multi):
            return False
        for x in masks:
            if x not in link:
                groups[x], ban[x], children[x] = masks[x], blocks[x], local[x]
        reps[:] = [rep(i) for i in range(len(words))]
        return True
    for i in range(len(words)):
        x = reps[i]
        if x in redset:
            continue
        # Favor folds preserving the largest number of defined transitions.
        order = sorted(red, key=lambda y: -len(children[x].keys() & children[y].keys()))
        if not any(attempt(y,x) for y in order):
            red.append(x)
            redset.add(x)
    index = {x:i for i,x in enumerate(red)}
    tab = [[index[reps[children[x][s]]] if s in children[x] else 0
            for s in range(19)] for x in red]
    assert all(any(follow(tab,u)!=follow(tab,v) for u,v in clause) for clause in required)
    return tab


def guided(rounds, core):
    """Learn transition tables from abstract counterexamples with arbitrary state count."""
    from itertools import combinations
    clauses = {((a,b),) for a,b in combinations(sorted(core),2)}
    log = []
    seen_traces = []
    for _ in range(rounds):
        table = merge_model(sorted(clauses),core)
        reached, trace, count = analyze(table)
        if trace is None:
            return 'inductive', (table, sorted(reached)), log
        check_trace(trace, table)
        rule = clause(trace)
        if not rule:
            return 'free on orbit', trace, log
        assert rule not in clauses
        clauses.add(rule)
        log.append((len(table), len(reached), len(trace), len(rule), count))
        seen_traces.append(trace)
    return 'round limit', seen_traces, log


def verify_search():
    from itertools import product
    # Compare every two-state assignment of a small alphabet with the solver.
    tests = [(((), (1,)),), (((1,), (1, 1)),), (((), (1, 1)),),
             (((), (2,)), ((1,), (2, 1)))]
    for bits in product((0, 1), repeat=len(tests)):
        rules = [c for c,b in zip(tests,bits) if b]
        for size in (1, 2):
            def brute():
                for a in product(range(size), repeat=2*size):
                    table = [[0, a[2*i], a[2*i+1]] for i in range(size)]
                    if all(any(follow(table,u)!=follow(table,v) for u,v in c) for c in rules):
                        return True
                return False
            solution = MergeSearch(rules, size).search()
            assert (solution is not None) == brute()
            if solution is not None:
                assert all(any(follow(solution,u)!=follow(solution,v) for u,v in c) for c in rules)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    from argparse import ArgumentParser
    from research.state_conflicts import CORE, certified_core
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=100)
    parser.add_argument("--states", type=int, help="Use bounded complete table search per hypothesis")
    parser.add_argument("--budget", type=int, default=500000, help="Trials per bounded table search")
    args = parser.parse_args()
    print("Modulo 9 control", witness_controls())
    verify_search()
    warm = certified_core()
    assert len(warm) == 666
    if args.states is not None and args.states < len(CORE):
        print("Infeasible by the verified 37-state obstruction.")
    else:
        if args.states is None:
            status, result, history = guided(args.rounds, CORE)
        else:
            status, result, _ = learn(args.states, args.rounds, ((pair,) for pair in warm), args.budget, CORE)
            history = [] if status in ("inductive","free on orbit") else result
        print("Status", status, "rounds", len(history))
        if history:
            print("First and last", history[0], history[-1])
            if args.states is None:
                print("Sizes", min(x[0] for x in history), max(x[0] for x in history))
                print("Multiple comparisons",sum(x[3] > 1 for x in history))
                print("Product cuts", sum(x[4] for x in history))
        if status in ("inductive", "free on orbit"):
            print(result)
