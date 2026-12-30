"""Exact pullbacks on finite reflected middles for the decimal GS construction."""
from dataclasses import dataclass
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
ITINERARY = tuple(map(tuple, json.loads((ROOT / 'return_0001.json').read_text())['itinerary']))
P, F, H = (9, 12, 11, 7), (1, 1, 1, 0), (1, 0, 0, 1)
ALL = (1 << 11) - 1


@dataclass
class Reader:
    """A Moore machine on pairs. The mask selects even or one of ten odd ends."""
    edges: list
    masks: list

    def accepts(self, half, end):
        i = 0
        for a in half:
            i = self.edges[i][a]
        return bool(self.masks[i] & (1 << end))

    def require(self, prefix):
        k = len(prefix)
        if not k:
            return self
        start = 0
        for a in prefix:
            start = self.edges[start][a]
        rows = [tuple(i+1 if a == x else k+1 for a in range(19))
                for i, x in enumerate(prefix)]
        todo, index, masks = [start, None], {start: k, None: k+1}, [0]*k
        for i in todo:
            if i is None:
                rows.append((k+1,)*19)
                masks.append(0)
                continue
            for j in self.edges[i]:
                if j not in index:
                    index[j] = k+len(todo)
                    todo.append(j)
            rows.append(tuple(index[j] for j in self.edges[i]))
            masks.append(self.masks[i])
        return Reader(rows, masks)

    def minimize(self):
        labels = self.masks
        while True:
            index, new = {}, []
            for mask, row in zip(self.masks, self.edges):
                key = (mask, tuple(labels[j] for j in row))
                new.append(index.setdefault(key, len(index)))
            if new == labels:
                break
            labels = new
        return Reader([line for _, line in index], [m for m, _ in index])


def preimage(target, phase, growth):
    """Read one normalization backwards, including the change of center on G."""
    if growth:
        start = (F[phase], (0, P[phase] % 10), None if phase == 0 else (0, (P[phase]+1) % 10))
    else:
        start = (0, None, (0, 0)) if H[phase] else (0, (0, 0), None)
    todo, index, edges, masks = [start], {start: 0}, [], []
    tr, out = target.edges, target.masks
    for state in todo:
        a, *v = state
        mask = 0
        if v[a] is not None:
            i, h = v[a]
            mask = (out[i] >> (1+h if growth else 0)) & 1
        for d in range(10):
            b, digit = divmod(2*d+a, 10)
            if v[b] is not None:
                i, h = v[b]
                yes = out[tr[i][digit+h]] & 1 if growth else out[i] & (2 << digit)
                if yes:
                    mask |= 2 << d
        masks.append(mask)
        row = []
        for x in range(19):
            f, low = divmod(x+a, 10)
            items = []
            for e in (0, 1):
                b, high = divmod(x+e, 10)
                if v[b] is None:
                    items.append(None)
                else:
                    i, h = v[b]
                    items.append((tr[i][low+h], high) if growth else (tr[i][low+high], 0))
            key = (f, *items) if any(items) else (0, None, None)
            if key not in index:
                index[key] = len(todo)
                todo.append(key)
            row.append(index[key])
        edges.append(tuple(row))
    return Reader(edges, masks).minimize()


def pull(target, t):
    return preimage(preimage(target, t % 4, False), t % 4, True).require(ITINERARY[t % 16]).minimize()


def binary_rank(reader):
    """Span of suffix tests over F2, with one bit per reachable prefix state."""
    columns = [sum(((m >> bit) & 1) << i for i, m in enumerate(reader.masks))
               for bit in range(11)]
    pivots = {}
    todo = []

    def insert(v):
        while v:
            b = v.bit_length()
            if b not in pivots:
                pivots[b] = v
                todo.append(v)
                break
            v ^= pivots[b]

    for v in columns:
        insert(v)
    transition = list(zip(*reader.edges))
    for v in todo:
        for row in transition:
            insert(sum(((v >> j) & 1) << i for i, j in enumerate(row)))
    return len(pivots)


def on_word(reader, x):
    middle = len(x) // 2
    end = 1 + x[middle]//2 if len(x) % 2 else 0
    return reader.accepts(x[:middle], end)


def direct(middle, t, steps):
    """Check each guard independently by normalizing the entire symmetric word."""
    from .tensor_wave import fold, norm
    for offset in range(steps + 1):
        if len(middle) < 4 or tuple(middle[:2]) != ITINERARY[(t+offset) % 16]:
            return False
        if offset == steps:
            return True
        i = (t+offset) % 4
        y, r = norm(middle, F[i])
        if i == 0 and r:
            return False
        z, b = norm(fold(y + [(P[i]+r) % 10]), 0)
        if b != H[i]:
            return False
        middle = fold(z)


def check():
    """Compare exact prefix pullbacks to the unfurled carry recurrence."""
    from itertools import product
    import random
    rng = random.Random(196)
    reader = Reader([(0,)*19], [ALL]).require(ITINERARY[0])
    measurements = []
    for k in range(6):
        if k:
            reader = pull(reader, -k)
        result = len(reader.edges), binary_rank(reader)
        measurements.append(result)
        print('Pairs back, states, binary rank', k, *result)
        yes = no = 0
        for extra in range(3):
            for word in product(range(19), repeat=extra):
                half = list(ITINERARY[-k] + word)
                for end in range(11):
                    middle = half + ([2*(end-1)] if end else []) + half[::-1]
                    expected = direct(middle, -k, k)
                    assert on_word(reader, middle) == expected
                    yes += int(expected)
                    no += int(not expected)
        for _ in range(500):
            half = list(ITINERARY[-k]) + [rng.randrange(19) for _ in range(rng.randrange(20))]
            if rng.randrange(5) == 0:
                half[0] = 17
            middle = half + rng.choice([[], [2*rng.randrange(10)]]) + half[::-1]
            assert on_word(reader, middle) == direct(middle, -k, k)
        assert yes > 0 and (k == 0 or no > 0)
    assert measurements == [(4, 3), (8, 6), (190, 101), (195, 67), (122, 77), (279, 153)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    check()
