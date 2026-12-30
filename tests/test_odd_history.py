import unittest
from itertools import product

from research.odd_history import (
    BASE, HISTORY, ODD, accepts, compact, first_path, flat, lift, parents, realize,
    replay, row, seed, step,
)


class OddHistoryTests(unittest.TestCase):
    def test_short_certificate(self):
        self.assertEqual(compact(), (2370, [32, 32, 22, 20, 0]))

    def test_repeat(self):
        self.assertEqual(seed(0), BASE)
        self.assertEqual(seed(12) % 99, 88)
        cuts = replay(1)
        for r in (0, 2, 12):
            self.assertEqual(replay(r), cuts)
        for pair in ((1, 16), (1, 17)):
            self.assertFalse(parents(pair, "S", True))
            self.assertFalse(parents(pair, "G", True))

    def test_small_rows_against_every_mode(self):
        # Exhaust all valid positive mirror rows through width five.
        machines = {"": ODD}
        for d in range(1, 4):
            for flags in product("GS", repeat=d):
                key = "".join(flags)
                machine = machines[key[:-1]]
                machines[key] = lift(machine, key[-1]) if machine else None
        for width in range(1, 6):
            for x in product(range(19), repeat=(width+1)//2):
                if x[0] == 0 or (width % 2 and x[-1] % 2):
                    continue
                p = x + x[:width//2][::-1]
                n = realize(p)
                actual = set()
                modes = ""
                for _ in range(4):
                    q = row(n)
                    if len(q) % 2 and flat(q):
                        actual.add(modes)
                    y = step(n)
                    modes = ("G" if len(str(y)) > len(q) else "S") + modes
                    n = y
                self.assertEqual({k for k, m in machines.items() if accepts(m, p)}, actual)

    def test_longer_witness(self):
        n = BASE
        orbit = [n]
        for _ in HISTORY:
            orbit.append(step(orbit[-1]))
        machine = ODD
        for i, g in enumerate(HISTORY[:8]):
            machine = lift(machine, g)
            self.assertTrue(accepts(machine, row(orbit[-2-i])))
        self.assertEqual(first_path(n, 14)[1], HISTORY)
