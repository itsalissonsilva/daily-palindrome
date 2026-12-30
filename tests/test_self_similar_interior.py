import unittest

from research.alternating_center import Exterior, center_pair, column_step
from research.regeneration_ancestry import B, TARGET, block
from research.self_similar_interior import (
    MIXED, complement, interior_step, periodic_pair, renew, ring_pair, tiled, wrap,
)


class InteriorTests(unittest.TestCase):
    def test_cyclic_mixed_and_finite(self):
        q_ref = [[2, 9, 16, 9], [16, 16, 2, 2], [9, 8, 9, 10], [10, 8, 8, 10]]
        row = Exterior(0).seed_row(list(MIXED[0]) * 24, 1)
        start = len(row)//2
        for i, a in enumerate(MIXED):
            self.assertEqual(row[start:start+4], list(a))
            q, b = ring_pair(a)
            self.assertEqual(q, q_ref[i])
            self.assertEqual(b, list(MIXED[(i+1) % 4]))
            self.assertEqual(complement(a), list(a[2:] + a[:2]))
            row = column_step(row)
            self.assertEqual(row[start:start+4], q)
            row = column_step(row)
        self.assertEqual(row[start:start+4], list(MIXED[0]))

    def test_cyclic_uniform_stay(self):
        for high in (False, True):
            a = tiled(96, 2, high)
            row = Exterior(0).seed_row(a, 1)
            start = len(row)//2
            for i in range(12):
                self.assertEqual(row[start:start+6], tiled(6, i+2, high))
                a = periodic_pair(a, high)
                self.assertEqual(a, tiled(96, i+3, high))
                row = column_step(column_step(row))

    def test_short_interior_map(self):
        c = TARGET
        for _ in range(6):
            t, x = c[3], c[4:-4]
            for phase in range(4):
                x, bit = interior_step(x, t, phase)
                c = center_pair(phase % 2, c)
                cut = 4+5*(phase+1)
                self.assertEqual(c[cut:-cut], x)
                if phase < 3:
                    self.assertEqual(bit, (0, 1, t)[phase])
            c = c[20:-20]
            self.assertEqual(c, wrap(B[:3]+[bit], x))
        self.assertIsNone(renew(c[3], c[4:-4]))

    def test_handoff_both_bits(self):
        for t in (0, 1):
            for x in ([0], [9]*36, [18], TARGET, [15, 15], B[4:]+B[4:][::-1]):
                y = renew(t, x)
                actual = block(wrap(B[:3]+[t], x))
                if y is not None:
                    self.assertEqual(actual, wrap(B[:3]+[y[0]], y[1]))
                else:
                    self.assertNotIn(actual[:4], (B[:3]+[0], B[:3]+[1]))


if __name__ == "__main__":
    unittest.main()
