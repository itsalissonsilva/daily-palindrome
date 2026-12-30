import unittest

from research.first_depth import row
from research.ordered_ancestry import (CONTROL, decode, inverse, layer,
                                      lift_check, offset, parity_check, zero_check)


class OrderedAncestryTests(unittest.TestCase):
    def test_all_short_rows(self):
        self.assertEqual(parity_check(), 10467)

    def test_decoder(self):
        for n in [10, 11, 19, 55, 196, 887, 9219, 10989, 99999, 123456789]:
            for d in [1, 5, 11, 12, 21]:
                q, tapes = lift_check(n, d)
                if d >= 11:
                    self.assertEqual(decode(tapes[-11:]), q)
                self.assertEqual(inverse(q, tapes), row(n))
                self.assertIsNone(inverse((q[0]+1,)+q[1:], tapes))

    def test_ten_is_insufficient_for_this_formula(self):
        q, tapes = lift_check(9219, 10)
        self.assertEqual(sum(c[-1] for c in tapes), 6)
        self.assertEqual(max(q), 9)
        self.assertEqual(max(v % 32 for v in offset(tapes)), 25)
        with self.assertRaises(ValueError):
            decode(tapes)

    def test_delayed_failure(self):
        q, tapes = lift_check(CONTROL, 292)
        self.assertEqual(decode(tapes[-11:]), q)
        self.assertEqual(len(q), 132)
        self.assertLess(max(q), 10)
        self.assertTrue(all(any(c) for c in tapes))

    def test_zero_runs(self):
        self.assertEqual(zero_check(196, 2115), (266, 95, 5))
        # Length two can have a mixed parent under growth.
        p = (11, 0, 9, 10, 9, 0, 11)
        q, c = layer(p)
        self.assertEqual(c[-1], 1)
        self.assertIn((0, 0), list(zip(q, q[1:])))
