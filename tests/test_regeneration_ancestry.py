import unittest

from research.alternating_center import Exterior, center_pair
from research.regeneration_ancestry import (
    B, TARGET, block, first_half, handoff, next_bit, returns,
)
from research.relay_regeneration import growth_code


def wrap(a, c):
    return a + c + a[::-1]


class RegenerationAncestryTests(unittest.TestCase):
    def test_physical_blocks(self):
        e = Exterior(0)
        c = TARGET
        for j in range(9):
            w = e.advance(c)
            self.assertEqual(first_half(first_half(c)), w)
            self.assertEqual(returns(c), j < 8)
            self.assertEqual(w[:20] == B, j < 8)
            if j < 7:
                self.assertEqual(handoff(c)[1:5], (0, 1, int(j == 6), int(j == 6)))
                self.assertEqual(next_bit(c), 0 if j < 6 else None)
            if j == 8:
                self.assertIsNone(block(c))
                break
            c = block(c)
            self.assertEqual(c, w[20:-20])

    def test_return_and_signals(self):
        e = Exterior(0)
        for tail in ([], [18], [9]*60, [0]*33, TARGET):
            for a in ([], [7, 4], [7, 4, 15, 0], [16, 13, 6, 10], [8], [3],
                      [7, 4, 15, 1, 15, 9, 0, 17, 18, 11, 10, 5, 1, 5]):
                c = wrap(a, tail)
                w = e.advance(c)
                self.assertEqual(returns(c), w[:20] == B)
                z = growth_code(0, c)
                if z[:2] == [7, 4]:
                    self.assertTrue(returns(c))
                if z[:4] in ([7, 4, 6, 0], [7, 4, 6, 1]):
                    out = growth_code(0, w[20:-20])
                    expect = out[3] if out[:4] in ([7, 4, 6, 0], [7, 4, 6, 1]) else None
                    self.assertEqual(next_bit(c), expect)
                    t, d, second, h, last, _ = handoff(c)
                    if (d, second, h) == (0, 1, t):
                        self.assertEqual(w[20:24], [7, 4, 15, last])
                        self.assertEqual(expect, last)

    def test_exception_transmits_once(self):
        c = wrap([7, 4, 15, 1, 15, 9, 0, 17, 18, 11, 10, 5, 1, 5], [])
        self.assertEqual(handoff(c)[:5], (1, 0, 1, 0, 1))
        self.assertEqual(next_bit(c), 0)
        y = block(c)
        self.assertEqual(y[:5], [7, 4, 15, 9, 9])
        self.assertEqual(growth_code(0, y)[:5], [7, 4, 6, 0, 0])
        self.assertEqual(handoff(y)[2], 0)
        self.assertIsNone(next_bit(y))

    def test_repair_is_delayed(self):
        altered = [12, 3, 2] + B[3:]
        for tail in ([], TARGET, [9]*42):
            a, b = wrap(B, tail), wrap(altered, tail)
            self.assertNotEqual(center_pair(0, a), center_pair(0, b))
            self.assertEqual(first_half(a), first_half(b))
            self.assertEqual(block(b), first_half(first_half(tail)))


if __name__ == "__main__":
    unittest.main()
