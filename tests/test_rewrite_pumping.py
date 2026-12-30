import unittest

from research.rewrite_pumping import decorate, half_replay, pumped, replay
from research.termination import raw, rows


class TestRewritePumping(unittest.TestCase):
    def test_first_and_last_reset_comparison(self):
        def extrema(p):
            pairs = p[:len(p)//2]
            high = [i for i, a in enumerate(pairs) if i and a >= 10]
            low = [i for i, a in enumerate(pairs) if i and a <= 8]
            return high[0], low[0], low[-1], high[-1]

        x, middle, y = rows(993219987700078, 3)
        self.assertEqual([r.growth for r in (x, middle, y)], [1, 0, 1])
        self.assertFalse(middle.palindrome or y.palindrome)
        self.assertEqual(y.n, 9605395554836158)
        edge = (17, 16, 3, 2, 1)
        self.assertEqual(raw(x.n), edge+(16,)*5+edge[::-1])
        self.assertEqual(extrema(raw(x.n)), (1, 2, 4, 6))
        self.assertEqual(extrema(raw(y.n)), (1, 2, 4, 7))
        self.assertEqual(raw(y.n)[3], 11)
        for k in (2, 3, 7, 31):
            self.assertEqual(extrema(edge+(16,)*(2*k+1)+edge[::-1]),
                             (1, 2, 4, 4+k))

    def test_full_walks(self):
        result = replay()
        self.assertEqual(result["growths"], 90)
        self.assertEqual(result["initial"], 887)
        n = 887
        for _ in range(210):
            n += int(str(n)[::-1])
            self.assertNotEqual(str(n), str(n)[::-1])
        self.assertEqual(result["later"], n)
        z = decorate(raw(n))
        self.assertEqual(pumped(z, 0), decorate(raw(887)))
        for k in (4, 5, 17, 18):
            word = pumped(z, k)
            self.assertEqual(word[len(word)//2][0], 6 if k%2 else 16)
            self.assertEqual(word, decorate(tuple(a for a, _, _ in word)))

    def test_half_walks(self):
        result = half_replay()
        self.assertEqual(result["indices"], [1, 4166])
        self.assertEqual(sum(result["loop_lengths"]), 870)

    def test_invalid_walk(self):
        with self.assertRaises(ValueError):
            pumped(raw(887), 1)
        with self.assertRaises(ValueError):
            pumped((0,)*93, -1)
