import unittest

from research.structural_separator import fa, decide, features
from research.spectral_twins import check, check_prefix, matching_prefix
from research.first_depth import row, step
from research.width_gap import advance


class StructuralTests(unittest.TestCase):
    def test_positive_and_negative_controls(self):
        part, _ = features()
        result = decide(part, 196, fa.dfa_mod9(0))
        self.assertTrue(result['closed'])
        self.assertEqual(result['colors'], 12)
        self.assertFalse(decide(part, 99, fa.dfa_mod9(0))['closed'])
        lost = decide(part, 196)
        self.assertFalse(lost['closed'])
        self.assertEqual(lost['chain'], [])

    def test_edge_representatives(self):
        bad = fa.dfa_F()
        part, _ = features(bad, fa.preimage_dfa(fa.FoldedTransducer(), bad))
        n = 196
        for _ in range(2115):
            n = step(n)
        answer = decide(part, n)
        self.assertFalse(answer['closed'])
        self.assertEqual(len(answer['chain']), 2)
        previous = part.run_state(fa.encode_int(n))
        for w in answer['chain']:
            self.assertEqual(part.run_state(w), previous)
            x = fa.decode_one_int(w)
            previous = part.run_state(fa.encode_int(step(x)))
        self.assertEqual(previous, part.run_state(answer['terminal']))
        self.assertTrue(bad.accepts(answer['terminal']))

    def test_spectral_collision(self):
        comparison = check()
        self.assertEqual(comparison[0][1][3:5], (7960, 96028))
        self.assertEqual(comparison[1][1][3:5], (7802, 82138))
        self.assertEqual(comparison[2][2][5], 9)
        self.assertTrue(comparison[3][2][-1])
        check_prefix()
        for m in [23, 24, 441]:
            x = matching_prefix(m)
            for _ in range(4):
                self.assertGreaterEqual(max(row(x)), 10)
                x = step(x)
            self.assertLess(max(row(x)), 10)

    def test_prefix_branch(self):
        for r in range(9):
            for y, g in advance((12, 11, 9, r)):
                self.assertEqual((g, y), (1, (3, 5, 1, 10+r)))
                for z, s in advance(y):
                    self.assertEqual((s, z[:2]), (0, (6, 10)))
                    for w, h in advance(z):
                        self.assertEqual((h, w[0]), (0, 13))
