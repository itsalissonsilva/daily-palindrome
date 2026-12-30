"""Small regression cases for the five investigations. Run with assertions enabled."""
import unittest

from research import matrix_cone, order_two_threshold, quotient_certificate, radix_thresholds
from research.monoid_insertions import return_word
from research.quotient_crosscheck import layers
from research.singular_certificate import add, free
from research.survival_minor import folded


class FiveInvestigations(unittest.TestCase):
    def test_branch_and_replays(self):
        self.assertEqual(list(layers(41))[-1], (40, 1, 1, 2, 2, 1))
        self.assertEqual(quotient_certificate.verify()[0], 10)
        order_two_threshold.check()

    def test_joint_return(self):
        # 2 leaves the initial state and 12 brings it back.
        a, b = (1, 1, 0), (0, 2, 2)
        self.assertEqual(return_word(0, a, b), "212")
        self.assertIsNone(return_word(0, (1, 1), (0, 1)))

    def test_decimal_order_two(self):
        x, y = 375665555562, 376556555562
        self.assertEqual(quotient_certificate.signature(x), quotient_certificate.signature(y))
        self.assertTrue(free(add(add(x))))
        self.assertFalse(free(add(add(y))))
        self.assertEqual(folded(add(add(y)))[2], 11)

    def test_radix_lifts(self):
        for b in (2, 3, 4, 5, 10, 17):
            for odd in (False, True):
                width = radix_thresholds.verify(b, ("0110", "1001"), 2, odd, guard=b == 2)
                if b >= 4:
                    self.assertEqual(width, 12 + odd)

    def test_signed_certificate_inputs(self):
        dims = matrix_cone.FAMILIES[0]
        w = matrix_cone.anchor()
        controls = matrix_cone.stored(dims)
        self.assertEqual(len(set(controls)), len(matrix_cone.column(dims, w)))
        self.assertTrue(all(3 <= matrix_cone.first_free(v) <= 25 for v in controls))
        # The full 127-column elimination runs in research.matrix_cone.
        self.assertEqual(matrix_cone.positive_relation([[0, 1, 1], [1, 0, 1],
                                                      [3, 3, 1]], [1, 1, 1]), [2, 2, 1])


if __name__ == "__main__":
    unittest.main()
