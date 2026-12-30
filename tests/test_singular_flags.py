"""Arithmetic and representation checks for the singular flag construction."""
import unittest

from research import double_commutators, singular_flags as flags
from research.order_two_threshold import JUMPS
from research.singular_certificate import add
from research.survival_minor import folded


class SingularFlags(unittest.TestCase):
    def test_covers_and_positive_records(self):
        flags.check()

    def test_commutator_quotient(self):
        double_commutators.check()

    def test_first_exchange_contexts(self):
        x = 196
        for t in range(41):
            if t in (19, 30, 40):
                w = folded(x)
                self.assertTrue(flags.retained(flags.record(w, (flags.EARLY + flags.LATE)[t])))
                if t == 40:
                    control = JUMPS[t]
                else:
                    i = 3 if t == 19 else 2
                    control = w[:i]+(w[i+1], w[i])+w[i+2:]
                self.assertFalse(flags.positive(control))
            x = add(x)

    def test_legal_start_and_terminal(self):
        for word in ((21,), (25,), (7, 29), (1, 2, 3, 19), (12, 3, 7, 5, 20)):
            key = flags.record(word, ())
            for j in range(3):
                def low(w):
                    x = flags.realize(w)
                    for _ in range(j):
                        x = add(x)
                    return flags.free(x)
                result = any(map(low, flags.representatives(key)))
                self.assertEqual(flags.reaches_free(key, j), result)


if __name__ == "__main__":
    unittest.main()
