import random
import unittest

from research.complement_transport import (
    certificate, check_certificate, check_nines, example_reader, orbit, padded, read,
    realize, row, step,
)


class TransportTests(unittest.TestCase):
    def test_anchor_and_failure(self):
        x = orbit(196, 2115)
        self.assertEqual(check_certificate(x), ((0, 2), (18, 16), (151, 410)))
        self.assertEqual(check_nines(x), 42)
        y = orbit(1000206827388999999095750, 290)
        self.assertEqual(check_certificate(y)[:2], ((4, 8), (14, 10)))
        self.assertIsNone(certificate(row(step(y))))
        self.assertEqual(max(row(step(step(y)))), 9)

    def test_mixed_runs(self):
        for length in (1, 2, 10, 75):
            for outer, flank in ((1, 18), (16, 1), (9, 10)):
                half = (outer,) + (9,)*length + (flank,)
                for center in ((), (8,)):
                    x = realize(half + center + half[::-1])
                    self.assertEqual(check_nines(x), 2)
        self.assertEqual(check_nines(99), 0)

    def test_complementary_intervals(self):
        rng = random.Random(196)
        for outer in (3, 15):
            for _ in range(100):
                core = (rng.choice([2, 17]),) + tuple(rng.randrange(19) for _ in range(12)) + (5,)
                other = tuple(18-a for a in core)
                half = (outer,) + core + (rng.randrange(19),) + other
                x = realize(half + (8,) + half[::-1])
                check_certificate(x)
                self.assertIsNotNone(certificate(row(x)))
                q = row(step(x))
                for i in range(2, 1+len(core) if outer > 9 else len(core)):
                    self.assertEqual(q[i] + q[i+len(core)+1], 18)

    def test_periodic_exceptions_can_be_arbitrarily_long(self):
        for copies in (1, 2, 17, 90):
            for outer, unit in [(1, (4, 4, 14, 14)), (1, (4, 4, 9, 14, 14, 9)),
                                (10, (2, 7)), (10, (0, 9, 0, 9))]:
                # Trim final nines so every internal nine has its intended flanks.
                a = unit * copies
                if a[-1] == 9:
                    a += (unit[0],)
                b = tuple(18-x for x in a)
                half = (outer, 0) + a + (0,) + b + (0,)
                for center in ((), (0,)):
                    p = half + center + half[::-1]
                    n = realize(p)
                    q = row(step(n))
                    self.assertGreaterEqual(max(p), 10)
                    self.assertEqual(len(q)-len(p), int(outer == 10))
                    self.assertLessEqual(max(q), 9)
                    self.assertIsNone(certificate(p))

    def test_padding(self):
        p = row(orbit(196, 2115))
        for center in ((), (0,), (18,)):
            original = p[:441] + center + p[441:]
            shadow = padded(original, example_reader, (0, 0), 2)
            self.assertEqual(len(shadow), len(original))
            self.assertEqual(shadow[0], original[0])
            self.assertEqual(read(shadow[:441], example_reader, (0, 0)),
                             read(original[:441], example_reader, (0, 0)))
            y = step(realize(shadow))
            self.assertLessEqual(max(row(y)), 9)
            self.assertEqual(str(step(y)), str(step(y))[::-1])

    def test_single_blank_and_noninvertible_letters(self):
        def reset(state, a):
            return a if a else state
        for center in ((), (10,)):
            half = (18, 9, 10, 1)*20
            p = half + center + half[::-1]
            shadow = padded(p, reset, 0, 1)
            self.assertLessEqual(max(row(step(realize(shadow)))), 9)
            separated = (18, 0, 9, 0, 10, 0)
            y = step(realize(separated + center + separated[::-1]))
            self.assertEqual(max(row(y)), 9)


if __name__ == "__main__":
    unittest.main()
