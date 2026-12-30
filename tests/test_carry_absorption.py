import unittest

from research.alternating_center import column_step
from research.carry_absorption import (
    MIXED, ORDINARY, STANDARD, asymmetric_pulse, born_pulse, code_return,
    invert_growth, paired_pulse, paired_seed, physical_pulse,
)
from research.exceptional_dynamics import codes
from research.mixed_seam import cap, center, digits, finite_prefix, frame
from research.seam_linear import TILE
from research.self_similar_interior import wrap


class AbsorptionTests(unittest.TestCase):
    def test_paired_family(self):
        a = paired_seed([])[:14]
        self.assertEqual(cap(cap(a, 5), 6),
                         [17, 6, 11, 4, 7, 2, 13, 13, 1, 1, 12, 2, 13, 4, 8, 13])
        for choices in ([True], [True, True], [True, False, True], [True]*15):
            rows = paired_pulse(choices)
            self.assertEqual(len(rows[0]), 35+24*len(choices))
            self.assertEqual((rows[0][6], rows[8][6]), (12, 13))
        n = int(digits(paired_seed([True])))
        for _ in range(8):
            n += int(str(n)[::-1])
        self.assertEqual(n, 935241671061624703575296424703575296424703575296427161067132638)

    def test_physical_wave(self):
        self.assertEqual(digits(physical_pulse()[0]), "949910220947649012009848")
        for k in (1, 2, 12):
            states = physical_pulse(k)
            self.assertEqual(len(states[0]), 24+12*k)
            for p, q in zip(states[::2], states[1::2]):
                self.assertEqual(invert_growth(q), codes(p)[0])

    def test_birth(self):
        states = born_pulse()
        self.assertEqual(digits(states[0]), "97732223134322243031213768")
        a = cap(states[10][:12], 0)
        with self.assertRaisesRegex(ValueError, "second growth edge"):
            cap(a, 1)

    def test_off_center(self):
        states = asymmetric_pulse()
        self.assertEqual(digits(states[0]), "9441309259341214214120429429020448")
        self.assertEqual(states[10][8:15], [2, 10, 14, 12, 14, 10, 17])
        for p, q in zip(states[::2], states[1::2]):
            self.assertEqual(invert_growth(q), codes(p)[0])

    def test_reset_aliases(self):
        for c in (STANDARD, ORDINARY, MIXED):
            _, b, z, out = frame(c)
            self.assertEqual(codes(b)[0], [6, 6, 8, 8, 6, 6])
            self.assertEqual(z, [12, 14, 16, 14, 12])
            self.assertEqual(out, center(7)[1:-1])
        a = wrap([17, 3, 9, 6, 12], [])
        b = wrap([17, 3, 9, 15, 12], [])
        self.assertEqual([codes(p)[0][2] for p in (a, b)], [9, -1])
        self.assertNotEqual(column_step(a), column_step(b))

    def test_control(self):
        a = finite_prefix()
        self.assertIsNone(code_return(a))
        x = a
        for t in range(24):
            x = cap(x, t)
        expected = a+TILE*2
        self.assertEqual(sum(i != j for i, j in zip(x, expected)), 72)
        u, v = [codes(wrap(p, center(0)))[0][:len(x)] for p in (x, expected)]
        self.assertEqual(sum(i != j for i, j in zip(u, v)), 71)
        self.assertEqual((u[42], v[42]), (1, 2))
