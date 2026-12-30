import unittest
from research.alternating_center import Exterior
from research.regeneration_ancestry import TARGET
from research.three_boundary import check_cut, invert_pair, trace
from research.three_boundary_mod9 import construct, op
from research.three_driven import errors, physical, check
from research.three_lift import validate
from research.three_certificate import pull, certify


class BoundaryTests(unittest.TestCase):
    def test_current_lift(self):
        for t in range(36):
            validate(physical(t))
        half = [17, 0, 9, 9, 9, 9, 18, 0, 15]
        bits = validate(half + half[::-1])
        self.assertEqual((bits[2], bits[3], bits[7]), (0, 1, 1))
        half = [17, 1, 8, 1, 8, 1, 8, 17]
        self.assertEqual(validate(half + half[::-1]), {})

    def test_periodic_pull(self):
        p = Exterior(0).seed_row(TARGET, 3)
        rows, currents, edge, end = [], [], [], []
        for t in range(4):
            q, y, g, k = trace(p)
            validate(p)
            self.assertEqual((k[34], g[34], g[-35], g[-36]), (0, t%2, t%2, t%2))
            rows.append(p[:34])
            edge.append(p[34])
            currents.append(k[:34])
            end.append(g[34])
            p = y
        self.assertEqual(p[:35], rows[0]+edge[:1])
        self.assertEqual(pull(currents, edge, end, [{26: 1}, {}, {}, {25: 0, 26: 0}]), rows)
        with self.assertRaisesRegex(ValueError, "edge residue"):
            certify([trace(physical(t))[3][:10] for t in range(36)], phase=2)

    def test_physical_flux_and_inverse(self):
        for i in (0, 1, 2):
            rows = [Exterior(i).seed_row(TARGET, 3)]
            currents = []
            for t in range(12):
                row = rows[-1]
                self.assertEqual(row[:3], [[17,13,14], [17,5,0], [17,6,11],
                                           [17,8,17]][t % 4])
                q, y, g, k = trace(row)
                self.assertTrue(all(abs(c) <= 1 for c in k))
                self.assertEqual(k[:3], [-1, int(t%4 in (1, 2)), 0])
                if t:
                    self.assertEqual(invert_pair(y, g, old), row)
                old = g
                rows.append(y)
                currents.append(k)
            for m in (1, 4, 9):
                self.assertEqual(check_cut(rows, currents, m), 12-m)

    def test_modular_bridge(self):
        p, f = construct()
        self.assertEqual(len(p), 192)
        self.assertEqual(p[0], [2,5,8,2]*9)
        self.assertEqual((p[0][0]+p[1][0], f[1][0]), (7,1))
        # The 4-periodic aggregate has zero alternating projection.
        for a, steps in (([1] + [0]*8, 27), ([0,4,5,1], 24)):
            b = a
            for _ in range(steps):
                b = op(b)
            self.assertEqual(a, b)

    def test_external_corrections(self):
        for copies in (2, 4, 31):
            check(copies, 72)
            self.assertEqual(errors(0, copies), {6: (2,1)})
            self.assertEqual(physical(36, copies), physical(0, copies+12))
            self.assertEqual(sum(len(errors(i, copies)) for i in range(36)), 34)

    def test_affine_clock(self):
        for sign in (1, -1):
            s = [0]
            for x in [4,1,1]*4:
                s.append((4*s[-1]+4*sign*x) % 9)
            self.assertEqual(len(set(s[:9])), 9)
            self.assertTrue(all((a+6*sign-b)%9 == 0 for a,b in zip(s,s[3:])))


if __name__ == "__main__":
    unittest.main()
