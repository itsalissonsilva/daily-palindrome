import unittest

from research.ramsey_clique import clique, cut_control, cut_order, run
from research.ramsey_decimal import (
    audit_cuts, bound, comb_obstruction, delay_control, forced_outer,
    outer_certificate, pair_color, segment,
)
from research.ramsey_pin import check_pin, PIN, solver_api
from research.alternating_center import Exterior, column_step


class RamseyChecks(unittest.TestCase):
    def test_cut_order(self):
        self.assertTrue(cut_control().v)
        for bit in (0, 1):
            q, delta, accept = cut_order(bit)
            x, y = (9, 0, '|', 5), (0, 1, '|', 0, 5)
            self.assertEqual(accept(run(delta, q, x, y)), not bit)
            self.assertFalse(accept(run(delta, q, x, (9, 0, '|', 1))))
            self.assertFalse(accept(run(delta, q, x, (9, 0, 1, '|'))))

    def test_chain_is_not_clique(self):
        def delta(q, a, b):
            return min(2, q+int(a is None))
        self.assertIsNone(clique(('a',), 0, delta, lambda q: q == 1))

    def test_nonempty_comb_ends(self):
        # The only legal words are a b* c.
        def delta(q, a, b):
            def advance(s, z):
                if z is None:
                    return s
                return {(0,'a'):1, (1,'b'):1, (1,'c'):2}.get((s,z),3)
            return advance(q[0], a), advance(q[1], b)
        c = clique('abc', (0,0), delta, lambda q: q == (2,2))
        self.assertIsNotNone(c)
        self.assertTrue(c.u and c.w and len(c.v)>len(c.w))
        for i,j in ((0,1),(1,2),(1,5)):
            self.assertEqual(run(delta,(0,0),c.word(i),c.word(j)), (2,2))

    def test_aligned_obstruction(self):
        family = comb_obstruction()
        self.assertEqual(pair_color(family.word(3), family.word(6)), pair_color(*segment()))

    def test_size_and_boundary(self):
        self.assertEqual(bound(1),9)
        self.assertEqual(bound(10),675)
        for seed in (1, 9, 29, 196, 10**60, 10**60-1):
            audit_cuts(seed, 180, range(1, 36))
        ranks = outer_certificate()
        self.assertEqual(max(ranks.values()), 8)
        for a in ranks:
            if ranks[a]:
                self.assertEqual(ranks[a], 1+ranks[forced_outer(a)])

    def test_legal_finite_controls(self):
        self.assertEqual(delay_control(4),254)
        for i in range(3):
            exterior = Exterior(i)
            p = exterior.seed_row([2], 5)
            for j in range(16):
                self.assertEqual(tuple(p[:3]), (17,)+PIN[(j-1)%4])
                p = column_step(column_step(p))

    def test_symbolic_prefix(self):
        try:
            solver_api()
        except ImportError:
            self.skipTest("optional z3-solver unavailable")
        self.assertEqual(check_pin(positive=True)[0], "sat")
        self.assertEqual(check_pin()[0], "unsat")
        self.assertEqual(check_pin(4, 0, 4, periodic=True,
                                   fourth=(7,14,14,8,7))[0], "sat")
        self.assertEqual(check_pin(5, 0, 2, observe=4,
                                   fourth=(7,14,14))[0], "unsat")
