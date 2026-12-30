import unittest
from fractions import Fraction
from research import termination as t


class Termination(unittest.TestCase):
    def test_palindrome_restart(self):
        for m in (1,2,6,31,128):
            L = 2*m-1
            seq = list(t.rows(t.palindrome_restart(m),m+2))
            self.assertFalse(seq[0].palindrome)
            self.assertEqual(str(seq[1].n),"1"*L+"8"*L+"1"*L)
            self.assertTrue(seq[1].palindrome)
            self.assertFalse(any(x.palindrome for x in seq[2:]))
            for j,row in enumerate(seq[1:-1]):
                p = t.raw(row.n)
                a = (2,4,8,16,14,10)[j%6]
                self.assertEqual(p[j:L-j],(a,)*(L-2*j))
                self.assertEqual(p[L+j:2*L-j],(18-a,)*(L-2*j))

    def test_isolated_failure(self):
        for m in (1,5,30,120):
            t.family(m)
        info = t.audit(t.DELAY,295)
        self.assertEqual((info['first_free'],info['first_hit']),(292,293))
        self.assertEqual(info['near_free'],[69,0,72])
        self.assertEqual(t.audit(29,5)['first_hit'],1)

    def test_additive_obstruction(self):
        t.local_checks()

    def test_front_and_cone(self):
        for n in (196, 89, 10**500+10**240+1, 10**300+9,
                  10**410+int('90990'*20), t.palindrome_restart(50)):
            t.audit(n,80)
        self.assertLess(Fraction(t.constants()),Fraction(1,4))

    def test_packing_multiple_groups(self):
        n = 10**1800+10**1500+10**1210+10**917+10**453+1
        seq = list(t.rows(n,16))
        self.assertGreater(t.pack(seq[0],11*15),3)
        t.check_pair(seq[0],seq[15],15,15,3)
        self.assertGreater(t.pack(seq[15],3),t.pack(seq[0],3))
