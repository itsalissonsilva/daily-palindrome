"""Independent checks on full integer orbits and selected carry interfaces."""
import unittest

from research.ordered_descent import (
    certify, exterior, insert_step, integer, observed, recurrence, step,
    verify_probes, wrap,
)
from research.termination import raw, rows


class OrderedDescent(unittest.TestCase):
    def test_periodic_edge_counts(self):
        verify_probes()

    def test_guarded_context(self):
        p = (15,16,15)
        for b in [(13,0),(13,9)]:
            cut,q = insert_step(b,p)
            self.assertEqual(observed(b,p),(cut.word,q))
        self.assertIsNone(insert_step((13,9),(9,18,9)))
        self.assertIsNone(insert_step((15,15),p))
        self.assertEqual(insert_step((9,), (9,9))[0].word,(18,))

    def test_formula(self):
        # Vary only the two increments into the boundary and the carry-run length.
        # Includes all-9 inner words, one-digit inner words and odd centers.
        for r in (0,1,2,7):
            for x in (0,4,9,10,18):
                for a in (2,9,10,16):
                    b = (a,)+(9,)*r+(x,)
                    for p in [(8,), (14,), (9,9), (9,)*8, (9,14,9),
                              (18,0,18), (7,18,7), (9,2,2,9), (10,9,9,10)]:
                        got = insert_step(b,p)
                        expected = observed(b,p)
                        self.assertEqual(None if got is None else (got[0].word,got[1]),
                                         expected, (b,p))
                        y = next(iter(rows(integer(wrap(b,p)),1)))
                        self.assertEqual(raw(y.n+int(str(y.n)[::-1])),step(wrap(b,p))[0])

    def test_reset_example(self):
        p = (13,0,0,8,8,0,0,13)
        b = (13,0,0,6,2,0)
        paths = []
        for k in (0,1,2,5):
            n = integer(wrap(b*k,p))
            paths.append((k,list(rows(n,6))))
        for j,g in enumerate([1,0,0,1,0]):
            cut,q = insert_step(b,p)
            self.assertEqual((cut.growth,cut.incoming),(g,int(j==3)))
            for k,seq in paths:
                self.assertEqual(seq[j].growth,g)
                self.assertFalse(seq[j+1].palindrome)
                self.assertEqual(raw(seq[j+1].n),wrap(cut.word*k,q))
            b,p = cut.word,q
        self.assertIsNone(insert_step(b,p))

    def test_both_gsg_transfers(self):
        for separator in (9,18):
            for r in (1,3,5,13,49):
                p = (17,16,16,17)
                b = (17,16,separator)+(5,4)*((r+1)//2)+(0,)
                for j,g in enumerate((1,0,1)):
                    cut,q = insert_step(b,p)
                    self.assertEqual((cut.growth,cut.incoming),(g,int(j==2)))
                    self.assertEqual(observed(b,p),(cut.word,q))
                    if j == 0:
                        v = 15 if separator==9 else 14
                        self.assertEqual(cut.word[-r-2:],(v,)+(9,)*r+(4,))
                        prefix = (8,15,6,15) if separator==9 else (8,15,16,14)
                        self.assertEqual(cut.word,prefix+(9,)*r+(4,))
                        self.assertEqual(q,(8,15,14,15,8))
                    if j == 2:
                        h = r+1+int(separator==18)
                        prefix = (17,10,14,10) if separator==9 else (17,11,14)
                        self.assertEqual(p,(17,11,10,11,17))
                        self.assertEqual(b,prefix+(9,)*h)
                        self.assertEqual(b[-h:],(9,)*h)
                        self.assertGreaterEqual(b[-h-1],10)
                        self.assertEqual(cut.word[-h+1:],(0,)*(h-1))
                        self.assertTrue(1<=cut.word[-h]<=9)
                    b,p = cut.word,q

    def test_short_transfer_fails(self):
        b,p = (17,16,9,5,4,0),(17,16,16,17)
        self.assertEqual(integer(wrap(b,p)),9995409978000078)
        for j in range(6):
            cut,q = insert_step(b,p)
            self.assertEqual(cut.incoming,int(j==2))
            self.assertEqual(observed(b,p),(cut.word,q))
            b,p = cut.word,q
        self.assertEqual(b[-1],4)
        self.assertIsNone(insert_step(b,p))
        self.assertIsNone(observed(b,p))

    def test_blocked_14(self):
        # The borderline value 14 with arbitrarily long transmitting nines.
        p = (17,16,16,17)
        for length in (1,2,11,25):
            b = (17,16)+(9,)*length+(4,0)
            first,q = insert_step(b,p)
            self.assertEqual(first.word[-2:],(14,4))
            second,r = insert_step(first.word,q)
            self.assertEqual(second.word[-2:],(8,9))
            self.assertEqual(step(r)[1],1)
            self.assertIsNone(insert_step(second.word,r))
            self.assertIsNone(observed(second.word,r))

    def test_advance(self):
        for b in [(18,0,0),(17,16,0),(13,9,0,0),(12,18,10,0),(15,9,0)]:
            cut = exterior(b,1)
            self.assertEqual(cut.incoming,0)
            right = lambda a: max(i for i,v in enumerate(a) if v)
            self.assertEqual(right(cut.word),right(b)+1)

    def test_checkpoint_context(self):
        self.assertEqual(recurrence()['actual_width'],391)
        self.assertFalse(certify((13,0), (15,16,15), 2))
