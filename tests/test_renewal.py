import unittest
from collections import Counter, defaultdict
from research.credit_debt import witness
from research.credit_reverse import gap, low_rows
from research.energy_tail import step, pairs
from research.sparse_renewal import scalar, controls, need, horizon


class RenewalTests(unittest.TestCase):
    def test_debts_against_direct_arithmetic(self):
        reachable = defaultdict(set)
        for n in range(1,10000):
            x = n
            for depth in range(1,5):
                if gap(pairs(x)) <= 0:
                    break
                x = step(x)
                if x >= 10000:
                    break
                reachable[depth].add(tuple(pairs(x)))
        for width in range(1,5):
            for target in low_rows(width,Counter()):
                for d in range(1,5):
                    got = witness(target,d)
                    self.assertEqual(got is not None,target in reachable[d],(target,d))
                    self.assertIsNone(witness(target,d,300))

    def test_forced_interval(self):
        for t in range(261,10001):
            k = need(t)
            self.assertGreater(k,0)
            self.assertGreaterEqual(t-k,260)
            self.assertGreaterEqual(horizon(t-k),k)
            if t-k>260:
                self.assertLess(horizon(t-k-1),k+1)

    def test_loss_controls(self):
        self.assertEqual([(t,first) for _,t,first,_ in controls()],[(312,308),(457,457)])
        failed, first, low, _ = scalar(0,196,650)
        self.assertEqual(failed,[(395,6),(396,5),(400,6),(401,5),(537,8),(538,7)])
        self.assertIsNone(low)
        self.assertIsNone(first)

    def test_overlap(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional vectorized replay")
        from research.sparse_renewal import late
        _,_,_,x = scalar(0,196,260)
        failed,_,_,end = scalar(260,x,650)
        fast,_,_,width = late(x,260,650)
        self.assertEqual(failed,fast)
        self.assertEqual(width,len(str(end)))
