"""Independent arithmetic checks for the three tracks."""
import unittest
from itertools import product
from math import lcm

from research import temporal_growth as growth
from research import regular_cegis as learner
from research import state_conflicts as conflicts
from research.signature_algebra import insert, first_free
from research.signature_collisions import deck, alternatives
from research.singular_certificate import labels
from research.survival_minor import realize


def digits(n, base):
    result = []
    while n:
        n,d = divmod(n,base)
        result.append(d)
    return result


def number(d, base):
    n = 0
    for x in d:
        n = base*n+x
    return n


class ArithmeticTests(unittest.TestCase):
    def test_concrete_translation(self):
        # Read and reverse ordinary integers without using the folded transducer.
        for base,a,b,u,q in (
            (10, tuple(int(x,19) for x in growth.STEM),
             tuple(int(x,19) for x in growth.REPEAT), growth.LONG, growth.IMAGE),
            (16, (29,13,8,1), (15,19,10,28,23,1),
             (23,3,14,8,11,25,17,6,28,0,15), (7,11,17,22,19,21,12,8,19,13,16))
        ):
            n = len(u)
            for t in (2*n, 2*n+1):
                guard = u * (3*n+2)
                for message in (u,(base-1,)*n):
                    left = a + b*(t+1) + guard + message
                    p = left + guard
                    value = number([(z+1)//2 for z in p] + [z//2 for z in p[::-1]],base)
                    d = digits(value,base)
                    for j in range(t):
                        self.assertTrue(any(x+y >= base for x,y in zip(d,d[::-1])))
                        value += number(d,base)
                        old = len(d)
                        d = digits(value,base)
                        self.assertEqual(len(d)-old, int(j%2 == 0))
                    suffix = tuple(d[i]+d[-1-i] for i in range(len(left),len(left)+n))
                    self.assertEqual(suffix, q if message==u and t%2 else message)

    def test_teacher(self):
        self.assertEqual(learner.witness_controls(), (11,397))
        learner.verify_search()
        # The first, shortest trace has an actual change of representative.
        _,trace,_ = learner.analyze([[0]*19])
        self.assertTrue(learner.check_trace(trace, [[0]*19]))
        self.assertTrue(learner.clause(trace))
        edges = conflicts.certified_core()
        self.assertEqual(len(edges),666)
        self.assertEqual(sum(len(path)==2 for _,path in edges.values()),4)
        status,traces,log = learner.guided(3, conflicts.CORE)
        self.assertEqual(status,"round limit")
        self.assertEqual(len(set(learner.clause(t) for t in traces)), len(log))

    def test_modular_signature(self):
        a = tuple(labels(227574622))
        for k,m in ((2,4),(3,3),(4,2)):
            repeat = m*lcm(*range(1,k+1))
            while repeat < 9:
                repeat *= 2
            n = insert(227574622,1,3,2,repeat)
            self.assertEqual(first_free(n,14),14)
            b = tuple(labels(n))
            for j in range(1,k+1):
                x,y = deck(a,j),deck(b,j)
                self.assertTrue(all((x[e]-y[e])%m==0 for e in x.keys() | y.keys()))

    def test_degree_two_reconstruction(self):
        # The 16 words have an identical frame around two possible loop labels.
        words = [tuple(labels(realize((5,11,3)+w+(19,)))) for w in product((0,2),repeat=4)]
        for a in words:
            others = {b for b in words if b!=a and deck(b,2)==deck(a,2)}
            self.assertEqual(set(alternatives(a)),others)


if __name__ == "__main__":
    unittest.main()
