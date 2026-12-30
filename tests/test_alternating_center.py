import unittest

from research.alternating_center import (Exterior, check_induction, column_step,
                                         finite_family, protected_length, verify_period,
                                         center_pair, check_phase_alignment, reduced_pair)
from research.first_depth import realize, row, step


class CenterTests(unittest.TestCase):
    def test_ext_and_modular_period(self):
        for i in range(3):
            e = Exterior(i)
            self.assertTrue(e.check())
            verify_period(e)
            self.assertGreater(protected_length(e, len(e.A[0])+e.period, 8)[0],
                               len(e.A[0])+1)
        check_induction()

    def test_closure_with_consumption(self):
        e = Exterior(2)
        for k, core in [(1, ()), (2, (0,)), (3, (9,)*35+(18,)+(9,)*35),
                        (4, (12, 1, 13, 13, 1, 12))]:
            p = finite_family(k, core)
            x = realize(p)
            for t in range(80*k):
                self.assertEqual(p[0], 8 if t%2 else 17)
                y = step(x)
                self.assertEqual(len(str(y))-len(str(x)), 1-t%2)
                self.assertNotEqual(str(y), str(y)[::-1])
                p = column_step(p)
                self.assertEqual(tuple(p), row(y))
                x = y
                if (t+1)%80==0:
                    left = (e.A[0] + e.B[0]*(k-(t+1)//80))[:-1]
                    self.assertEqual(p[:len(left)],left)

    def test_commutation_and_integer_replay(self):
        for i in range(3):
            e=Exterior(i)
            for core in ([], [0], [18], [9]*100, [17, 9, 8, 9, 17]):
                new=e.advance(core)
                self.assertEqual(len(new),len(core)+2*e.period+4)
                self.assertEqual(e.advance(e.insert(core)),e.insert(new))
                x=realize(e.seed_row(core,3))
                for _ in range(8):
                    x=step(x)
                dest,delta=e.quotient(core)
                self.assertEqual(row(x),tuple(e.seed_row(dest,3+delta)))
                self.assertEqual(len(dest),len(core)+4-2*e.period*delta)
                self.assertEqual(e.reduce(dest),(dest,0))

    def test_unbounded_single_step_reduction(self):
        e=Exterior(0)
        # The second letter 4 is between two non-nines. Both 4 and 13 give
        # reduced value 4 on growth, so the perturbation is erased exactly.
        core=e.insert([],3)
        core[1]=core[-2]=13
        self.assertEqual(e.reduce(core),(core,0))
        self.assertEqual(e.advance(core),e.insert(e.advance([]),3))
        self.assertGreaterEqual(e.quotient(core)[1],2)

    def test_two_phase_formula(self):
        check_phase_alignment()
        for i in (0,1):
            e=Exterior(i)
            other=Exterior(1-i)
            for c in ([],[18],[0,0],[9]*100,[18,9,0,9,18],e.B[0]+e.B[0][::-1]):
                h=center_pair(i,c)
                self.assertEqual(len(h),len(c)+11)
                self.assertEqual(center_pair(i,e.insert(c)),other.insert(h))
                x=realize(e.seed_row(c,1))
                p=list(row(step(step(x))))
                self.assertEqual(p[len(e.A[0])+15:-(len(e.A[0])+15)],h)
                for j in range(1,4):
                    h=center_pair((i+j)%2,h)
                self.assertEqual(h,e.advance(c))
                phase,mid,total=i,c,0
                for _ in range(4):
                    phase,mid,gain=reduced_pair(phase,mid)
                    total+=gain
                self.assertEqual((phase,mid,total-1),(i,*e.quotient(c)))


if __name__=="__main__":
    unittest.main()
