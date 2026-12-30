from itertools import product
import unittest

from research.global_cut import CNF, Cell, WAVE
from research.cut_language import START, children, count, successor, target, letter_data, forced_cycle
from research.alternating_center import Exterior
from research.exceptional_dynamics import scan


class GlobalCut(unittest.TestCase):
    def test_encoding_never_discards_a_decimal_cell(self):
        c = CNF()
        left, row, right, nxt = (Cell(c) for _ in range(4))
        aux = c.n+1
        row.encode(c, left, right, nxt)
        self.assertEqual(c.n-aux+1, 19*4)
        assignments = [0]*(c.n+1)

        def set_choice(a, index):
            assignments[a[index]] |= mask
            for j in range(index, len(a)):
                assignments[a[-1]+1+j] |= mask

        # Simultaneous truth tables for 3,040 legal input combinations.
        for i, (x, d, l, r, L, R) in enumerate(product(range(19), range(10), *([range(2)]*4))):
            mask = 1 << i
            f, a = divmod(x+l, 10)
            b, h = divmod(x+r, 10)
            q = d+a
            F, v = divmod(q+L, 10)
            H, w = divmod(q+R, 10)
            for cell, vals in ((left, (l, 0, L, 0)), (right, (0, r, 0, R)),
                               (row, (f, b, F, H)), (nxt, (0, 0, 0, 0))):
                for var, y in zip((cell.f, cell.b, cell.F, cell.H), vals):
                    if y:
                        assignments[var] |= mask
                set_choice(cell.p, x if cell is row else v+w if cell is nxt else 0)
                set_choice(cell.q, q if cell is row else 0)
                u = (d+l-b if cell is left else h+f-r if cell is row else 0)
                set_choice(cell.u, u % 12)
            assignments[aux+4*q+2*L+R] |= mask
        self.assertEqual(i+1, 3040)
        all_cases = (1 << (i+1))-1
        for clause in c.buf:
            truth = 0
            for lit in map(int, clause.split()[:-1]):
                truth |= assignments[lit] if lit > 0 else ~assignments[-lit]
            self.assertEqual(truth & all_cases, all_cases, clause)

    def test_tail_and_symmetry(self):
        labels = letter_data()
        self.assertEqual(len(labels), 84)
        for j in range(12):
            x = target(j)
            self.assertEqual(x[8:]+x[:8], target((j+2) % 12))
            for a, row in zip(x, WAVE):
                self.assertEqual(labels[a], row[j][0])
            self.assertEqual(successor(x, tuple(w[(j+1) % 12][0] for w in WAVE)),
                             target((j+1) % 12))

    def test_physical_edges(self):
        for k in range(3):
            ex = Exterior(k)
            rows = [a+b*3 for a, b in zip(ex.A, ex.B)]
            bits = [(scan(p, 0), scan(p[::-1], 0)[::-1]) for p in rows]
            cols = (START,)*4
            for j in range(len(ex.A[0])+len(ex.B[0])):
                if j:
                    cols = successor(cols, tuple(p[j] for p in rows[::2]))
                for i in range(4):
                    f, b = bits[2*i]
                    F, H = bits[2*i+1]
                    self.assertIn(((rows[2*i][j]+b[j+1]) % 10, f[j], b[j+1],
                                   F[j], H[j+1]), cols[i])

    def test_temporal_wrap(self):
        cycle = [(13, 14), (5, 0), (6, 11), (8, 17)]
        self.assertEqual(forced_cycle(), {v: {cycle[(k+1) % 4]} for k, v in enumerate(cycle)})
        src = (START,)*4
        self.assertEqual(count(src), len(list(children(src))))
        a = successor(src, (13, 5, 6, 8))
        b = successor(a, (14, 0, 11, 17))
        self.assertEqual(count(a*12), 1)
        self.assertEqual(count(b*12), 3237705381)


if __name__ == "__main__":
    unittest.main()
