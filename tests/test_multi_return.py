"""Independent decimal and set checks for the two-pair return calculation."""
import json
from pathlib import Path
from itertools import product
from functools import lru_cache
import unittest

from research.mixed_seam import CYCLE, requirement
from research.multi_audit import pending_windows
from research.seam_linear import TILE


@lru_cache(None)
def predecessors(z, y):
    u, f, r = z
    v = 9-u if u in (-1,10) else u
    left = (y % 2) ^ r
    result = set()
    for h in range(2):
        q = (y-left-r)//2+5*(f+h)
        if (0 <= q <= 18 and -1 <= q-v <= 10
                and (q+left)//10 == f and (q+r)//10 == h):
            result.add((q-v,left,h))
    return result


def read(states, word):
    for y in reversed(word):
        out = set()
        for z,w in states:
            u = z[0]
            for a in ([9] if u in (-1,10) else [u,u+9]):
                out.update(product(predecessors(z,y),predecessors(w,a)))
        states = out
    return states


class MultiReturn(unittest.TestCase):
    def test_tile_stability(self):
        h, target, carry = requirement(7)
        self.assertEqual((h,target,carry), (1,8,1))
        end = (target,carry,1-carry)
        states = set()
        for x,l in product(range(10,19), range(2)):
            exposed = x-10
            intermediate = (exposed+l)%10+(exposed+h)%10
            if intermediate in (target,target+9):
                w = (x-9,l,(exposed+h)//10)
                states.update((z,w) for z in predecessors(end,TILE[-1]))
        self.assertEqual(states,{((5,1,1),(4,1,0)), ((5,1,1),(9,0,0))})
        after = read(states,TILE[:-1])
        self.assertEqual(after,{(end,w) for w in
                         [(-1,1,0),(4,0,0),(5,1,1),(8,0,1),(10,0,1)]})
        self.assertEqual(read(after,TILE),after)

    def test_complement(self):
        for x,c in product(range(19), range(2)):
            g,d = divmod(x+c,10)
            self.assertEqual(divmod(18-x+1-c,10),(1-g,9-d))
        for t in range(4):
            h,q,c = requirement(t)
            self.assertEqual(requirement(t+4), (1-h,9-q,1-c))
            self.assertEqual(CYCLE[t][2][0]+CYCLE[t+4][2][0],18)
            self.assertNotEqual(CYCLE[t][2][0],9)

    def test_intervals(self):
        path = Path(__file__).resolve().parents[1]/'research'/'multi_results.json'
        data = json.loads(path.read_text())
        for rec in data['sweep']:
            n = rec['n']
            pending = set()
            for arg in pending_windows(n,64):
                label,a,b = arg.split(':')
                self.assertEqual(label, f'f{n}')
                a,b = int(a),int(b)
                self.assertTrue(0 < b-a <= 64)
                self.assertTrue(pending.isdisjoint(range(a,b)))
                pending.update(range(a,b))
            self.assertEqual(len(pending),rec['remaining'])
            self.assertNotIn(rec['example_index'],pending)
            self.assertEqual(min(pending,default=None),rec['next_index'])
            if n == 23:
                self.assertTrue(pending.isdisjoint(range(64)))
            if n <= 26:
                self.assertNotIn(data['tile_index'],pending)
