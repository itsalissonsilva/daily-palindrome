import json
import random
import subprocess
import unittest
from itertools import product
from pathlib import Path
from research.global_cut import ROOT
from research.mixed_seam import cap, finite_prefix
from research.return_csp import make, tau
from research.return_inverse import consume, end, options, tile, TILE


def enc(a):
    v = 0
    for x in a:
        v = v*19+x
    return v


class ReturnTests(unittest.TestCase):
    def test_inverse_against_digits(self):
        for u,F,R,y in product(range(-1,11),range(2),range(2),range(19)):
            expected = set()
            for q,l in product(range(19),range(2)):
                v = q-tau(u)
                f,d = divmod(q+l,10)
                h,e = divmod(q+R,10)
                if -1 <= v <= 10 and f == F and d+e == y:
                    expected.add((v,l,h))
            self.assertEqual(expected,set(options(u,F,R,y)))

    def test_tails(self):
        for p in range(8):
            self.assertEqual(consume(end(p),tile(p)),end(p))
        self.assertEqual([(x,y,7) for x,y in product((6,15),(4,13))
                          if consume(end(),[x,y,7]+2*TILE)],[(6,4,7)])

    def test_csp_on_physical_row(self):
        # Run a shortened model without borrowing periodicity assumptions.
        a = finite_prefix(1)
        net, rows, _ = make(len(a), None, fixed=a, returned=False,frame_count=3)
        self.assertTrue(net.propagate())
        for r in range(3):
            a = cap(a,r)
            self.assertEqual([net.dom[i] for i in rows[2*r+2]],[(p,) for p in a])

    def test_js_scans(self):
        rng = random.Random(123)
        cases = []
        for p in range(8):
            for _ in range(3000):
                a = [17,13,14]+[rng.randrange(19) for _ in range(16)]
                try:
                    nxt = cap(a,p)
                except ValueError:
                    continue
                cases.append([p,a,enc(a[-10:]),enc(nxt[-10:])])
                if sum(1 for c in cases if c[0]==p) >= 12:
                    break
        self.assertEqual(set(x[0] for x in cases),set(range(8)))
        a = finite_prefix(1)
        control = [a]
        for r in range(24):
            a = cap(a,r)
            control.append(a)
        script = """
const {successors,encode}=require('./research/return_suffix.cjs');
const {replayer,canExtend}=require('./research/return_join.cjs');
const {cases,control}=JSON.parse(require('fs').readFileSync(0,'utf8'));
for(const [p,a,k,v] of cases){
  if(!successors(k,p,new Set([v])).has(v))throw Error('dropped valid transition');
  const D=[];D[p+1]=new Set([v]);
  if(!canExtend(a.slice(-11),p,D))throw Error('inconsistent suffix');
}
const D=control.map(a=>new Set([encode(a.slice(-10))]));
const alive=Array(25).fill(0);
replayer(control[0].length,D,alive)(Int32Array.from(control[0]));
if(!alive.every(n=>n===1))throw Error('control failed');
for(let k=11;k<=22;k++)if(!canExtend(control[0].slice(-k),0,D))throw Error('false prune');
"""
        subprocess.run(["node","--single-threaded","-e",script],cwd=ROOT,check=True,
                       input=json.dumps(dict(cases=cases,control=control)),text=True)


if __name__ == "__main__":
    unittest.main()
