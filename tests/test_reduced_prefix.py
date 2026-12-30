import unittest
from itertools import zip_longest

from research import front_rank as rank
from research import front_retreat as back
from research.reduced_prefix import (block, check_path, compare_stream, edge,
    finite_prefix, frame_graph, marked, physical, split, step, tile)
from research.carry_absorption import SWITCH
from research.mixed_seam import cap, center
from research.alternating_center import column_step
from research.self_similar_interior import wrap


class PrefixChecks(unittest.TestCase):
    def test_marker(self):
        x = (17,9,3)
        a = x + tile(0)*2
        b = x + (2,) + tile(0)
        self.assertEqual(split(a),(x,2))
        self.assertEqual(compare_stream(marked(a),marked(b)),-1)
        self.assertEqual(compare_stream(marked(b),marked(a)),1)
        self.assertEqual(compare_stream(marked(a),marked(x)),0)
        with self.assertRaises(ValueError):
            compare_stream([(z,i==len(a)-1) for i,z in enumerate(a)],marked(x))
        with self.assertRaises(ValueError):
            compare_stream(marked(a)[:-1],marked(x))

    def test_physical_pipeline(self):
        a = finite_prefix()
        row = wrap(a,center(0))
        for t in range(8):
            y = cap(a,t)
            self.assertTrue(frame_graph(zip_longest(a,y),t))
            self.assertFalse(frame_graph(zip_longest(a,y[:-1]),t))
            self.assertFalse(frame_graph(zip_longest(a,y[:-1]+[(y[-1]+1)%19]),t))
            for _ in range(4):
                row = column_step(row)
            self.assertEqual(row,wrap(y,center(t+1)))
            a = y

    def test_counter_and_debt(self):
        a = finite_prefix(2)
        b,k = split(a)
        v = block(b)
        self.assertIsNotNone(v)
        self.assertEqual(len(b)+24, len(v.core)+12*v.change)
        self.assertEqual(check_path(a,24)[-1], (len(v.core), k+v.change))
        for k in {0,v.need-1,v.need,v.need+2}:
            if k<0:
                continue
            x = b+tile(0)*k
            for t in range(24):
                x = physical(x,t)
                if x is None:
                    break
            self.assertEqual(x is not None,k>=v.need)
            if x:
                self.assertEqual(x,v.core+tile(0)*(k+v.change))
        for t in range(4):
            e = edge(b,t)
            if t==3:
                self.assertIsNone(step(b,0,t))
                self.assertEqual(e.change,-1)
            for l in (0,1,2):
                y = physical(b+tile(t)*l,t)
                self.assertEqual(step(b,l,t),None if y is None else split(y,t+1))
            b = e.core

    def test_large_retreat(self):
        prefix = [17,6,11,4,7,2,12,11,9,18,5,10,5,18]
        p = [9]+SWITCH+[9]+[18-x for x in SWITCH[::-1]]
        for k in (1,2,5):
            x = rank.track(prefix+p*k,2,5)
            self.assertEqual([d for _,d,_ in x],[12*k+12,12*k+13,12*k+14,11])
            self.assertEqual(x[-1][0],12*k+15)

    def test_reference(self):
        self.assertEqual(rank.unique_inverse(),96)
        self.assertEqual([max(back.lag_limits(i)) for i in range(4)],[3,3,4,2])
        self.assertEqual(max(back.lag_limits(7)),3)

    def test_small_records(self):
        a = [17,6,11,4,7,2,12,11,9,18,5,10,5,18]
        records = []
        rank.track(a,2,5,records=records,width=20)
        self.assertEqual([key[0] for key in records],[10,11,12,13])
        self.assertIsNone(rank.visit_return(a,2,5,width=20))
        self.assertIsNone(rank.visit_return(finite_prefix(2),32))

    def test_projection_on_a_real_path(self):
        g = rank.initial()
        x = rank.track(finite_prefix(1),20)
        for (_,d,s),(r,e,y) in zip(x,x[1:]):
            self.assertLessEqual(d+1,r)
            self.assertLessEqual(r,d+3)
            if e>=d:
                self.assertEqual(g[s][y],e-d)

    def test_periodic_relaxation(self):
        from research.mixed_seam import CYCLE, requirement, exposed, port_law
        from research.exceptional_dynamics import codes, stay
        example = [(7,1,8,6,4,7), (9,18,9,4,14,0), (6,14,14,17,5,7),
                   (18,13,1,14,10,5), (11,17,10,12,14,11)]
        target = example + [tuple(18-x for x in y) for y in example[1:]]
        # Explicit free left inputs for each frame. No solver is needed.
        inputs = [(2,1,1,1),(2,0,0,1),(6,0,0,0),(0,0,0,1),
                  (2,0,0,0),(12,0,0,0),(3,1,0,1),(9,1,1,0)]
        for t,(p,l,e,g) in enumerate(inputs):
            a = target[t]
            h,goal,w = requirement(t)
            self.assertEqual(int(a[-1]>9),h)
            u,v,_ = codes([p,*a],0,0)
            q = [x+y for x,y in zip(u,v[1:])] + [exposed(a[-1])]
            b,f,_ = stay(q,l,h)
            c,d,_ = codes(b,e,int(CYCLE[t][2][0]>9))
            self.assertEqual(c[-1],goal)
            z = [x+y for x,y in zip(c,d[1:])]
            self.assertTrue(all(0<=x<=18 for x in q+z))
            y,bits,_ = stay(z,g,1-w)
            self.assertEqual(bits[-1],w)
            flip = int(t>=4)
            port = (18-a[-1] if flip else a[-1],9-u[-2] if flip else u[-2],
                    f[-3]^flip,bits[-2]^flip)
            self.assertTrue(port_law(port,t))
            self.assertEqual(tuple(y),target[t+1])
