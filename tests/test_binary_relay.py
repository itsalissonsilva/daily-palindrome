import unittest

from research.binary_relay import (binary_entry, binary_family, canonical, cycle,
                                   double_fold, full_step, relay, triple)
from research.alternating_center import Exterior, center_pair
from research.relay_regeneration import regenerate, growth_code, ref_code


class BinaryRelayTests(unittest.TestCase):
    def test_exact_layer_return(self):
        for i in (0,1):
            b=Exterior(i).B[0]
            target=Exterior(1-i)
            for r in (1,2,13):
                a=(b*r)[:-5]
                for middle in ([],[0,0],[8,8],[9]*38,[18],[4,4]):
                    c=a+middle+a[::-1]
                    self.assertEqual(growth_code(i,c)[:len(a)],(ref_code(i)*r)[:-5])
                    got=target.reduce(center_pair(i,c))[1]
                    self.assertEqual(regenerate(i,c,r),got>=r)
                # Odd-width meeting at the last required position.
                c=a[:-1]+[a[-1]+9]+a[:-1][::-1]
                self.assertEqual(len(c)+11,40*r)
                got=target.reduce(center_pair(i,c))[1]
                self.assertEqual(regenerate(i,c,r),got>=r)
                self.assertEqual(regenerate(i,c,r),i==0)
                self.assertFalse(regenerate(i,c,r+1))

    def test_binary_return(self):
        self.assertEqual(binary_entry(),1581)
        for k in (1,3,5,109):
            p=binary_family(k)
            for g in "GSGS":
                old=p
                p=full_step(p,2)
                self.assertEqual(len(p)-len(old),int(g=="G"))
            self.assertEqual(p,binary_family(k+1))

    def test_decimal_center(self):
        rows,c=cycle((2,2),"GSSSGSSSS")
        self.assertEqual(c,(2,2))
        self.assertEqual([x[2] for x in rows],[1,0,1,0,1,0,1,1,1])
        self.assertEqual([x[3] for x in rows],[0]*8+[1])
        self.assertEqual(cycle((0,0),"GSGS")[1],(0,5,5,0))

    def test_center_with_real_boundaries(self):
        # Each row independently embedded in a full word. The changing
        # exteriors in this check are not asserted to form a single orbit.
        for b,c,flags in [(2,(0,2,0),"GSGS"),(10,(2,2),"GSSSGSSSS")]:
            rows,_=cycle(c,flags,b)
            for flag,core,cin,trim in rows:
                grow=flag=="G"
                edge=(b if grow else 1,0,b if cin else 0)+(b-1,)*6
                word=edge+core+edge[::-1]
                nxt=full_step(word,b)
                self.assertEqual(len(nxt)-len(word),int(grow))
                cut=len(edge)+trim
                self.assertEqual(nxt[cut:-cut],relay(core,b,grow).center)
                self.assertEqual(nxt[cut-3:cut],(b-1,)*3)

    def test_folded_doubling(self):
        for b,a in [(2,0),(4,1),(6,3),(10,2),(10,7),(16,14),(100,56)]:
            h=b-1-a
            y=relay((a,a),b,True).center
            self.assertEqual(canonical(y,b),triple(h))
            z=relay(y,b,False)
            self.assertEqual(z.removed,0)
            self.assertEqual(canonical(z.center,b),triple(double_fold(h,b)))

    def test_nonbinary_obstruction(self):
        for b in (4,6,10,16,26):
            h=b//2
            a=(h-1)//2 if h%2 else (3*h-2)//2
            c=canonical(cycle((a,a),"GS",b)[1],b)
            self.assertEqual(c,(h-1,b,h-1))
            self.assertEqual(cycle(c,"GS",b)[1],(b-2,b+1,b+1,b-2))


if __name__=="__main__":
    unittest.main()
