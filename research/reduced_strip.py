"""Finite implications for a moving suffix. Free left boundary, one solver thread."""
from .mixed_seam import requirement, CYCLE
from .ramsey_pin import solver_api
from .reduced_prefix import tile


class Strip:
    def __init__(self, width, timeout=4500):
        z = self.z = solver_api()
        self.s = z.SolverFor("QF_BV")
        self.s.set(timeout=timeout)
        self.width = width
        self.i = 0
        self.a = [self.box(0,18) for _ in range(width)]
        self.history = [self.a]

    def box(self, lo, hi):
        self.i += 1
        v = self.z.BitVec('x'+str(self.i), 6)
        self.s.add(v >= lo, v <= hi)
        return v

    def bit(self):
        return self.box(0,1)

    def carries(self, a, l, r):
        f = [l]+[self.bit() for _ in a]
        b = [self.bit() for _ in a]+[r]
        for j,x in enumerate(a):
            lo, hi = x+f[j]-10*f[j+1], x+b[j+1]-10*b[j]
            self.s.add(lo>=0, lo<=9, hi>=0, hi<=9)
        return f, b

    def growth(self, a, f0, right):
        f,b = self.carries(a, f0, right)
        u = [x+g-10*h for x,g,h in zip(a,f[1:],b)]
        v = [x+h-10*g for x,g,h in zip(a,f[1:],b)]
        return u,v

    def stay(self, a, f0, right):
        f,b = self.carries(a,f0,right)
        out = []
        for i,x in enumerate(a):
            y = self.box(0,18)
            self.s.add(y == (x+f[i]-10*f[i+1])+(x+b[i+1]-10*b[i]))
            out.append(y)
        return out, f

    def frame(self, t, ports=False):
        a = self.a
        h, target, w = requirement(t)
        self.s.add(a[-1] >= 10 if h else a[-1] <= 8)
        left = self.bit()
        u,v = self.growth(a,left,0)
        # A possible preceding growth column. If absent the boundary
        # code 0 and zero input carry realize the physical left edge.
        p, incoming, rev = self.box(0,18), self.bit(), self.bit()
        # Recover the reverse outgoing bit from u,v and the reset rule.
        back = self.bit()
        self.s.add(u[0] == a[0]+self.z.If(a[0]+left >= 10,
                    self.z.BitVecVal(1,6), self.z.BitVecVal(0,6))-10*back)
        self.s.add(p+incoming-10*left >= 0,p+incoming-10*left <= 9,
                   p+back-10*rev >= 0,p+back-10*rev <= 9)
        q = [p+left-10*rev+v[0]]+[x+y for x,y in zip(u,v[1:])]
        q.append(a[-1]+(10 if not h else -10))
        for x in q:
            self.s.add(x>=0,x<=18)
        b,lows = self.stay(q,self.bit(),h)
        if ports:
            flip = (t%8 >= 4)
            X = 18-a[-1] if flip else a[-1]
            U = 9-u[-2] if flip else u[-2]
            l = 1-lows[-3] if flip else lows[-3]
            j = t%4
            if j == 1:
                self.s.add(X==0,self.z.Or(U-4*l==0,U-4*l==1))
            elif j == 3:
                self.s.add(X==5,l==0,self.z.Or(U==1,U==2))
            else:
                self.s.add(self.z.Or(self.z.And(X==3,l==0,U==3+j//2),
                                     self.z.And(X==7,U==9+j//2-5*l)))
        u,v = self.growth(b,self.bit(),int(CYCLE[t%8][2][0]>9))
        self.s.add(u[-1] == target)
        z = [x+y for x,y in zip(u,v[1:])]
        for x in z:
            self.s.add(x>=0,x<=18)
        self.a, bits = self.stay(z,self.bit(),1-w)
        self.s.add(bits[-1] == w)
        if ports:
            self.s.add(bits[-2] == (int(j == 2) ^ int(flip)))
        self.history.append(self.a)

    def check(self, conditions=()):
        self.s.push()
        self.s.add(*conditions)
        status = self.s.check()
        data = None
        if status == self.z.sat:
            m = self.s.model()
            data = [tuple(m.eval(x).as_long() for x in a) for a in self.history]
        self.s.pop()
        return str(status), data

    def deviates(self, index, t, length):
        return self.z.Or(*(x!=a for x,a in zip(
            self.history[index][-length:], tile(t)[-length:])))
