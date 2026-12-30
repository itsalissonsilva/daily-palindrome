"""Exact moving-center equations for a specified periodic exterior.
Run the arithmetic audit without any solver. The optional synthesis routine
uses z3 and one symbolic center shared by every member of a family.
"""
from pathlib import Path
import json
from math import gcd

EVIDENCE = (Path(__file__).parent / "agent_results" / "2026-12-15_2207_settle-196"
            / "evidence" / "base10_gsgsgsgs_cycles.json")


def traces(a, b):
    """Boundary table at the start of the first full repeat, in forward time."""
    c = 0
    forward = []
    for x in a + b + b:
        forward.append(c)
        c = (x+c)//10
    carry = 0
    reverse = []
    for x in reversed(a + b + b):
        carry = (x+carry)//10
        reverse.append(carry)
    reverse.reverse()
    return forward, reverse


class Exterior:
    def __init__(self, index):
        src = json.loads(EVIDENCE.read_text())["extracted"][index]
        self.A = src["prefix_all_8_steps"]
        self.B = src["bulk_all_8_steps"]
        self.period = len(self.B[0])
        self.times = 8 * self.period // gcd(self.period, 2)
        self.tables = [traces(a,b) for a,b in zip(self.A,self.B)]

    def cell(self,t,j):
        """Letter, forward incoming bit, reverse outgoing bit. j is relative to B."""
        t %= 8
        a,b = self.A[t],self.B[t]
        k = len(a) + j % len(b)
        f,r = self.tables[t]
        return b[j%len(b)],f[k],r[k]

    def insert(self,center,copies=1):
        b=self.B[0]*copies
        return b+list(center)+b[::-1]

    def seed_row(self,center,copies=0):
        a=self.A[0]
        return a+self.insert(center,copies)+a[::-1]

    def advance(self,center):
        """F(C). Operate on one inserted repeat and remove just the stem."""
        a=self.A[0]
        p=self.seed_row(center,1)
        for t in range(8):
            assert p[0]==(17 if t%2==0 else 8)
            p=column_step(p)
        assert p[:len(a)]==a and p[-len(a):]==a[::-1]
        return p[len(a):-len(a)]

    def reduce(self,center):
        """The unique shortest representative under removal of exterior repeats."""
        b=self.B[0]
        c=list(center)
        count=0
        while len(c)>=2*len(b) and c[:len(b)]==b and c[-len(b):]==b[::-1]:
            c=c[len(b):-len(b)]
            count+=1
        return c,count

    def quotient(self,center):
        """Return the next reduced center and change in repeat count."""
        c,k=self.reduce(self.advance(center))
        return c,k-1

    def check(self):
        """Verify a whole spatial repeat with identical boundary data on both sides."""
        for t in range(8):
            a,b = self.A[t],self.B[t]
            assert min(b)<9<max(b)
            f,r = self.tables[t]
            g = int(t%2==0)
            assert f[len(a)] == f[len(a)+len(b)]
            assert r[0] == g
            x = a+b
            prev = 1
            out = []
            for i,p in enumerate(x):
                low_carry, low = divmod(p+f[i],10)
                high_carry, high = divmod(p+r[i+1],10)
                assert (low_carry,high_carry) == (f[i+1],r[i])
                out.append(low+(prev if g else high))
                prev = high
            u = (t+1)%8
            assert out == self.A[u]+self.B[u]
            assert self.A[t][0]==(17 if g else 8)
            if g:
                assert prev == (b[-1]+r[len(a)])%10
                assert (b[-1]+r[len(a)])%10 == (a[-1]+r[len(a)])%10
        return True


def column_step(p):
    if not p or p[0]<=0 or p!=p[::-1] or any(not 0<=a<=18 for a in p):
        raise ValueError('invalid mirror sums')
    if len(p)%2 and p[len(p)//2]%2:
        raise ValueError('invalid odd center')
    digits=[]
    c=0
    for a in p:
        c,d=divmod(a+c,10)
        digits.append(d)
    if c:
        digits.append(c)
    return [a+b for a,b in zip(digits,digits[::-1])]


def emit(p,carry):
    d=[]
    for a in p:
        carry,u=divmod(a+carry,10)
        d.append(u)
    return d,carry


def paired(d):
    return [a+b for a,b in zip(d,d[::-1])]


def center_pair(i,core):
    """H_i, without the exterior. Index i=0 or 1 switches after each GS."""
    if i not in (0,1):
        raise ValueError(i)
    a,s,carry,pad=((1,6,1,[12,15,9,7]), (14,8,1,[7,4,15,0]))[i]
    digits,end=emit(core,a//10)
    q=paired(digits+[a%10+end])
    inner,_=emit([s]+q+[s],carry)
    return pad+paired(inner)+pad[::-1]


def reduced_pair(i, core):
    """Return the next phase, its reduced middle and the number of layers removed."""
    j=1-i
    new,count=Exterior(j).reduce(center_pair(i,core))
    return j,new,count


def check_phase_alignment():
    for i in (0,1):
        e=Exterior(i)
        other=Exterior(1-i)
        for t in range(8):
            b=e.B[(t+2)%8]
            assert b[-5:]+b[:-5]==other.B[t]
        assert e.B[0][-1]==(1,14)[i] and e.B[1][-1]==(6,8)[i]
        assert e.cell(1,-1)[1]==1
        assert e.B[2][-5:-1]==other.B[0][:4]


def pair_charges(ext, parity):
    """Mod-9 mass added to the prescribed half each eight additions."""
    b = ext.B[0]
    return tuple((b[i]+b[(i+1)%len(b)])%9 for i in range(parity,len(b),2))


def verify_period(ext):
    """Rule out all proper periods of the required mass differences."""
    n = ext.period//2
    primes = (2,5) if n==10 else (2,3)
    assert n in (10,24) and sum(ext.B[0])%9==0
    for parity in (0,1):
        a = pair_charges(ext,parity)
        for p in primes:
            assert a[0]!=a[n//p]


def protected_length(ext, length, steps):
    """Propagate a common exterior with arbitrary unobserved interior."""
    skipped = []
    for t in range(steps):
        a=ext.A[t%8]
        while length:
            i=length-1
            letter=a[i] if i<len(a) else ext.cell(t,i-len(a))[0]
            if letter!=9:
                break
            skipped.append(t)
            length-=1
        if not length:
            raise ValueError('exterior exhausted')
        length-=t%2
    return length,skipped


def finite_family(k, center=()):
    """A guaranteed 80*k additions. The caller supplies a legal symmetric center."""
    if not isinstance(k,int) or k<0:
        raise ValueError(k)
    e=Exterior(2)
    a,b=e.A[0],e.B[0]
    h=(a+k*b)[:-1]
    z=list(center)
    if z!=z[::-1] or any(not 0<=i<=18 for i in z) or (len(z)%2 and z[len(z)//2]%2):
        raise ValueError(center)
    return h+z+h[::-1]


def check_induction():
    e=Exterior(2)
    e.check()
    assert len(e.A[0])==10+1 and e.period==48
    # The cut advances inwards through the reference word in the construction,
    # and the provable surviving prefix retreats by exactly one repeat per block.
    n,skips=protected_length(e,58,80)
    assert n==10 and skips==[13,21,23,26,42,58,58,60]
    # Where the last test touches the nonperiodic stem, translating the
    # calculation by one repeat must give the same carry-reset decision.
    for t in range(80):
        assert len(e.A[t%8])==11
        assert protected_length(e,106,t+1)[0]==protected_length(e,58,t+1)[0]+48
    return skips


def system(ext, size, phase=0, repeat=1):
    """At time t the unknown middle has size + (number of growths mod 2)
    places. Its distance from the left reference advances once per two growths.
    Divmod constraints are exact and simultaneous, including a shared end row.
    """
    import z3
    s = z3.SolverFor('QF_BV')
    T = ext.times*repeat
    def bounded(name, top):
        x = z3.BitVec(name, 6)
        s.add(z3.ULE(x,top))
        return x
    def bit(name):
        return z3.If(z3.Bool(name),z3.BitVecVal(1,6),z3.BitVecVal(0,6))
    starts = [phase+((t+1)//2)//2 for t in range(T+1)]
    lengths = [size+((t+1)//2)%2 for t in range(T+1)]
    rows = [[bounded(f'p{t}_{i}',18) for i in range((lengths[t]+1)//2)] for t in range(T)]
    def p(t,i):
        m = lengths[t]
        j = min(i,m-1-i)
        return rows[t%T][j] if j>=0 else ext.cell(t,starts[t]+j)[0]
    for t in range(T):
        m,g = lengths[t],int(t%2==0)
        delta = starts[t+1]-starts[t]
        cut = starts[t]
        pad = 2
        while ext.cell(t,cut-pad)[0]==9:
            pad+=1
        carry = ext.cell(t,cut-pad)[1]
        digits = {}
        for i in range(-pad,m+pad):
            nxt = bit(f'c{t}_{i}')
            d = bounded(f'd{t}_{i}',9)
            s.add(p(t,i)+carry == d+10*nxt)
            digits[i]=d
            carry=nxt
        s.add(carry==ext.cell(t,cut-pad)[2])
        for i in range(g-pad,(m+g+1)//2):
            s.add(p(t+1,i-delta)==digits[i]+digits[m+g-1-i])
    return s,rows


def interface(ext, depth, phase=0):
    """Symbolic necessary conditions on a translating interface with an arbitrary
    interior. At every time retain only the first depth letters after the cut.
    Require a discrepancy at the cut somewhere during one circuit.
    """
    import z3
    s = z3.SolverFor('QF_BV')
    T = ext.times
    def number(name, top):
        x=z3.BitVec(name,6)
        s.add(z3.ULE(x,top))
        return x
    def bit(name):
        return z3.If(z3.Bool(name),z3.BitVecVal(1,6),z3.BitVecVal(0,6))
    def start(t):
        return phase+(t+1)//4
    x = [[number(f'a{t}_{i}',18) for i in range(depth)] for t in range(T)]
    def p(t,i):
        return x[t%T][i] if i>=0 else ext.cell(t,start(t)+i)[0]
    s.add(z3.Or([p(t,0)!=ext.cell(t,start(t))[0] for t in range(T)]))
    for t in range(T):
        g = int(t%2==0)
        delta = start(t+1)-start(t)
        pad = 2
        while ext.cell(t,start(t)-pad)[0]==9:
            pad+=1
        low=ext.cell(t,start(t)-pad)[1]
        back=ext.cell(t,start(t)-pad)[2]
        prev=None
        for i in range(-pad,depth):
            f=bit(f'f{t}_{i}')
            b=bit(f'b{t}_{i}')
            lo=number(f'l{t}_{i}',9)
            hi=number(f'h{t}_{i}',9)
            s.add(p(t,i)+low==lo+10*f, p(t,i)+b==hi+10*back)
            if i>=g-pad:
                s.add(p(t+1,i-delta)==lo+(prev if g else hi))
            low,back,prev=f,b,hi
    return s,x


if __name__=="__main__":
    for k in range(3):
        e=Exterior(k)
        print("Exterior",k+1,"period",e.period,"time",e.times,"verified",e.check())
        assert protected_length(e,len(e.A[0])+e.period,8)[0]>len(e.A[0])+1
        verify_period(e)
        print("charge differences",pair_charges(e,0),pair_charges(e,1))
    print("80-step induction, additional losses at",check_induction())
    check_phase_alignment()
