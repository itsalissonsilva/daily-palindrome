"""Short-clock test with the whole decimal boundary free. Requires z3-solver."""
import z3 as z
from .self_similar_interior import tiled

def captest(timeout=140000):
    s=z.SolverFor("QF_BV");s.set(timeout=timeout)
    def var(key,m):
        x=z.BitVec(key,6)
        s.add(z.ULE(x,m))
        return x
    def emit(x,key):
        c=0
        d=[]
        for j,y in enumerate(x):
            f=var(f"{key}_{j}",1)
            digit=y+c-10*f
            s.add(z.ULE(digit,9))
            d.append(digit)
            c=f
        return d
    rows = [[17]+[var(f"x{i}_{j}",18) for j in range(9)]+tiled(6,i+2)
            for i in range(36)]
    # Permit both choices of tile. Rotate time to set its starting phase.
    # Orders 3 and 4 are coprime. Position both starting phases at once.
    for i, row in enumerate(rows):
        s.add(row[1] == (13,5,6,8)[i%4], row[2] == (14,0,11,17)[i%4])
    flip=var("flip",1)
    for row in rows:
        row[-6:]=[z.If(flip==0,z.BitVecVal(x,6),z.BitVecVal(18-x,6)) for x in row[-6:]]
    for i,row in enumerate(rows):
        a=emit(row,f"a{i}")
        b=emit(row[::-1],f"b{i}")[::-1]
        q=[k+l for k,l in zip(a,[1]+b[:-1])]
        g=emit(q,f"g{i}")
        h=emit(q[::-1],f"h{i}")[::-1]
        for j,goal in enumerate(rows[(i+1)%36][:-3]):
            s.add(g[j]+h[j]==goal)
    st=s.check()
    if st==z.sat:
        m=s.model()
        return str(st), m.eval(flip), [[m.eval(x).as_long() for x in r[1:10]] for r in rows]
    return str(st), s.reason_unknown() if st == z.unknown else None


if __name__ == "__main__":
    print(captest())
