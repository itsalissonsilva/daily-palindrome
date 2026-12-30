"""Search for one compatible positive history ending at a nonpositive target.
Every layer shares its full intermediate row with the next. No seed is assumed.
"""
from research.credit_chains import extend
from research.credit_reverse import cost, gap, image
from research.energy_tail import pairs, step


def allowed(length,t):
    return t is None or 261 <= t and 2*length+29 <= t <= 4*length-199


def dominates(a,b):
    return all(x <= y for x,y in zip(a,b,strict=True))


def witness(target, depth, t=None, cap=50000):
    """Return a linked witness ordered from target to oldest, or None on exhaustion.
    Without t the scan ignores age, useful for small-width arithmetic checks.
    """
    z = tuple(target)
    if depth < 1 or not z or z[0] < 1 or z != z[::-1] or any(q<0 or q>18 for q in z):
        raise ValueError("noncanonical target or invalid depth")
    if len(z)%2 and z[len(z)//2]%2:
        raise ValueError("odd center")
    if gap(z)>0 or not allowed(len(z),t):
        return None
    levels = {():{():()}}
    for i in range((len(z)+1)//2):
        nxt = {}
        size = 0

        def advance(stack, debts, word, j, v, width, after, left, col):
            nonlocal size
            if j == depth:
                rows = nxt.setdefault(after,{})
                if any(dominates(old,left) for old in rows):
                    return
                for old in list(rows):
                    if dominates(left,old):
                        del rows[old]
                        size -= 1
                rows[left] = word+(col,)
                size += 1
                if size > cap:
                    raise RuntimeError(("inconclusive frontier limit",cap,i))
                return
            if i:
                candidates = [stack[j]]
            else:
                candidates = [(width,0,0,-1)]
                if width>1:
                    candidates.append((width-1,0,1,1))
            for state in candidates:
                n = state[0]
                if not i and not allowed(n,None if t is None else t-j-1):
                    continue
                owed = debts[j] if i else 20*n+1
                for q,new in extend(state,v,i):
                    # Charge the middle once and any completed layer zero times.
                    paid = 0 if q < 0 else cost(q)*(1 if 2*i+1==n else 2)
                    debt = max(0,owed-paid)
                    if debt > 182*max(0,n-2*i-2):
                        continue
                    advance(stack,debts,word,j+1,q,n,after+(new,),left+(debt,),col+(q,))

        for stack,frontier in levels.items():
            for debts,word in frontier.items():
                advance(stack,debts,word,0,z[i],len(z),(),(),())
        if not nxt:
            return None
        levels = nxt

    stack, frontier = next(iter(levels.items()))
    word = frontier[(0,)*depth]
    chain = [z]
    for j,state in enumerate(stack):
        n = state[0]
        half = tuple(c[j] for c in word if c[j] >= 0)
        p = half + half[:n//2][::-1]
        assert len(p)==n and gap(p)>0
        assert tuple(pairs(image(p))) == chain[-1]
        chain.append(p)
    return chain


def cases():
    for start,x,stop in (
        (160,8863089567973934661556117677154015675834917776115660574293797660903578,312),
        (248,5022971145531413197203726469524581949725032140226338455317778220411315170491864150746173918023141245520703194,457)):
        linked = []
        for j in range(start,stop+1):
            if j>=261:
                p = pairs(x)
                assert allowed(len(p),j) and (gap(p)>0)==(j<stop)
                if linked:
                    assert image(linked[-1]) == x
                linked.append(p)
            x = step(x)
        z = linked[-1]
        chain = witness(z, 3, stop)
        assert chain
        yield stop, len(linked)-1, chain


if __name__ == "__main__":
    for stop,depth,chain in cases():
        print("loss",stop,"linked depth",depth,"three-level witness gaps",list(map(gap,chain)))
        print("oldest folded half",chain[-1][:(len(chain[-1])+1)//2])
