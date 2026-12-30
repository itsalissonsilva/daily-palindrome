"""Real decimal completion of the relaxed terminal intervals, not an orbit claim."""
from research.box_renewal import history,slack
from research.transfer_control import orbit
from research.energy_tail import pairs
from research.credit_reverse import cost
from research.ancestry_strip import trace


def escape():
    rows=history(orbit(2000),116,[(208,250)])
    assert all(slack(p)>0 for p in rows[:-1])
    z=rows[-1]
    w=len(z)
    target=orbit(2116)
    x=list(map(int,str(target)[::-1]))
    assert w==len(x)==883 and slack(z)==-40
    # Pick a minimizer with the correct phase by varying credit-zero sums.
    free=[]
    for i in range(w//2):
        a,b=z[i]
        assert z[~i]==(a,b)
        if a!=b:
            q=max(a,min(4,b))
            x[i],x[~i]=q//2,q-q//2
            if a<=4 and 5<=b:
                free.append(i)
    v=int(''.join(map(str,x[::-1])))
    dp={v%99:()}
    for i in free:
        m=pow(10,i,99)
        dp.update({(r+m)%99:path+(i,) for r,path in dp.items() if (r+m)%99 not in dp})
        if target%99 in dp:
            break
    for i in dp[target%99]:
        x[i]+=1
    n=int(''.join(map(str,x[::-1])))
    p=pairs(n)
    assert len(p)==len(z) and all(l<=q<=h for q,(l,h) in zip(p,z))
    assert n%99==target%99 and sum(cost(q)-20 for q in p)==-40
    return n


if __name__=="__main__":
    n=escape()
    print(n%99, sum(q*(q-9) for q in pairs(orbit(2116))))
    for d in range(1,5):
        a=trace(pairs(n)[:430],d)
        print(d,len(a),a[-1],max(a),flush=True)
        if not a[-1]:
            break
