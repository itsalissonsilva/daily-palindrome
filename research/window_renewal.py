"""Where does a single pair of tracked boundaries first run out of credit?"""
from research.band_escape import advance_masks
from research.credit_reverse import cost
from research.energy_tail import pairs,step
from research.shared_bands import verify_window,verify_endpoint
from research.transfer_control import orbit


def first_unpaid():
    margins=verify_window()
    n=orbit(2000)
    a,b=208,250
    for t in range(2000,2074):
        p=pairs(n)
        w=len(p)
        known=2*sum(map(cost,p[:a]))+sum(map(cost,p[b:w-b]))
        slack=known-20*w
        if t<=2024:
            assert slack==margins[t-2000]
        if slack<=0:
            fresh=verify_endpoint(t)
            return dict(endpoint=t,width=w,outer=a,center=b,slack=slack,
                        gap=sum(q*(q-9) for q in p),restart=t-fresh[1],
                        renewed=fresh[6])
        y=step(n)
        a,b=advance_masks(p,len(str(y))-w,a,b)
        n=y
    raise AssertionError("expected a weak endpoint")


if __name__=="__main__":
    print(first_unpaid())
