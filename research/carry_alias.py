"""Can one distinguish the anchor from an actual two-step palindrome source?"""
from itertools import product
from research.energy_tail import pairs, step
from research.transfer_control import carries, orbit
from research.ancestry_strip import choices


def replace(p, a, b):
    if p >= 10:
        return 10 + (p-10)%4
    if p == 9 and a+b:
        return 9
    if p and p%4 == 0 and a+b <= 1:
        return 4
    return p%4


def options(n, modulus=4):
    """Allowed sums in one observation class that force a carry-free successor."""
    word, c = pairs(n), carries(n)
    w = len(word)
    assert c[-1] == 0
    out = []
    for i in range((w+1)//2):
        j = w-1-i
        def valid(q):
            if (i == 0 and q == 0) or (i == j and q%2):
                return False
            if (q >= 10) != (word[i] >= 10) or (q-word[i])%modulus:
                return False
            a, b = q+c[i]-10*c[i+1], q+c[j]-10*c[j+1]
            return min(a,b) >= 0 and a+b < 10
        out.append(tuple(filter(valid,range(19))))
        if modulus == 4:
            assert replace(word[i],c[i],c[j]) in out[-1]
    return out


def example(n):
    """Find a legal decimal split matching mod 99 via a residue DP."""
    w = len(str(n))
    path = {0: 0}
    for i, allowed in enumerate(options(n)):
        j = w-1-i
        blocks = {}
        for q in allowed:
            for a in range(max(0,q-9),min(9,q)+1):
                b = q-a
                if (i == 0 and not b) or (i == j and a != b):
                    continue
                z = a*10**i + (b*10**j if i != j else 0)
                blocks.setdefault(z%99,z)
        nxt = {}
        for r, x in path.items():
            for s, y in blocks.items():
                nxt.setdefault((r+s)%99,x+y)
        path = nxt
    return path.get(n%99)


def predecessor_prefix(n, growth, modulus=4):
    """Necessary prefix test. Stop before either possible center."""
    active = {(0,growth,1 if growth else -1)}
    peak = 1
    w = len(str(n))-growth
    for i, allowed in enumerate(options(n,modulus)[:w//2]):
        active = {v for state in active for q in allowed
                  for _,v in choices(q,state,i==0)}
        if not active:
            return dict(growth=growth, dead_after=i+1, peak=peak)
        peak = max(peak,len(active))
    return dict(growth=growth, dead_after=None, peak=peak)


def signature(n):
    return n%99, carries(n), [(q >= 10, q%4) for q in pairs(n)]


def palindrome(n):
    return str(n) == str(n)[::-1]


def audit():
    for p,a,b in product(range(19),range(2),range(2)):
        q = replace(p,a,b)
        assert q == replace(p,b,a) and (p >= 10) == (q >= 10) and p%4 == q%4
        assert not p or a+b > 1 or q > 0
        assert all((p+c)//10 == (q+c)//10 for c in (a,b))
        assert (q+a)%10 + (q+b)%10 < 10
    x = orbit(2000)
    n = example(x)
    assert n and len(str(n)) == len(str(x)) == 834 and signature(n) == signature(x)
    assert not any(palindrome(v) for v in (n,step(n),x,step(x),step(step(x))))
    assert palindrome(step(step(n)))
    return dict(anchor=2000, width=834, residue=n%99, witness=str(n),
                first_hit=2, anchor_large=max(pairs(step(x))),
                comparison_large=max(pairs(step(n))),
                predecessor_checks=[predecessor_prefix(x,g) for g in (0,1)])


def review(task):
    if not __debug__:
        raise RuntimeError("The empirical checks require Python assertions")
    data = audit()
    if task == "decimal_carry_alias":
        return 76, "local assignments", dict(width=data["width"], residue=data["residue"],
            first_hit=data["first_hit"], anchor_step=data["anchor"], source_is_196=False)
    if task != "decimal_carry_separation":
        raise ValueError(task)
    import json
    from pathlib import Path
    text = (Path(__file__).resolve().parents[1]/"formal/Continuum/CarrySeparation.lean").read_text(
        encoding="utf8")
    literal = text.split("def allowed : List (List Nat) :=",1)[1].split("def search",1)[0]
    x = orbit(2000)
    assert json.loads(literal) == [list(s) for s in options(x)[:60]]
    assert [r["dead_after"] for r in data["predecessor_checks"]] == [60,2]
    # Independent positive control. The actual predecessor must survive all 60 columns.
    active = {(0,0,-1)}
    for i,q in enumerate(pairs(x)[:60]):
        active = {v for state in active for _,v in choices(q,state,i==0)}
        assert active
    assert step(orbit(1999)) == x
    return 60, "allowed sets", dict(predecessors=data["predecessor_checks"],
                                    real_prefix_survives=True, closure_proved=False)


if __name__ == "__main__":
    import json
    print(json.dumps(audit(),indent=2))
