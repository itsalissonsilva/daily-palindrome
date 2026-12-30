"""Replay the carry-labelled path from 196 and the repeatable spatial walks.

A time is measured before the next addition. The second replay counts
the first half through the center with the ordinary carry label there.
"""
from collections import Counter
import json

from .ordered_descent import integer
from .termination import raw, rows


def decorate(p):
    incoming = []
    carry = 0
    for a in p:
        incoming.append(carry)
        carry = (a+carry)//10
    return tuple(zip(p, incoming, reversed(incoming)))


def counts(tags):
    return Counter(tags), Counter(zip(tags, tags[1:]))


def pumped(p, k):
    """The three spatial loops cut out of time 211."""
    if k < 0 or len(p) != 93:
        raise ValueError("need a nonnegative exponent and the width-93 row")
    return p[:33]*k + p[33:34] + p[34:58]*k + p[58:60] + p[60:]*k


def replay():
    path = list(rows(196, 213))
    early, late = raw(path[1].n), raw(path[211].n)
    x, y = decorate(early), decorate(late)
    assert all(z.carries and not z.palindrome for z in path[1:212])
    assert all(path[i].growth and not path[i+1].growth for i in (1,211))
    assert x == ((15,0,1),(16,1,1),(15,1,0))
    assert late[:33] == late[60:][::-1] and late[34:59] == late[34:59][::-1]
    assert late[46] == 6
    assert tuple(y[i] for i in (0,33,34,58,59,92)) == (x[0],x[0],x[1],x[1],x[2],x[2])
    assert pumped(late,0) == early and pumped(late,1) == late
    for k in (0,1,2,3,8,19):
        p = pumped(late,k)
        assert len(p) == 3+90*k and raw(integer(p)) == p
        z = decorate(p)
        assert z == pumped(y,k)
        assert z[0] == x[0] and z[-1] == x[-1]
        for base, full, actual in zip(counts(x),counts(y),counts(z)):
            assert not (base-full)
            assert all(actual[a] == base[a]+k*(full[a]-base[a])
                       for a in actual.keys() | full.keys())
        n, nxt = rows(integer(p),2)
        assert n.growth and not nxt.growth and not nxt.palindrome
    return dict(initial=path[1].n, later=path[211].n,
                indices=[1,211], safe_steps=210,
                growths=sum(v.growth for v in path[1:211]),
                labels=[y[i] for i in (0,33,34,58,59,92)],
                loop_lengths=[33,24,33], center=late[46])


def half_replay():
    """A separate obstruction for a sum taken only through an unmarked center."""
    start = decorate((15,16,15))[:2]
    for t, row in enumerate(rows(196,4167)):
        assert row.carries and not row.palindrome
    assert t==4166 and row.width==1743 and row.growth
    p = raw(row.n)
    half = decorate(p)[:872]
    assert (half[0],half[114],half[115],half[871]) == (
        start[0],start[0],start[1],start[1])
    for k in (0,1,2):
        z = half[:114]*k + half[114:115] + half[115:871]*k + half[871:]
        h = tuple(a[0] for a in z)
        full = h+h[-2::-1]
        assert len(full)==3+1740*k and raw(integer(full)) == full
        assert decorate(full)[:len(h)]==z
        for base, whole, actual in zip(counts(start),counts(half),counts(z)):
            assert not (base-whole)
            assert all(actual[a] == base[a]+k*(whole[a]-base[a])
                       for a in actual.keys() | whole.keys())
    return dict(indices=[1,4166], loop_lengths=[114,756],
                labels=[half[i] for i in (0,114,115,871)])


if __name__ == "__main__":
    print(json.dumps(dict(full=replay(), half=half_replay())))
