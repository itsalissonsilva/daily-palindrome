"""Replay concrete decimal witnesses using only ordinary Python integer arithmetic."""
from pathlib import Path
import json
from research.carry_alias import palindrome,signature
from research.energy_tail import step,pairs
from research.transfer_control import orbit,carries

HERE = Path(__file__).parent
MARKS = {0,1,5,9,13,17}


def read(name):
    return json.loads((HERE/name).read_text(encoding="utf8"))


def markers(n):
    return tuple(x if x in MARKS else -1 for x in pairs(n))


def chain(record, refined):
    t = record["t"]
    source = orbit(t-1)
    total = []
    assert len(record["predecessors"]) == 2
    for i,raw in enumerate(record["predecessors"]):
        z = int(raw)
        x,y = step(source),step(z)
        assert z > 0 and x != y and source%99 == z%99
        assert len(str(z)) == len(str(y)) == len(str(x))
        if t == 2000:
            assert len(str(source)) == len(str(z))
        assert x%99 == y%99 and x%9 == 196*pow(2,t+i,9)%9
        assert x%11 == 0 and signature(x) == signature(y)
        if refined:
            assert markers(x) == markers(y)
        assert max(pairs(x)) >= 10 and not palindrome(y)
        total.append([t+i,source%99,x%99,len(str(x)),max(pairs(step(y))),
                      sum(a!=b for a,b in zip(pairs(x),pairs(y)))])
        source = y
    end = step(source)
    assert max(pairs(end)) <= 9 and palindrome(step(end))
    actual = orbit(t+2)
    assert end != actual and max(pairs(actual)) >= 10
    return total


def columns(n):
    p,c = pairs(n),carries(n)
    return tuple((q,c[i],c[i+1],c[-2-i],c[-1-i]) for i,q in enumerate(p[:len(p)//2]))


def blocks():
    z = orbit(1999)
    base = columns(z),columns(step(z))
    data = read("two_row_controls.json")
    assert len(data) == len(base[0])-4 == 413
    depths = []
    for i,(m,j,d) in enumerate(data):
        n = step(m)
        assert m>0 and m%99==77 and n%99==55
        assert len(str(m)) == len(str(n)) and len(str(n))%2 == 0
        assert 0 <= j and 2*(j+5)<=len(str(n))
        for a,b in zip(base,(columns(m),columns(n))):
            assert a[0] == b[0] and a[i:i+5] == b[j:j+5]
        assert 0<=d<=100
        for _ in range(d):
            assert max(pairs(n))>=10
            n = step(n)
        assert max(pairs(n))<=9 and palindrome(step(n))
        depths.append(d)
    return dict(positions=len(data), longest=max(depths), shortest=min(depths),
                transitions=sum(depths), distinct=len({m for m,_,_ in data}))


def permutations():
    data = read("agent_results/2026-12-15_1752_one-carry/evidence/permutation_nogo.json")
    verified = []
    for row in data["B1_scan_1999_2025"]:
        if not row.get("witness_int_str"):
            continue
        n = int(row["witness_int_str"])
        x = orbit(row["t"])
        assert len(str(x)) == len(str(n)) and x%99 == n%99
        assert sorted(pairs(x)) == sorted(pairs(n))
        assert not palindrome(step(n)) and max(pairs(step(n))) < 10 and palindrome(step(step(n)))
        verified.append(row["t"])
    return verified


def review(task):
    if not __debug__:
        raise RuntimeError("Replay requires Python assertions")
    if task == "decimal_alias_chain":
        data = chain(read("alias_chain.json"),False)
        return 2,"signature-preserving substitutions",dict(replay=data, real_orbit_hit=False)
    if task == "decimal_marked_chain":
        data = [chain(read(f"refined_{t}.json"),True) for t in (2000,2033)]
        return 4,"marked substitutions",dict(replays=data, marked=sorted(MARKS))
    if task == "decimal_three_state_all_seeds":
        from research.three_states import check,all_seeds
        result = blocks()
        result.update(tail_check=check(), common_letter=all_seeds())
        return 190, "leading and final letter cases", result
    if task == "decimal_block_obstruction":
        result = blocks()
        return result["positions"],"two-row blocks",result
    raise ValueError(task)


if __name__=="__main__":
    print("independent integer witnesses",permutations())
    for task in ("decimal_alias_chain","decimal_marked_chain","decimal_block_obstruction"):
        print(task, review(task))
