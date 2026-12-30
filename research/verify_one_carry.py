"""Independently reconstruct every suffix separation in the agent's reported cliques."""
from itertools import combinations
from research.energy_tail import step,pairs
from research.persistence_review import read,permutations


def encode(n):
    p=pairs(n)
    k=len(p)//2
    return tuple(p[:k]) + (p[k] if len(p)%2 else -1,)


def decode(w):
    p=w[:-1]
    center='' if w[-1]==-1 else str(w[-1]//2)
    n=int(''.join(str((a+1)//2) for a in p)+center+''.join(str(a//2) for a in p[::-1]))
    assert encode(n)==w
    return n


def verify(row,positive):
    words=[tuple(map(int,a.split())) for a in row["clique_prefixes"]]
    assert len(set(words))==len(words)==row["clique_lower_bound"]
    suffix={u:sorted((v[len(u):] for v in positive if len(v)>len(u)
                      and v[:len(u)]==u), key=len) for u in words}
    assert all(suffix.values())
    def distinguish(u,v):
        for a,b in ((u,v),(v,u)):
            for z in suffix[a][:2]:
                n=decode(b+z)
                for d in range(61):
                    if max(pairs(n))<10:
                        return d
                    n=step(n)
        raise AssertionError((u,v))
    depths=[distinguish(a,b) for a,b in combinations(words,2)]
    return len(words),len(depths),max(depths)


def check():
    data=read('agent_results/2026-12-15_1752_one-carry/evidence/deep_obstructions.json')
    x=196
    words=[]
    for _ in range(360):
        words.append(encode(x))
        x=step(x)
    out={'single':verify(data['myhill_nerode_P1'],words)}
    for row in data['myhill_nerode_Mod6']['phases']:
        i=row['phase']
        out[f"phase_{i}"]=verify(row,words[i::6])
    for key,row in data['myhill_nerode_Block_k'].items():
        out[key]=verify(row,words[::int(key.split('_')[-1])])
    return out


def final_checks():
    info=read("agent_results/2026-12-15_1752_one-carry/evidence/final_checks.json")
    values=[(180,2),(280,3)]
    for trial in info["hand_proof_checks"].values():
        for row in trial.get("width2_neg_depths",trial.get("neg_depths",{})).values():
            values.append((row["int"],row["steps_to_F"]))
    for n,d in values:
        for _ in range(d):
            assert max(pairs(n))>=10
            n=step(n)
        assert max(pairs(n))<10
    n=info["B4_analysis"]["witness_18_18_18_int"]
    assert any(encode(n)[i:i+3]==(18,18,18) for i in range(len(encode(n))-3))
    for _ in range(4):
        n=step(n)
    assert max(pairs(n))<10
    return len(values)+1


if __name__=="__main__":
    print("final control replays",final_checks())
    print("verified permutations",permutations())
    print(check())
