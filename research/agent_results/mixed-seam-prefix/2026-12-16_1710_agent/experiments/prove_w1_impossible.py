"""Test whether w1_C0 (C0=[0], tile=[9,0,9,18]) has a FINITE-STATE ALL-WIDTH,
ALL-CLOCK, ALL-PHASE IMPOSSIBILITY PROOF via RightDP[L] rigidity!
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from analyze_all_waves import build_wave_spec, suffix_step_gen


def test_w1_rigidity(max_L=14):
    spec = build_wave_spec([0])
    P = spec["P"]
    V = {p: {(x,) for x in range(19) if x != 9 and int(x > 9) == spec["reqs"][p][0]} for p in range(P)}
    for L in range(2, max_L + 1):
        V_next = {}
        for p in range(P):
            tgt = V[(p + 1) % P]
            cur = set()
            for sp in V[p]:
                for d in range(19):
                    s = (d,) + sp
                    nxts = suffix_step_gen(s, p, spec)
                    if nxts and not nxts.isdisjoint(tgt):
                        cur.add(s)
            V_next[p] = cur
        V = V_next
        v0 = sorted(V[0])
        v2 = sorted(V[2])
        print(f"L={L:2d}: |V[0..3]|={[len(V[p]) for p in range(P)]} | V[0]={[[x for x in s] for s in v0[:6]]}", flush=True)


if __name__ == "__main__":
    test_w1_rigidity(14)
