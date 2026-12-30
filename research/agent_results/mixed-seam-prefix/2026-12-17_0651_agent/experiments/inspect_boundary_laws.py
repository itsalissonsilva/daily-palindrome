"""Inspect exact lossless boundary laws on LeftCore (left columns) and RightDP (right columns)
to accelerate 100%-unrestricted T^{24} solving without ANY unverified assumptions.
"""
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
RUN = Path(__file__).resolve().parent.parent
CKPT = RUN / "checkpoints"

# 1. Inspect leftcore11.bin (all length-11 left prefixes surviving >= 11 frames / valid leftcore)
data = (CKPT / "leftcore11.bin").read_bytes()
n_lc = len(data) // 11
print(f"leftcore11.bin: {n_lc} prefixes of len 11")
by_l3 = defaultdict(set)
by_l4 = defaultdict(set)
by_l5 = defaultdict(set)
for i in range(n_lc):
    row = tuple(data[11*i : 11*(i+1)])
    by_l3[row[:3]].add(row[3])
    by_l4[row[:4]].add(row[4])
    by_l5[row[:5]].add(row[5])

print(f"Distinct len-3 prefixes in leftcore11: {len(by_l3)}")
for k, vs in sorted(by_l3.items()):
    print(f"  {list(k)} -> col3 in {sorted(vs)} ({len(vs)} vals)")
print(f"Distinct len-4 prefixes in leftcore11: {len(by_l4)}")
print(f"Distinct len-5 prefixes in leftcore11: {len(by_l5)}")

# 2. Inspect rightdp10_p0..7.bin (all length-10 right suffixes surviving >= 10 frames via port_law)
for p in range(8):
    rdata = (CKPT / f"rightdp10_p{p}.bin").read_bytes()
    n_rd = len(rdata) // 10
    s1 = defaultdict(int)
    s2 = defaultdict(int)
    s3 = defaultdict(int)
    by_last = defaultdict(set)
    for i in range(n_rd):
        row = tuple(rdata[10*i : 10*(i+1)])
        s1[row[-1]] += 1
        s2[row[-2:]] += 1
        s3[row[-3:]] += 1
        by_last[row[-1]].add(row[-2])
    print(f"rightdp10_p{p}: {n_rd:7d} rows | len1={dict(sorted(s1.items()))} | len2_distinct={len(s2):3d} | len3_distinct={len(s3):4d}")
    for last_v, prev_vs in sorted(by_last.items()):
        print(f"    last={last_v:2d} -> col[-2] in {sorted(prev_vs)} ({len(prev_vs)} vals)")
