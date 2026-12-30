"""Audit saved phase-zero logs and replay the three n=26 prefixes in decimal.

Run python -B -m research.frame15_n26 from the repository root.
"""
import json
import struct
from itertools import combinations
from pathlib import Path

from .frame15_replay import TRIPLES, mirror, orbit
from .mixed_seam import cap, center, wrap


ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence"
PREFIXES = (
    [17, 5, 0, 3, 13, 2, 15, 5, 4, 0, 7, 18, 13, 8, 12, 14, 3, 12, 1, 7, 9, 8, 13, 6, 4, 7],
    [17, 5, 0, 3, 13, 2, 6, 14, 13, 9, 16, 18, 13, 8, 12, 14, 12, 12, 1, 7, 18, 17, 13, 6, 4, 7],
    [17, 8, 17, 17, 2, 18, 9, 7, 14, 12, 1, 16, 9, 11, 16, 9, 18, 3, 12, 10, 5, 8, 13, 6, 4, 7],
)


def coverage(n):
    files = sorted(EVIDENCE.glob(f"unrestricted_n{n}_all_b_*.jsonl"))
    rows = [json.loads(line) for file in files
            for line in file.read_text(encoding="utf-8").splitlines() if line.strip()]
    hist = [0] * 25
    cursor = 0
    batches = []
    for row in sorted(rows, key=lambda r: r["start"]):
        assert row["n"] == n and row["fast"] and not row["single"] and not row["wave"]
        assert cursor == row["start"] < row["stop"] <= 8193
        cursor = row["stop"]
        h = row["hist"]
        assert len(h) == 25 and all(x >= y >= 0 for x, y in zip(h, h[1:]))
        hist = [x + y for x, y in zip(hist, h)]
        if h[15]:
            batches.append([row["start"], row["stop"], h[15]])
    assert cursor == 8193 and hist[16] == 0
    return dict(n=n, chunks=len(rows), covered_endings=cursor, hist=hist,
                skipped_entries=sum(x["skipped_entries"] for x in rows),
                frame15_batches=batches)


def layer_keys():
    with (ROOT / ".tmp/long_clock/.tmp/multi_input.bin").open("rb") as f:
        f.seek(2410282 * 8)
        for _ in range(25):
            n = struct.unpack("<I", f.read(4))[0]
            yield struct.unpack(f"<{n}Q", f.read(n * 8))


def code(p):
    return sum(v * 19**j for j, v in enumerate(p[:-11:-1]))


def suffix_ids():
    endings = next(layer_keys())
    assert len(endings) == 8193
    return [endings.index(code(p)) for p in PREFIXES]


def analyze(p, seq, suffix):
    raw = [mirror(n) for n in seq]
    a = p
    failed_layer = None
    failed_local = None
    reason = None
    for t, layer in enumerate(layer_keys()):
        assert wrap(a, center(t)) == raw[4 * t]
        if failed_layer is None and code(a) not in layer:
            failed_layer = t
        if t == 24:
            break
        try:
            a = cap(a, t)
        except ValueError as exc:
            failed_local = t + 1
            reason = str(exc)
            break
    assert min(x for x in (failed_layer, failed_local) if x is not None) == 16
    phase = TRIPLES.index(p[:3])
    first = next((k for k in range(0, 97, 2)
                  if raw[k][:3] != TRIPLES[(phase + k // 2) % 4]), None)
    mismatch = next((k for k in range(0, 97, 4)
                     if raw[k][len(raw[k])//2-3:len(raw[k])//2+4] != center(k//4)), None)
    detail = None
    if first is not None and first >= 2 and raw[first-2][:3] == [17, 13, 14]:
        q = raw[first-1]
        assert q[:3] == [8, 12, 9]
        # A run of 9s propagates the reverse carry from the next reset.
        j = next(i for i in range(3, len(q)) if q[i] != 9)
        r = int(q[j] >= 10)
        assert raw[first][:3] == [17, 4+r, 9*(1-r)]
        detail = dict(before=raw[first-2][:6], after_growth=q[:6],
                      first_reset_index=j, first_reset_sum=q[j], reverse_carry=r)
    return dict(suffix=suffix, prefix=p, seed=str(seq[0]), first_failed_suffix_layer=failed_layer,
                transition=detail,
                first_failed_local_frame=failed_local, local_reason=reason,
                first_wrong_triple=first, observed=raw[first][:3] if first is not None else None,
                expected=TRIPLES[(phase + first // 2) % 4] if first is not None else None, first_center_mismatch_at_frame_boundary=mismatch,
                outer_sums_60_62_64=[raw[t][0] for t in (60, 62, 64)])


def lift_test(a, b):
    # These variants test coalescence only. They need not pass the initial filters.
    positions = [i for i in range(len(a)) if a[i] != b[i]]
    assert positions == [6, 7, 8, 9, 10, 16, 20, 21]
    assert all(abs(a[i] - b[i]) == 9 for i in positions)
    merged = 0
    for mask in range(256):
        p = a.copy()
        for j, i in enumerate(positions):
            if mask >> j & 1:
                p[i] = b[i]
        seq = orbit(p)
        next(seq)
        next(seq)
        value = next(seq)
        if mask == 0:
            reference = value
        compatible = (p[9] == 0 or (p[8] > 9 and p[10] > 9)) and (p[20] == 18 or p[21] < 9)
        assert (value == reference) == compatible
        merged += int(compatible)
    return dict(variants=256, merged_at_two=merged, common_integer=str(reference))


def report():
    a, b = coverage(25), coverage(26)
    ids = suffix_ids()
    assert len(set(ids)) == len(PREFIXES) == b["hist"][15]
    for lo, hi, count in b["frame15_batches"]:
        assert sum(lo <= x < hi for x in ids) == count
    seq = [list(orbit(p)) for p in PREFIXES]
    traces = [analyze(p, x, i) for p, x, i in zip(PREFIXES, seq, ids)]
    merges = []
    for i, j in combinations(range(len(ids)), 2):
        same = next((k for k in range(97) if seq[i][k] == seq[j][k]), None)
        changes = [[k, u, v] for k, (u, v) in enumerate(zip(PREFIXES[i], PREFIXES[j])) if u != v]
        merges.append(dict(suffixes=[ids[i], ids[j]], first_equal_integer_through_96=same,
                           equal_sums_after_one=mirror(seq[i][1]) == mirror(seq[j][1]),
                           changes=changes if same is not None else None))
    return dict(coverage=[a, b], n26_replays=traces, comparisons=merges,
                lift_test=lift_test(PREFIXES[0], PREFIXES[1]))


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
