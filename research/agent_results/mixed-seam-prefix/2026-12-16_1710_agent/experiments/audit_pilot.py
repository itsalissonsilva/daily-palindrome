"""Independent audit of pilot (n=1..10) and verification of pruning theorems."""
import itertools
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.mixed_seam import C0, cap, complement, port_law, ports, requirement

PILOT_DIR = ROOT / "research" / "agent_results" / "mixed-seam-prefix" / "pilot"
FRONT = [[17, 13, 14], [17, 5, 0], [17, 6, 11], [17, 8, 17]]
ENDS = [[3, 3], [12, 3], [4, 7], [13, 7], [9, 7], [18, 7]]
I0 = [9] + C0 + [9] + complement(C0)


def count_frames(a, max_frames=24):
    """Number of frames entered with valid polarity (matching pilot.cjs convention).
    pilot.cjs checks p[0]==17 and polarity at start of frame t, then increments survived[t].
    """
    x = list(a)
    for t in range(max_frames):
        h, _, _ = requirement(t)
        if x[0] != 17 or x[-1] == 9 or int(x[-1] > 9) != h:
            return t
        try:
            x = cap(x, t)
        except ValueError:
            return t + 1
    # Check final frame entry polarity? No, pilot.cjs increments survived[frames] after loop
    return max_frames + 1


def audit_insertion_identity():
    """Verify cap(A + I_t^k, t) == cap(A, t) + I_{t+1}^k on random/representative prefixes."""
    from research.mixed_seam import CYCLE
    It = [[9] + CYCLE[t][0] + [9] + complement(CYCLE[t][0]) for t in range(8)]
    tested = 0
    for n in range(5, 11):
        data = json.loads((PILOT_DIR / f"evidence-{n}-24-0-1.json").read_text())
        for a in data["best"]:
            x0 = list(a)
            x1 = list(a) + It[0]
            x2 = list(a) + It[0] * 2
            for t in range(6):
                try:
                    nx0 = cap(x0, t)
                except ValueError:
                    break
                nx1 = cap(x1, t)
                nx2 = cap(x2, t)
                assert nx1 == nx0 + It[(t + 1) % 8], f"Insertion k=1 failed at n={n}, t={t}"
                assert nx2 == nx0 + It[(t + 1) % 8] * 2, f"Insertion k=2 failed at n={n}, t={t}"
                x0, x1, x2 = nx0, nx1, nx2
                tested += 1
    print(f"Insertion identity audit: PASS ({tested} transitions verified for k=1,2)")


def audit_pilot():
    t0 = time.time()
    summary = []
    for n in range(1, 11):
        pfile = PILOT_DIR / f"evidence-{n}-24-0-1.json"
        data = json.loads(pfile.read_text())
        # Verify every best representative via cap()
        for t, rep in enumerate(data["best"]):
            cf = count_frames(rep)
            assert cf > t, f"n={n} t={t} rep failed: cf={cf}"
        if n <= 7:
            if n < 3:
                gen = ([17, *x] for x in itertools.product(range(19), repeat=n - 1))
            elif n < 5:
                gen = (b + list(x) for b in FRONT for x in itertools.product(range(19), repeat=n - 3))
            else:
                gen = (
                    b + list(x) + e
                    for b in FRONT
                    for x in itertools.product(range(19), repeat=n - 5)
                    for e in ENDS
                )
            counts = [0] * 25
            total = 0
            for a in gen:
                total += 1
                cf = count_frames(a)
                for t in range(min(cf, 25)):
                    counts[t] += 1
            assert total == data["checked"], f"n={n}: total {total} != {data['checked']}"
            assert counts == data["survived"], f"n={n}: counts {counts[:8]} != {data['survived'][:8]}"
            audit_level = "full_recount_exact"
        else:
            audit_level = "representatives_verified"
        max_frame_entered = len(data["best"]) - 1 if data["best"] else -1
        summary.append({
            "n": n,
            "checked": data["checked"],
            "max_frame_entered": max_frame_entered,
            "survived_prefix": data["survived"][:7],
            "audit_level": audit_level,
        })
        print(f"n={n:2d}: checked={data['checked']:10,} max_frame={max_frame_entered} survived[:7]={data['survived'][:7]} [{audit_level}]")
    audit_insertion_identity()
    print(f"Pilot audit completed in {time.time()-t0:.2f}s")
    out = Path(__file__).resolve().parent.parent / "evidence" / "pilot_audit.json"
    out.write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
    audit_pilot()
