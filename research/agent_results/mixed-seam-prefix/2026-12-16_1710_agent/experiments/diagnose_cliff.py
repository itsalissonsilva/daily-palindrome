"""Inspect the cliff drop at n=12 (124 -> 0 at frame 7->8) and n=13 (320 -> 0 at frame 8->9)!
WHY do ALL 124 survivors at n=12 fail on frame 7->8? What failure mode hits them?!
"""
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.mixed_seam import C0, cap, complement, port_law, ports, requirement
from right_dp import build_dp

CKPT = Path(__file__).resolve().parent.parent / "checkpoints"


def diagnose(n, target_frame):
    core8 = [tuple(x) for x in json.loads((CKPT / "left_core_L8.json").read_text())]
    # Use RightDP[7] (or 8)
    _, V7 = build_dp(7)
    V7_0 = V7[0]
    ov = 8 + 7 - n
    buckets = {}
    for suf in V7_0:
        buckets.setdefault(suf[:ov], []).append(suf[ov:])

    fail_reasons = Counter()
    end_states = Counter()
    samples = []
    count = 0
    for lp in core8:
        for tail in buckets.get(lp[8 - ov:], ()):
            a = list(lp + tail)
            x = a
            ok = True
            for t in range(target_frame):
                try:
                    x = cap(x, t)
                except ValueError:
                    ok = False
                    break
            if not ok:
                continue
            # Entered target_frame! Check polarity & cap at target_frame!
            h, _, _ = requirement(target_frame)
            if x[0] != 17 or x[-1] == 9 or int(x[-1] > 9) != h:
                continue
            count += 1
            try:
                nxt = cap(x, target_frame)
                h2, _, _ = requirement(target_frame + 1)
                if nxt[-1] == 9 or int(nxt[-1] > 9) != h2:
                    reason = f"next_polarity(x[-1]={nxt[-1]})"
                else:
                    reason = "SURVIVED!"
            except ValueError as e:
                reason = f"cap_err:{e} (x[-1]={x[-1]}, x[-3:]={x[-3:]})"
            fail_reasons[reason] += 1
            end_states[tuple(x[-4:])] += 1
            if len(samples) < 8:
                samples.append((a, x, reason))
    print(f"\n=== n={n}, entered frame {target_frame}: count={count} ===")
    print("Failure reasons:", fail_reasons.most_common(10))
    print("Top end-states x[-4:]:", end_states.most_common(10))
    for a, x, reason in samples[:5]:
        print(f"  a={a} -> x_{target_frame}={x} | {reason}")


if __name__ == "__main__":
    diagnose(12, 7)
    diagnose(13, 8)
