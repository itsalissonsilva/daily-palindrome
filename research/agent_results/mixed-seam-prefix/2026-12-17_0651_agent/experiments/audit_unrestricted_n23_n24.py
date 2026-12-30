"""Independent exact audit of unrestricted n=23 / n=24 ALL b>=1 JSONL outputs."""
import json
import sys
from pathlib import Path

EV = Path(__file__).resolve().parent.parent / "evidence"


def audit(n, files):
    rows = []
    for fn in files:
        p = EV / fn
        if not p.exists():
            continue
        for line in p.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or not line.startswith("{"):
                continue
            r = json.loads(line)
            if r.get("n") == n and r.get("fast") and not r.get("wave") and not r.get("single"):
                rows.append(r)
    rows.sort(key=lambda r: (r["start"], r["stop"]))
    cur = 0
    covered = 0
    gaps = []
    hist = [0] * 25
    joins = 0
    ext = 0
    skipped = 0
    secs = 0.0
    for r in rows:
        if r["start"] > cur:
            gaps.append((cur, r["start"]))
        assert r["start"] >= cur, f"Overlap at {cur} vs {r['start']}"
        cur = r["stop"]
        covered += r["stop"] - r["start"]
        for i, v in enumerate(r["hist"]):
            hist[i] += v
        joins += r.get("joins", 0)
        ext += r.get("extensions", 0)
        skipped += r.get("skipped_entries", 0)
        secs += r.get("seconds", 0.0)
    if cur < 8193:
        gaps.append((cur, 8193))
    last_nz = max((i for i, v in enumerate(hist) if v > 0), default=-1)
    summary = {
        "n": n,
        "chunks": len(rows),
        "covered_endings": covered,
        "complete": (covered == 8193 and not gaps),
        "gaps": gaps,
        "distinct_replays": hist[0],
        "joins": joins,
        "extensions": ext,
        "skipped_entries": skipped,
        "cpu_seconds": round(secs, 2),
        "max_frame_passed": last_nz,
        "hist": hist,
        "frame24_survivors": hist[24],
    }
    print(json.dumps(summary, indent=2))
    return summary


if __name__ == "__main__":
    n = int(sys.argv[1])
    files = sys.argv[2:]
    s = audit(n, files)
    if s["complete"] and s["frame24_survivors"] == 0:
        (EV / f"unrestricted_n{n}_all_b_summary.json").write_text(json.dumps(s, indent=2), encoding="utf-8")
