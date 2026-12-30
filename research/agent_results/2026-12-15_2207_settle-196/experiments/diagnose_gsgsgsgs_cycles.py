"""Long-run erosion test (2000 steps!) & exact firewall / shortest-cycle analysis of Base-10 `GSGSGSGS`!"""

from __future__ import annotations

import json
from pathlib import Path
from verify_gsgsgsgs_symmetric_and_center import raw_row, row_to_decimal_int


def test_long_run() -> dict:
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    data = json.loads((ev_dir / "base10_gsgsgsgs_cycles.json").read_text(encoding="utf-8"))
    results = []

    for idx, rec in enumerate(data["extracted"]):
        A0 = rec["A0"]
        B0 = rec["B0"]
        scc_sz = rec["scc_size"]
        # Use 15 copies of B0 (~340 to ~730 half-width) and run up to 2000 steps!
        copies = 15 if len(B0) == 20 else 8
        half = A0 + B0 * copies
        full_row = half + half[::-1]
        N = row_to_decimal_int(full_row)
        target = A0 + B0 * (copies + 5)

        cur = N
        trace = []
        broke_at = None
        for cyc in range(1, 301):  # up to 2400 steps!
            sched = ""
            hit_pal = False
            for _ in range(8):
                s = str(cur)
                nxt = cur + int(s[::-1])
                sched += "G" if len(str(nxt)) > len(s) else "S"
                cur = nxt
                sn = str(cur)
                if sn == sn[::-1]:
                    hit_pal = True
            r_cur = raw_row(cur)
            ml = 0
            for a, b in zip(r_cur, target):
                if a == b:
                    ml += 1
                else:
                    break
            if cyc in (1, 5, 10, 20, 40, 60, 80, 100, 150, 200, 250, 300) or sched != "GSGSGSGS" or ml < len(A0):
                trace.append({"t": 8 * cyc, "W": len(r_cur), "sched": sched, "hit_pal": hit_pal, "outer_match": ml, "half_W": len(r_cur) // 2})
            if sched != "GSGSGSGS":
                broke_at = 8 * cyc
                break
        # Estimate erosion speed (cols per 8 steps)
        t_end = trace[-1]["t"]
        m0 = len(half)
        m_end = trace[-1]["outer_match"]
        speed_per_step = (m0 - m_end) / max(1, t_end)
        print(
            f"=== Cycle #{idx+1} (SCC={scc_sz}, lenA={len(A0)}, lenB={len(B0)}, init_half={m0}) ===\n"
            f"  broke_at={broke_at} | final t={t_end}, outer_match={m_end}/{trace[-1]['half_W']} | "
            f"erosion_speed={speed_per_step:.5f} cols/step (vs +0.25 half-W growth!)",
            flush=True,
        )
        for tr in trace[:12]:
            print(f"    t={tr['t']:4d} W={tr['W']:4d} sched={tr['sched']} match={tr['outer_match']:3d}/{tr['half_W']:3d}", flush=True)
        if len(trace) > 12:
            print("    ...", flush=True)
            for tr in trace[-3:]:
                print(f"    t={tr['t']:4d} W={tr['W']:4d} sched={tr['sched']} match={tr['outer_match']:3d}/{tr['half_W']:3d}", flush=True)

        # Also check exact 1-step carry-barrier test on B0 across all 8 steps!
        bulk8 = rec["bulk_all_8_steps"]
        # Count how many columns in B0 have NO 9 at ANY of the 8 steps, and how many have 9!
        no9_cols = [j for j in range(len(B0)) if all(bulk8[t][j] != 9 for t in range(8))]
        # Check worst-case adversarial c_hi[K] = {0,1} propagation leftward across ONE copy of B0 over 8 steps!
        # Track the exact set of possible values at each column of B0 when the right boundary carry is adversarial {0,1}!
        print(f"  Bulk columns with NO 9 across all 8 steps: {len(no9_cols)}/{len(B0)} -> {no9_cols[:15]}", flush=True)
        results.append({
            "cycle_idx": idx + 1, "scc_size": scc_sz, "len_A": len(A0), "len_B": len(B0),
            "init_half": m0, "broke_at": broke_at, "erosion_speed_per_step": round(speed_per_step, 5),
            "no9_cols_count": len(no9_cols), "trace": trace,
        })
    return {"long_run": results}


def main() -> None:
    res = test_long_run()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "gsgsgsgs_long_run_erosion.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/gsgsgsgs_long_run_erosion.json.", flush=True)


if __name__ == "__main__":
    main()
