"""20% Compute Allocation (§5.4 Deep Follow-Up):
1. Close the ONLY 1 unknown from the 432-case §5.4 audit: L8_birth_8_p16 M=3 (sharded 4-way against all 1,144 states!).
2. Deeply audit w6_L14_5_p2 (L=14, P_col=2 -> lcm(2,8)=8 half-steps!):
   - 4-bit rigidity across ALL 14 pin columns 0..13 (free=4).
   - 1,144-state bridges at M = 0, 1, 2, 3, 4, 5, 6 (wo in all non-rigid pins or wo=0..13, t_sh=0..3)!
3. Check L6_birth_1_p18 across ALL 6 pin columns 0..5.
4. Resolve the 2 unknown 4-bit rigidity classifications: L8_birth_20_p48 (pin 0,1) & L8_birth_23_p48 (pin 0) at 120s cap.
5. Push ALL FOUR short-clock P_col=16 (8-frame!) L8_birth waves (8, 10, 21, 24) to M = 4, 5 against all 1,144 states!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

import z3 as z
from audit_w6_and_birth_waves import check_4bit_rigidity_single_pin
from resolve_open_bridges_M7_and_L4 import build_bridge_solver

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "deep_audit_w6_p2_and_L8_p16.json"


def solve_sharded_bridge(codes, tile, P, M, wo, t_sh, n_shards=4, timeout_ms=90000):
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]
    statuses = []
    tot_sec = 0.0
    sat_model = None
    for idx, sh in enumerate(shards):
        s, rows, hist, full32 = build_bridge_solver(sh, tile, P, M, wo, t_sh, timeout_ms=timeout_ms)
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        tot_sec += dt
        statuses.append(str(st))
        if st == z.sat:
            m = s.model()
            sat_model = {
                "shard": idx,
                "code32": m.eval(full32, model_completion=True).as_long(),
                "p0": [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)],
            }
            break
    overall = "sat" if "sat" in statuses else ("unsat" if all(x == "unsat" for x in statuses) else "unknown")
    return {"M": M, "wo": wo, "t_sh": t_sh, "n_shards": n_shards, "status": overall, "sec": round(tot_sec, 2), "sat_model": sat_model}


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    audit = json.loads((EV / "catalog_w6_and_birth_waves_audit.json").read_text(encoding="utf-8"))
    by_name = {w["name"]: w for w in audit}

    out = {"closed_L8_birth_8_M3": [], "w6_L14_5_p2": {}, "L6_birth_1_p18": {}, "rigidity_resolutions": {}, "L8_p16_M4_M5": {}}

    # 1. Close the single open case from L8_birth_8_p16 M=3!
    w8 = by_name["L8_birth_8_p16"]
    print("=== 1. Closing open case(s) of L8_birth_8_p16 M=3 (sharded 4-way, 120s) ===", flush=True)
    for b in w8["bridges_1144"]:
        if b["status"] != "unsat":
            r = solve_sharded_bridge(codes, w8["rep"], 16, b["M"], b["wo"], b["t_sh"], n_shards=4, timeout_ms=120000)
            out["closed_L8_birth_8_M3"].append(r)
            print(f"  L8_birth_8_p16 M={r['M']} wo={r['wo']} t_sh={r['t_sh']} -> {r['status']} [{r['sec']}s]", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({"batch_id": f"L8_birth_8_p16_M{r['M']}_wo{r['wo']}_tsh{r['t_sh']}", "family": "L8_birth_8_p16", **r}) + "\n")
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    # 2. Deep audit of w6_L14_5_p2 (L=14, P_col=2 -> P=lcm(2,8)=8 half-steps!)
    wp2 = by_name["w6_L14_5_p2"]
    print(f"\n=== 2. Deep audit of w6_L14_5_p2 (L=14, P_col=2, P=8) rep={wp2['rep']} ===", flush=True)
    pin_rig = {}
    for pin in range(14):
        st, dt, _ = check_4bit_rigidity_single_pin(wp2["rep"], 2, pin, free=4, timeout_ms=15000)
        pin_rig[str(pin)] = {"status": st, "sec": round(dt, 2)}
        print(f"  w6_L14_5_p2 pin={pin:2d} free=4: {st} [{dt:.2f}s]", flush=True)
    out["w6_L14_5_p2"]["rigidity_all14"] = pin_rig
    # Check 1,144-state bridges at P = 8 for M = 1..6 across wo in {0, 1} (and any non-rigid pins if needed; check wo=0, 1 first, then all 14 pins at M=1..4!)
    bridges_p2 = []
    for M in (1, 2, 3, 4, 5, 6):
        u_cnt = s_cnt = k_cnt = 0
        for wo in (0, 1):
            for t_sh in range(4):
                r = solve_sharded_bridge(codes, wp2["rep"], 8, M, wo, t_sh, n_shards=1 if M <= 4 else 4, timeout_ms=60000)
                bridges_p2.append(r)
                if r["status"] == "unsat": u_cnt += 1
                elif r["status"] == "sat": s_cnt += 1
                else: k_cnt += 1
        print(f"  w6_L14_5_p2 P=8 1,144-state M={M} (wo=0,1): UNSAT={u_cnt}/8, SAT={s_cnt}/8, UNK={k_cnt}/8", flush=True)
        with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
            fp.write(json.dumps({"batch_id": f"w6_L14_5_p2_P8_M{M}", "family": "w6_L14_5_p2", "M": M, "unsat": u_cnt, "sat": s_cnt, "unknown": k_cnt}) + "\n")
    out["w6_L14_5_p2"]["bridges_P8"] = bridges_p2
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    # 3. Check L6_birth_1_p18 across all 6 pin columns
    w6b = by_name["L6_birth_1_p18"]
    print(f"\n=== 3. L6_birth_1_p18 all 6 pins (L=6, P_col=18) ===", flush=True)
    for pin in range(6):
        st, dt, _ = check_4bit_rigidity_single_pin(w6b["rep"], 18, pin, free=4, timeout_ms=25000)
        out["L6_birth_1_p18"][str(pin)] = {"status": st, "sec": round(dt, 2)}
        print(f"  L6_birth_1_p18 pin={pin} free=4: {st} [{dt:.2f}s]", flush=True)
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    # 4. Resolve unknown 4-bit rigidity of L8_birth_20_p48 & L8_birth_23_p48 (120s cap)
    print("\n=== 4. Resolving unknown 4-bit rigidity (120s cap) ===", flush=True)
    for wname, pins in [("L8_birth_20_p48", (0, 1)), ("L8_birth_23_p48", (0,))]:
        w = by_name[wname]
        out["rigidity_resolutions"][wname] = {}
        for pin in pins:
            st, dt, _ = check_4bit_rigidity_single_pin(w["rep"], w["P_col"], pin, free=4, timeout_ms=120000)
            out["rigidity_resolutions"][wname][str(pin)] = {"status": st, "sec": round(dt, 2)}
            print(f"  {wname} pin={pin} free=4: {st} [{dt:.2f}s]", flush=True)
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    # 5. Push ALL FOUR P_col=16 L8_birth waves (8, 10, 21, 24) to M = 4, 5 against ALL 1,144 states (4-way sharded)!
    print("\n=== 5. Pushing ALL FOUR P_col=16 L8_birth waves to M=4, 5 (all 1,144 states, 4-way sharded) ===", flush=True)
    for wname in ("L8_birth_8_p16", "L8_birth_10_p16", "L8_birth_21_p16", "L8_birth_24_p16"):
        w = by_name[wname]
        out["L8_p16_M4_M5"][wname] = []
        for M in (4, 5):
            u_cnt = s_cnt = k_cnt = 0
            for wo in (0, 1):
                for t_sh in range(4):
                    r = solve_sharded_bridge(codes, w["rep"], 16, M, wo, t_sh, n_shards=4, timeout_ms=60000)
                    out["L8_p16_M4_M5"][wname].append(r)
                    if r["status"] == "unsat": u_cnt += 1
                    elif r["status"] == "sat": s_cnt += 1
                    else: k_cnt += 1
            print(f"  {wname} M={M}: UNSAT={u_cnt}/8, SAT={s_cnt}/8, UNK={k_cnt}/8", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({"batch_id": f"{wname}_M{M}", "family": wname, "M": M, "unsat": u_cnt, "sat": s_cnt, "unknown": k_cnt}) + "\n")
            OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/deep_audit_w6_p2_and_L8_p16.json!", flush=True)


if __name__ == "__main__":
    main()
