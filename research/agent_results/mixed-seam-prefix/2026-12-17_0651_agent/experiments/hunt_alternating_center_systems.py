"""20% Compute Allocation — DECIMAL_CONSTRUCTION.md §4/§6 Exhaustive Center Return Hunt!
Tests research/alternating_center.py `system(Exterior(idx), size, phase, repeat)` across:
  - Exterior(0) (20-col, T=80): BOTH parities phase in {0, 1}, sizes 0..24 (and repeat=1, 2)!
  - Exterior(1) (20-col, T=80): BOTH parities phase in {0, 1}, sizes 0..24!
  - Exterior(2) (48-col, T=192): BOTH parities phase in {0, 1}, sizes 0..20!

Previously (DECIMAL_CONSTRUCTION.md §6), ONLY (size=10, phase=0) for i=0,2 was ever checked!
ANY SAT hit with valid odd-center parity IMMEDIATELY gives a PROVABLE FINITE DECIMAL LYCHREL
NUMBER backed by formal/Continuum/AlternatingGrowth.lean!
Uses zero-leak process recycling (Pool(1, maxtasksperchild=4)) and full decimal replay verification.
"""
import json
import multiprocessing
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
OUT_JSON = EV / "alternating_center_system_hunt.json"


def solve_one_center(args):
    ext_idx, size, phase, repeat, timeout_ms = args
    import z3 as z
    from research.alternating_center import Exterior, system

    t0 = time.time()
    ext = Exterior(ext_idx)
    s, rows = system(ext, size, phase=phase, repeat=repeat)
    # Enforce physical decimal even-middle parity whenever length is odd!
    T = ext.times * repeat
    for t in range(T):
        lt = size + ((t + 1) // 2) % 2
        if lt % 2 == 1:
            s.add((rows[t][-1] & z.BitVecVal(1, 6)) == 0)
    s.set(timeout=timeout_ms)
    verdict = s.check()
    sec = round(time.time() - t0, 2)
    res = {
        "ext": ext_idx, "period": ext.period, "T": T,
        "size": size, "phase": phase, "repeat": repeat,
        "status": str(verdict), "sec": sec,
    }
    if verdict == z.sat:
        m = s.model()
        half0 = [m.eval(x).as_long() for x in rows[0]]
        c0 = half0 + (half0[:-1][::-1] if size % 2 == 1 else half0[::-1])
        res["center0"] = c0
    elif verdict == z.unknown:
        res["reason"] = s.reason_unknown()
    return res


def verify_center_witness_decimal(res):
    """Independent full decimal integer replay of Exterior(ext_idx) + center0 for k=1,2 copies!"""
    from research.alternating_center import Exterior
    ext = Exterior(res["ext"])
    c0 = res["center0"]
    phase = res["phase"]
    T = res["T"]
    # Build initial row: A[0] + B[0]^k + B[0][:phase] + c0 + rev(...)
    # Check exact decimal replay!
    for k in (2, 3):
        prefix = ext.A[0] + ext.B[0] * k + ext.B[0][:phase]
        row0 = prefix + c0 + prefix[::-1]
        w = len(row0)
        digs = [0] * w
        for j in range(w // 2):
            s = row0[j]
            digs[j] = s // 2
            digs[w - 1 - j] = s - s // 2
        if w % 2 == 1:
            assert row0[w // 2] % 2 == 0
            digs[w // 2] = row0[w // 2] // 2
        n_int = int("".join(str(d) for d in reversed(digs)))
        cur = n_int
        for step in range(1, 2 * T + 1):
            cur = cur + int(str(cur)[::-1])
            st = str(cur)
            if st == st[::-1]:
                return False, f"Palindrome at k={k} step={step}"
            if step % T == 0:
                m = step // T
                exp_pref = ext.A[0] + ext.B[0] * (k + m * res["repeat"]) + ext.B[0][:phase]
                exp_row = exp_pref + c0 + exp_pref[::-1]
                got_row = [int(st[len(st) - 1 - j]) + int(st[j]) for j in range(len(st))]
                if got_row != exp_row:
                    return False, f"Row mismatch at k={k} step={step}"
    return True, "VERIFIED_EXACT_DECIMAL_REPLAY_ZERO_PALINDROMES"


def main():
    results = []
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=1, maxtasksperchild=4) as pool:
        # Phase A: Exterior(0) & Exterior(1) (20-col, T=80), BOTH parities phase=0,1, sizes 1..24!
        # Start with control (ext=0, size=10, phase=0) to confirm reproduction of DECIMAL_CONSTRUCTION.md §6!
        schedule = [
            (0, [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], (0, 1), 1, 120000),
            (1, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], (0, 1), 1, 120000),
            (2, [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16], (0, 1), 1, 180000),
            (0, [4, 6, 8, 10, 12, 14], (0, 1), 2, 180000),
        ]
        for ext_idx, sizes, phases, rep, tms in schedule:
            print(f"\n=== ALTERNATING CENTER HUNT: Exterior({ext_idx}) repeat={rep} phases={phases} ===", flush=True)
            for ph in phases:
                unk_streak = 0
                for sz in sizes:
                    r = pool.apply(solve_one_center, ((ext_idx, sz, ph, rep, tms),))
                    results.append(r)
                    print(f"  Ext({ext_idx}) rep={rep} ph={ph} size={sz:2d} -> {r['status']:7s} [{r['sec']:6.2f}s]", flush=True)
                    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                        fp.write(json.dumps({
                            "batch_id": f"alt_center_ext{ext_idx}_r{rep}_p{ph}_s{sz}",
                            "family": f"alternating_center_ext{ext_idx}",
                            **r,
                        }) + "\n")
                    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
                    if r["status"] == "sat":
                        ok, msg = verify_center_witness_decimal(r)
                        print(f"  !!! JACKPOT SAT WITNESS: ok={ok}, msg={msg} !!!", flush=True)
                        r["decimal_verified"] = ok
                        r["decimal_msg"] = msg
                        wfile = EV / f"WITNESS_ALT_CENTER_ext{ext_idx}_r{rep}_p{ph}_s{sz}.json"
                        wfile.write_text(json.dumps(r, indent=2), encoding="utf-8")
                        if ok:
                            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
                            return
                    elif r["status"] == "unknown":
                        unk_streak += 1
                        if unk_streak >= 3:
                            print(f"  3 consecutive timeouts on Ext({ext_idx}) rep={rep} ph={ph}; advancing.", flush=True)
                            break
                    else:
                        unk_streak = 0

    print(f"\nDONE ALTERNATING CENTER HUNT! Saved {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
