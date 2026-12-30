"""25% Compute Allocation — Unrestricted Exact Physical Phase-0 w5_I0 n = 23 Sweep
Across ALL Positive Clocks b >= 1 (ALL 8,193 Suffix Endings)!

Invokes the verified, pre-built native Rust solver .tmp/multi_sweep.exe (passed
multi_tests.exe 2/2) READ-ONLY with cwd = .tmp/long_clock (using the exact periodic
U_p suffix layers covering EVERY positive clock b >= 1; see research/MULTI_PAIR_RETURN.md).

Sweeps all 128 chunks f23:0:64 .. f23:8128:8193 (covering all 8,193 endings) in one
process load (only 10s table-load overhead!) with automatic resume from
evidence/unrestricted_n23_all_b.jsonl, immediate line-by-line flush, and instant
witness alert if any prefix reaches frame 24 (hist[24] > 0) or emits a match!
"""
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
OUT_JSONL = EV / "unrestricted_n23_all_b.jsonl"
ALERT_FILE = EV / "ALERT_N23_ALL_B_FRAME24_OR_MATCH.txt"

LONG_CLOCK_DIR = ROOT / ".tmp" / "long_clock"
EXE = ROOT / ".tmp" / "multi_sweep.exe"


def load_done_intervals():
    done = set()
    if OUT_JSONL.exists():
        for line in OUT_JSONL.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or not line.startswith("{"):
                continue
            try:
                rec = json.loads(line)
                if rec.get("n") == 23 and rec.get("fast") is True and rec.get("wave") is False:
                    done.add((rec["start"], rec["stop"]))
            except json.JSONDecodeError:
                pass
    return done


def main():
    assert EXE.exists(), f"Missing {EXE}"
    assert (LONG_CLOCK_DIR / ".tmp" / "multi_input.bin").exists(), "Missing long_clock multi_input.bin"

    done = load_done_intervals()
    total_endings = 8193
    chunk = 64
    intervals = []
    for lo in range(0, total_endings, chunk):
        hi = min(lo + chunk, total_endings)
        if (lo, hi) not in done:
            intervals.append((lo, hi))

    print(f"=== UNRESTRICTED n=23 ALL b>=1 (long_clock periodic U_p) ===", flush=True)
    print(f"Already completed chunks: {len(done)}, Remaining chunks: {len(intervals)} (covering {sum(hi-lo for lo,hi in intervals)} endings)", flush=True)
    if not intervals:
        print("ALL 8,193 ENDINGS AT n=23 (ALL b>=1) ALREADY COMPLETE!", flush=True)
        return

    args = [str(EXE)] + [f"f23:{lo}:{hi}" for lo, hi in intervals]
    t0 = time.time()
    proc = subprocess.Popen(
        args,
        cwd=str(LONG_CLOCK_DIR),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        bufsize=1,
    )

    completed_this_run = 0
    total_joins = 0
    total_ext = 0
    max_frame_seen = 0

    with OUT_JSONL.open("a", encoding="utf-8") as fout:
        for raw_line in proc.stdout:
            line = raw_line.rstrip("\r\n")
            if not line:
                continue
            if line.startswith("{"):
                fout.write(line + "\n")
                fout.flush()
                try:
                    rec = json.loads(line)
                    completed_this_run += 1
                    total_joins += rec.get("joins", 0)
                    total_ext += rec.get("extensions", 0)
                    hist = rec.get("hist", [])
                    last_nz = max((i for i, v in enumerate(hist) if v > 0), default=0)
                    if last_nz > max_frame_seen:
                        max_frame_seen = last_nz
                    el = time.time() - t0
                    print(
                        f"  [{len(done) + completed_this_run:3d}/128] f23:{rec['start']:4d}:{rec['stop']:4d} "
                        f"joins={rec['joins']:10d} maxF={last_nz:2d} sec={rec['seconds']:6.2f}s (cum={el:.1f}s)",
                        flush=True,
                    )
                    if len(hist) > 24 and hist[24] > 0:
                        msg = f"!!! FRAME 24 SURVIVOR AT n=23 ALL b>=1: {line}\n"
                        print(msg, flush=True)
                        with ALERT_FILE.open("a", encoding="utf-8") as af:
                            af.write(msg)
                except Exception as e:
                    print(f"  [PARSE WARN] {e}: {line}", flush=True)
            else:
                # Diagnostic stderr line OR potential witness match!
                print(f"  [SOLVER] {line}", flush=True)
                if "two-pair boundary" not in line:
                    with ALERT_FILE.open("a", encoding="utf-8") as af:
                        af.write(line + "\n")

    rc = proc.wait()
    print(f"\nDONE (rc={rc}): chunks={completed_this_run}, joins={total_joins:,}, ext={total_ext:,}, maxF={max_frame_seen}, elapsed={time.time()-t0:.1f}s", flush=True)
    if rc != 0:
        sys.exit(rc)


if __name__ == "__main__":
    main()
