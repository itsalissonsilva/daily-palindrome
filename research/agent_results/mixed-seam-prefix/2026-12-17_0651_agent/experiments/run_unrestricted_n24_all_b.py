"""25% Compute Allocation — Unrestricted Exact Physical Phase-0 w5_I0 n = 24 Sweep
Across ALL Positive Clocks b >= 1 (ALL 8,193 Suffix Endings)!

Invokes the verified pre-built native Rust solver .tmp/multi_sweep.exe READ-ONLY
with cwd = .tmp/long_clock (exact periodic U_p suffix layers covering EVERY positive
clock b >= 1). Supports explicit chunk range [start_chunk, end_chunk) via CLI args
so multiple workers can partition 0..8193 cleanly with zero overlap!

Usage:
  python -B run_unrestricted_n24_all_b.py [start_ending] [stop_ending] [out_jsonl_name]
Defaults: start=0, stop=8193, out=unrestricted_n24_all_b.jsonl
"""
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
LONG_CLOCK_DIR = ROOT / ".tmp" / "long_clock"
EXE = ROOT / ".tmp" / "multi_sweep.exe"


def load_done_intervals(out_jsonl):
    done = set()
    if out_jsonl.exists():
        for line in out_jsonl.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or not line.startswith("{"):
                continue
            try:
                rec = json.loads(line)
                if rec.get("n") == 24 and rec.get("fast") is True and rec.get("wave") is False:
                    done.add((rec["start"], rec["stop"]))
            except json.JSONDecodeError:
                pass
    return done


def main():
    start_e = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    stop_e = int(sys.argv[2]) if len(sys.argv) > 2 else 8193
    out_name = sys.argv[3] if len(sys.argv) > 3 else "unrestricted_n24_all_b.jsonl"
    chunk = int(sys.argv[4]) if len(sys.argv) > 4 else 32

    out_jsonl = EV / out_name
    alert_file = EV / f"ALERT_N24_ALL_B_{start_e}_{stop_e}.txt"

    assert EXE.exists(), f"Missing {EXE}"
    assert (LONG_CLOCK_DIR / ".tmp" / "multi_input.bin").exists(), "Missing long_clock multi_input.bin"

    done = load_done_intervals(out_jsonl)
    intervals = []
    for lo in range(start_e, stop_e, chunk):
        hi = min(lo + chunk, stop_e)
        if (lo, hi) not in done:
            intervals.append((lo, hi))

    total_chunks = len(done) + len(intervals)
    print(f"=== UNRESTRICTED n=24 ALL b>=1 [{start_e}..{stop_e}) chunk={chunk} -> {out_name} ===", flush=True)
    print(f"Already completed chunks: {len(done)}, Remaining chunks: {len(intervals)}", flush=True)
    if not intervals:
        print("RANGE ALREADY COMPLETE!", flush=True)
        return

    args = [str(EXE)] + [f"f24:{lo}:{hi}" for lo, hi in intervals]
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

    with out_jsonl.open("a", encoding="utf-8") as fout:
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
                        f"  [{len(done) + completed_this_run:3d}/{total_chunks}] f24:{rec['start']:4d}:{rec['stop']:4d} "
                        f"joins={rec['joins']:10d} ext={rec['extensions']:10d} maxF={last_nz:2d} sec={rec['seconds']:6.2f}s (cum={el:.1f}s)",
                        flush=True,
                    )
                    if len(hist) > 24 and hist[24] > 0:
                        msg = f"!!! FRAME 24 SURVIVOR AT n=24 ALL b>=1: {line}\n"
                        print(msg, flush=True)
                        with alert_file.open("a", encoding="utf-8") as af:
                            af.write(msg)
                except Exception as e:
                    print(f"  [PARSE WARN] {e}: {line}", flush=True)
            else:
                print(f"  [SOLVER] {line}", flush=True)
                if "two-pair boundary" not in line:
                    with alert_file.open("a", encoding="utf-8") as af:
                        af.write(line + "\n")

    rc = proc.wait()
    print(f"\nDONE (rc={rc}): chunks={completed_this_run}, joins={total_joins:,}, ext={total_ext:,}, maxF={max_frame_seen}, elapsed={time.time()-t0:.1f}s", flush=True)
    if rc != 0:
        sys.exit(rc)


if __name__ == "__main__":
    main()
