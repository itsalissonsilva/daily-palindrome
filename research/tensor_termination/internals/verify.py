"""Read-only exact replay for this investigation."""

from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

root = Path(__file__).resolve().parent
for task in ["affine.py", "construct.py", "walks.py", "pairings.py", "thresholds.py", "magic/check.py",
             "square.py", "collatz/check.py", "reversal/check.py"]:
    script = root / task
    flags = ["--audit"] if task=="square.py" else []
    print("Checking", task, flush=True)
    subprocess.run([sys.executable,"-B",str(script),*flags],cwd=script.parent,check=True)
print("All internal dynamics checks passed")
