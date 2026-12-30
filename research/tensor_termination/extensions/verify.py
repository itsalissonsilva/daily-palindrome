"""Read-only replay of the four extensions and saved controlled-rule proofs."""
from pathlib import Path
import subprocess
import sys

from profinite.main import separated_words


ROOT = Path(__file__).resolve().parent


def block_tests():
    checked = 0
    for b in range(2, 17):
        d = 2
        while b**d <= 2048:
            minus = 2*d if b >= 3 and d % 2 == 0 else 2*d-1
            if (b, d) == (2, 2):
                minus = 2
            for eps, expected in ((1, 2*d), (-1, minus)):
                actual = separated_words(b, b**d+eps)[0]
                assert actual == expected, (b, d, eps, actual)
                checked += 1
            d += 1
    print("Verified", checked, "exact block lengths", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    block_tests()
    for name in ("control", "languages", "automatic", "profinite"):
        folder = ROOT/name
        subprocess.run([sys.executable, "-B", str(folder/"main.py"), "--check"],
                       cwd=folder, check=True)
        if name == "control":
            subprocess.run([sys.executable, "-B", str(folder/"check.py")],
                           cwd=folder, check=True)
            subprocess.run([sys.executable, "-B", str(folder/"actions.py")],
                           cwd=folder, check=True)
        print("Verified", name, flush=True)


if __name__ == "__main__":
    main()
