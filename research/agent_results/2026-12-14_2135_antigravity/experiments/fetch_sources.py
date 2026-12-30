"""Fetch external primary sources with SHA-256 verification for provenance."""
import hashlib
import json
import os
import urllib.request

OUT_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "evidence",
    "external",
)
os.makedirs(OUT_DIR, exist_ok=True)

URLS = {
    "P196_RESULTS.md": "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/RESULTS.md",
    "P196_OPEN_PROBLEMS.md": "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/OPEN_PROBLEMS.md",
    "Cycle112_k8.lean": "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/lean/P196/Agent117RemainingCycles/Cycle112_k8.lean",
    "prefix4_status.csv": "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/calculation/prefix4_status.csv",
    "Ando_paper.tex": "https://raw.githubusercontent.com/nkc-daiki/196-carry-asymmetry/main/paper.tex",
    "p196_commit.json": "https://api.github.com/repos/taco-jpg/p196-algorithm/commits/main",
    "ando_commit.json": "https://api.github.com/repos/nkc-daiki/196-carry-asymmetry/commits/main",
    "p196_cycles_dir.json": "https://api.github.com/repos/taco-jpg/p196-algorithm/contents/lean/P196/Agent117RemainingCycles",
    "p196_lean_dir.json": "https://api.github.com/repos/taco-jpg/p196-algorithm/contents/lean/P196",
}

manifest = {}
for name, url in URLS.items():
    req = urllib.request.Request(url, headers={"User-Agent": "palindrome-continuum-research"})
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            data = resp.read()
        path = os.path.join(OUT_DIR, name)
        with open(path, "wb") as f:
            f.write(data)
        sha = hashlib.sha256(data).hexdigest()
        manifest[name] = {"url": url, "bytes": len(data), "sha256": sha, "status": "ok"}
        print(f"OK  {name:24s} {len(data):8d} bytes  sha256={sha[:16]}...")
    except Exception as e:
        manifest[name] = {"url": url, "error": str(e), "status": "error"}
        print(f"ERR {name:24s} {e}")

with open(os.path.join(OUT_DIR, "manifest.json"), "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2)
