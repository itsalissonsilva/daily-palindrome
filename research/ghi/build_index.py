"""Build the offline proof index from the four Markdown tables."""

import argparse
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = ROOT / "index.html"
LINK = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
STATES = {
    "P1": "Start first", "P2": "Next investigations", "P3": "Longer routes",
    "Goal": "Open conclusion", "C": "Daily certificate", "K": "Root Lean build",
    "L": "Standalone Lean", "D": "Direct deduction", "W": "Working argument",
    "E": "Finite calculation", "R": "Reported result",
}


def need(ok, context):
    if not ok:
        raise ValueError(context)


def read_map():
    entries = {}
    sections = {}
    pages = {}
    for branch in "FGHI":
        page = ROOT / (branch + ".md")
        pages[page] = page.read_text(encoding="utf-8")
        group = ""
        for line in pages[page].splitlines():
            if line.startswith("## "):
                group = line[3:]
                sections[group] = []
            elif line.startswith('| <a id='):
                key, state, inputs, claim, sources = line[2:-2].split(" | ")
                name = key.split("</a>")[-1]
                need(name.startswith(branch) and name not in entries, key)
                need(key == f'<a id="{name.lower()}"></a>{name}', key)
                need(state in STATES and group, name)
                relation = LINK.sub(r"\1", inputs)
                paths = [] if relation == "·" else [r.split() for r in relation.split(" / ")]
                need(all(p and len(p) == len(set(p)) for p in paths), inputs)
                title, body = claim.removeprefix("**").split("**. ", 1)
                entries[name] = dict(id=name, state=state, paths=paths, title=title,
                                     body=body, sources=LINK.findall(sources), section=group,
                                     usedBy=[])
                need(entries[name]["sources"], name)
            elif group and line and not line.startswith("|"):
                sections[group].append(line)
    pages[ROOT / "README.md"] = (ROOT / "README.md").read_text(encoding="utf-8")
    for page, contents in pages.items():
        for label, url in LINK.findall(contents):
            if url.startswith("https://"):
                continue
            file, _, anchor = url.partition("#")
            source = (page.parent / file).resolve()
            need(source == TARGET or source.is_file(), f"Missing {url} in {page}")
            if anchor:
                need(f'id="{anchor}"' in pages[source], f"Missing anchor {url}")
                if label in entries:
                    need(label.lower() == anchor and file == label[0]+".md", url)
    for name, node in entries.items():
        for path in node["paths"]:
            for ref in path:
                need(ref in entries, f"Missing input {ref} for {name}")
                users = entries[ref]["usedBy"]
                if name not in users:
                    users.append(name)

    visited = set()

    def visit(name, stack):
        need(name not in stack, "Cycle " + " → ".join(stack + [name]))
        if name in visited:
            return
        for path in entries[name]["paths"]:
            for ref in path:
                visit(ref, stack + [name])
        visited.add(name)

    for name in entries:
        visit(name, [])
    return dict(entries=entries, states=STATES, notes=sections)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = read_map()
    template = (ROOT / "viewer.html.in").read_text(encoding="utf-8")
    need(template.count("@@MAP@@") == 1, "Missing data marker")
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    html = template.replace("@@MAP@@", payload)
    if args.check:
        need(TARGET.read_text(encoding="utf-8") == html, "Rebuild index.html")
    else:
        TARGET.write_text(html, encoding="utf-8", newline="\n")
    nodes = data["entries"]
    print(len(nodes), "entries", dict(Counter(k[0] for k in nodes)))
    print(dict(Counter(row["state"] for row in nodes.values())))
    print(sum(len(row["usedBy"]) for row in nodes.values()), "distinct dependencies")


if __name__ == "__main__":
    main()
