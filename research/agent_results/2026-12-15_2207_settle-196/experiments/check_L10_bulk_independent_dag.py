"""Extend the bulk-independent self-reproducing outer half-row DAG check to ALL 47 valid
cyclic schedules of period L = 10 in Base 10 (plus inspect the exact period-1..10 summary)!"""

from __future__ import annotations

import json
from pathlib import Path
import time

from base10_transducer_exhaustive_L10 import valid_cyclic_scheds
from base10_universal_self_reproducing_dag import analyze_bulk_independent_graph


def main() -> None:
    t0 = time.perf_counter()
    scheds10 = valid_cyclic_scheds(10)
    res10 = []
    cycs = []
    max_d = 0
    max_n = 0
    for sc in scheds10:
        r = analyze_bulk_independent_graph(10, sc, max_states=100000)
        res10.append(r)
        if r["has_cycle"]:
            cycs.append((sc, r["N"], r["cycle_nodes"]))
        elif r["max_depth"] is not None:
            max_d = max(max_d, r["max_depth"])
        max_n = max(max_n, r["N"])
    print(
        f"Base 10 L=10 ({len(scheds10)} valid scheds): ACYCLIC_DAG={len(scheds10)-len(cycs)}/{len(scheds10)} | "
        f"HAS_CYCLE={len(cycs)} {cycs} | max_N={max_n} | max_DAG_depth={max_d} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    prev = json.loads((ev_dir / "base10_bulk_independent_dag.json").read_text(encoding="utf-8"))
    prev["base10_L10"] = res10
    (ev_dir / "base10_bulk_independent_dag.json").write_text(json.dumps(prev, indent=2), encoding="utf-8")
    print("Updated evidence/base10_bulk_independent_dag.json.", flush=True)


if __name__ == "__main__":
    main()
