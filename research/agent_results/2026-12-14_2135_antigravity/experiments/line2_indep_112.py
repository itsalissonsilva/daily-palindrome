"""Independent from-scratch reconstruction of P196 Cycle112_k8.lean and ninth-column test.
Written strictly BEFORE reading local research/prefix_evidence.json or prefix_replay.py.
"""
import hashlib
import json
import os
import re

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CYCLE_FILE = os.path.join(RUN_DIR, "evidence", "external", "Cycle112_k8.lean")


def unpack(k: int, code: int) -> tuple[list[int], int]:
    carry_bit = code & 1
    val = code >> 1
    row = []
    for _ in range(k):
        row.append(val % 19)
        val //= 19
    assert val == 0, f"leftover val={val} for code={code}"
    return row, carry_bit


def forward_step(w: list[int], u: int) -> tuple[list[int], int, int, int]:
    """Given outer k pair sums w = [p_0, ..., p_{k-1}] and high incoming carry u = c_{L-k},
    return (next_w, low_out_carry a = c_k, overflow g = c_L, shifted_high_digit y_{L-k}).
    """
    k = len(w)
    # Low scan: i = 0 .. k-1
    c = 0
    y_lo = []
    for i in range(k):
        s = w[i] + c
        y_lo.append(s % 10)
        c = s // 10
    a = c

    # High scan: columns L-k .. L-1 have pair sums w[k-1], w[k-2], ..., w[0]
    h = u
    y_hi = [0] * k  # y_hi[i] = digit y_{L-1-i}
    for j in range(k):
        i = k - 1 - j
        s = w[i] + h
        y_hi[i] = s % 10
        h = s // 10
    g = h
    shifted_high = y_hi[k - 1]  # y_{L-k}

    if g == 0:
        next_w = [y_lo[i] + y_hi[i] for i in range(k)]
    else:
        next_w = [y_lo[0] + 1] + [y_lo[i] + y_hi[i - 1] for i in range(1, k)]
    return next_w, a, g, shifted_high


def ninth_col_transitions(w: list[int], t: list[int]):
    """Allow EVERY u in {0,1} with forward_step(w, u)[0] == t and EVERY compatible v in {0,1}."""
    edges = []
    for u in (0, 1):
        nw, a, g, sh = forward_step(w, u)
        if nw == t:
            edges.append((u, a, g, sh))
    trans = {q: set() for q in range(19)}
    for u, a, g, sh in edges:
        for q in range(19):
            for v in (0, 1):
                if (q + v) // 10 == u:
                    y_k = (q + a) % 10
                    if g == 0:
                        q_next = y_k + (q + v) % 10
                    else:
                        q_next = y_k + sh
                    trans[q].add(q_next)
    return edges, trans


def test_fragment_forward(fwd_rows: list[list[int]]):
    """Propagate allowed q_0 in 0..18 forward through fwd_rows and also compute backward survival."""
    # Forward reachability from all q in 0..18
    step_info = []
    cur = set(range(19))
    for idx in range(len(fwd_rows) - 1):
        w, t = fwd_rows[idx], fwd_rows[idx + 1]
        edges, trans = ninth_col_transitions(w, t)
        nxt = set()
        for q in cur:
            nxt.update(trans[q])
        step_info.append({
            "step": idx,
            "from": w,
            "to": t,
            "compatible_u_a_g_sh": edges,
            "alive_before": sorted(cur),
            "alive_after": sorted(nxt),
        })
        cur = nxt
    # Backward survival (set of q at start that can survive all steps)
    surv = set(range(19))
    for idx in range(len(fwd_rows) - 2, -1, -1):
        w, t = fwd_rows[idx], fwd_rows[idx + 1]
        _, trans = ninth_col_transitions(w, t)
        surv = {q for q in range(19) if any(q2 in surv for q2 in trans[q])}
    return sorted(surv), step_info


def main():
    raw = open(CYCLE_FILE, "rb").read()
    sha256 = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")
    print(f"Cycle112_k8.lean SHA-256: {sha256}")

    def parse_list(name: str) -> list[int]:
        m = re.search(rf"def\s+{name}\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", text)
        assert m, f"missing {name}"
        return [int(x.strip()) for x in m.group(1).split(",") if x.strip()]

    p0 = parse_list("p0")
    z = parse_list("z")
    entry_data = parse_list("entryData")
    cycle_data = parse_list("cycleData")
    print(f"p0 = {p0}")
    print(f"z  = {z}")
    print(f"entryData len = {len(entry_data)}, cycleData len = {len(cycle_data)}")

    entry_pairs = [unpack(8, c) for c in entry_data]
    cycle_pairs = [unpack(8, c) for c in cycle_data]

    # Backward sequence: entry_seq[0] = p0, entry_seq[i+1] = entry_pairs[i][0]
    # Note: walkOK checks each backward step (cur -> pred) means forward_step(pred, bit) == cur!
    entry_seq = [p0] + [r for r, _ in entry_pairs]
    assert entry_seq[-1] == z, "entry does not end at z"
    for i, (pred, bit) in enumerate(entry_pairs):
        cur = entry_seq[i]
        nw, a, g, sh = forward_step(pred, bit)
        assert nw == cur, f"Entry edge {i} failed: pred={pred}, bit={bit}, got={nw}, expected={cur}"
    print(f"Verified all {len(entry_pairs)} backward entry edges in forward direction.")

    cycle_seq = [z] + [r for r, _ in cycle_pairs]
    assert cycle_seq[-1] == z, "cycle does not close at z"
    for i, (pred, bit) in enumerate(cycle_pairs):
        cur = cycle_seq[i]
        nw, a, g, sh = forward_step(pred, bit)
        assert nw == cur, f"Cycle edge {i} failed: pred={pred}, bit={bit}, got={nw}, expected={cur}"
    print(f"Verified all {len(cycle_pairs)} backward cycle edges in forward direction.")

    # Test entry edges 24..26 (0-based backward offsets: edges 24, 25, 26 connect
    # entry_seq[24] <- entry_seq[25] <- entry_seq[26] <- entry_seq[27])
    # Forward order: entry_seq[27] -> entry_seq[26] -> entry_seq[25] -> entry_seq[24]
    print("\n--- ENTRY EDGES 24..26 (backward offsets 24, 25, 26 -> 4 rows in forward order) ---")
    entry_frag_fwd = [entry_seq[27], entry_seq[26], entry_seq[25], entry_seq[24]]
    surv_e, info_e = test_fragment_forward(entry_frag_fwd)
    print("Forward rows:", entry_frag_fwd)
    print("Packed bits on backward edges 26,25,24:", [entry_pairs[26][1], entry_pairs[25][1], entry_pairs[24][1]])
    for st in info_e:
        print(f"  step {st['step']}: u,a,g,sh={st['compatible_u_a_g_sh']} | alive {len(st['alive_before'])} -> {len(st['alive_after'])} ({st['alive_after']})")
    print("Surviving q_0 for entry edges 24..26:", surv_e)

    # Also find minimal failing entry fragments across ALL 2980 entry edges
    min_entry_fails = []
    for start in range(len(entry_pairs)):
        for length in range(1, 10):
            if start + length > len(entry_pairs):
                break
            frag = [entry_seq[start + length - j] for j in range(length + 1)]
            sv, _ = test_fragment_forward(frag)
            if not sv:
                min_entry_fails.append((start, length))
                break
    print(f"First 10 failing entry fragments (offset, edge_count): {min_entry_fails[:10]}")
    print(f"Total entry offsets with a failing fragment of len<=9: {len(min_entry_fails)}")

    # Test cycle edges 3..8 modulo 8 (6 edges: offsets 3,4,5,6,7,0 in backward cycle)
    # Backward edge i connects cycle_seq[i] <- cycle_seq[i+1] (mod 8: nodes at indices 3,4,5,6,7,0,1)
    # Wait: edge 3 is c[3] <- c[4], edge 4 is c[4] <- c[5], ..., edge 7 is c[7] <- c[0], edge 8 (=0) is c[0] <- c[1]
    # Forward order: c[1] -> c[0] -> c[7] -> c[6] -> c[5] -> c[4] -> c[3]
    print("\n--- CYCLE EDGES 3..8 MOD 8 (6 edges -> 7 rows in forward order) ---")
    cyc_nodes = cycle_seq[:-1]  # 8 distinct nodes c[0]..c[7], c[0] = z
    for idx, row in enumerate(cyc_nodes):
        print(f"  cyc[{idx}] = {row} (packed bit into cyc[{idx}] from cyc[{(idx+1)%8}] is {cycle_pairs[idx][1]})")

    cyc_frag_fwd = [cyc_nodes[(3 + 6 - j) % 8] for j in range(7)]
    surv_c, info_c = test_fragment_forward(cyc_frag_fwd)
    print("Forward rows (edges 3..8 mod 8):", cyc_frag_fwd)
    for st in info_c:
        print(f"  step {st['step']}: u,a,g,sh={st['compatible_u_a_g_sh']} | alive {len(st['alive_before'])} -> {len(st['alive_after'])} ({st['alive_after']})")
    print("Surviving q_0 for cycle edges 3..8 mod 8:", surv_c)

    # Check ALL starting offsets in the 8-cycle for minimal contradiction length
    print("\nMinimal contradiction length from every cycle offset 0..7:")
    for off in range(8):
        for length in range(1, 17):
            frag = [cyc_nodes[(off + length - j) % 8] for j in range(length + 1)]
            sv, _ = test_fragment_forward(frag)
            if not sv:
                print(f"  offset {off}: fails at {length} edges (forward start cyc[{(off+length)%8}] -> end cyc[{off}])")
                break
        else:
            print(f"  offset {off}: SURVIVES 16 edges!")

    out = {
        "source_file": "Cycle112_k8.lean",
        "source_sha256": sha256,
        "p0": p0,
        "z": z,
        "entry_edge_count": len(entry_pairs),
        "cycle_edge_count": len(cycle_pairs),
        "entry_24_26_forward_rows": entry_frag_fwd,
        "entry_24_26_surviving_q": surv_e,
        "entry_24_26_steps": info_e,
        "cycle_3_8_forward_rows": cyc_frag_fwd,
        "cycle_3_8_surviving_q": surv_c,
        "cycle_3_8_steps": info_c,
    }
    ev_path = os.path.join(RUN_DIR, "evidence", "indep_112_reconstruction.json")
    with open(ev_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved independent reconstruction evidence to {ev_path}")


if __name__ == "__main__":
    main()
