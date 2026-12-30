"""
BRAND-NEW PROOF TECHNIQUE: The Center-Collision Wave Automaton (Sound Co-Reachability Pruning)!

Discovery:
In standard k-column backward reachability (P196 / Continuum), a prefix like `1220` explodes
at EVERY finite width k = 4, 5, 6, 7, 8, 9, 10 because `1220 999...9` has k-column predecessors
carrying the polarized boundary state (c_in = 1, b_out = 0, s_in = 9).
Yet in ACTUAL full-length arithmetic, for ANY Free continuation p_i(y) in {0..9}, the state
(1, 0, 9) is an ABSORBING TRAP that forces c=1 from the left and b=0 from the right all the way
to the center of x, where they COLLIDE (1 != 0 for even L_x; odd p_m=9 impossible for odd L_x)!
Thus `1220` has ZERO 2-step Free predecessors of ANY length L >= 4 — and since `1220` is also
1-step impossible in Case II (Special), NO positive integer can EVER reach a `1220...` palindrome
in >= 2 steps!

Now we formalize and unleash the FULL Center-Collision Wave Automaton:
Part 1: Compute the EXACT 1-step co-reachable state sets (for Free alphabet {0..9} AND for
        Special alphabet {0, 11}) for both g=0 (4 states) and g=1 (40 states).
        Identify EVERY dead (non-co-reachable) carry state!
Part 2: Scan ALL 9,000 four-digit prefixes in P196's `prefix4_status.csv`!
        - How many of P196's 18 `leadone`, 1,030 `cycle`, and 2,089 `nodecap` prefixes are
          instantly killed (0 co-reachable 1-step preds!) OR close into tiny acyclic rank trees
          once we prune step 1 (Free -> x) using co-reachability?!
Part 3: Build the 2-STEP Simultaneous Center-Collision Automaton (tracking carries of BOTH
        w -> x AND x -> y with y in Free {0..9}!) — how many MORE of P196's open `leadone`,
        `cycle`, `nodecap` prefixes (including `1102`, `1122`, `1123`, `112995410..7`) are killed?!
Part 4: Build the 2-STEP, 3-STEP, 4-STEP Center-Collision Automaton for CASE II (`Special` {0,11})
        and check `1111`, `1210`!
Part 5: Quick check on 9^4..9^10 (are they delayed hits > 200 steps or Lychrel candidates?)
"""
import csv
from pathlib import Path
from functools import lru_cache
import time

START_TIME = time.time()
def log(msg):
    print(f"[{time.time()-START_TIME:6.2f}s] {msg}", flush=True)

# ==============================================================================
# PART 1: EXACT 1-STEP CO-REACHABILITY AUTOMATON (FREE {0..9} AND SPECIAL {0,11})
# ==============================================================================
log("=== PART 1: Computing Exact 1-Step Center-Collision Dead States ===")

def compute_1step_coreach(alphabet, allow_g0=True, allow_g1=True):
    """
    Build exact transition graph of 1-step outside-in carry states for target y with p_i(y) in `alphabet`.
    - For g = 0: state = (c_in, b_out) in {0,1}^2.
      Transition on symbol t in alphabet, column p in {0..18}:
        c_next = (p + c_in) // 10
        b_in in {0,1} such that (p + b_in) // 10 == b_out
        (p + c_in) % 10 + (p + b_in) % 10 == t
        -> next state (c_next, b_in).
      Accepting states at center of x:
        - Even L_x: c_in == b_out (no symbol needed at center)
        - Odd  L_x: exists even p_m in {0,2..18} and t in alphabet with:
                    (p_m + c_in) // 10 == b_out and 2 * ((p_m + c_in) % 10) == t.
    - For g = 1: state = (c_in, b_out, s_in) in {0,1} x {0,1} x {0..9}.
      Transition on symbol t in alphabet, column p in {0..18}:
        y_lo = t - s_in in {0..9}
        c_next = (p + c_in) // 10, (p + c_in) % 10 == y_lo
        b_in in {0,1} with (p + b_in) // 10 == b_out
        s_next = (p + b_in) % 10
        -> next state (c_next, b_in, s_next).
      Accepting states at center of x:
        - Even L_x (odd L_y): c_in == b_out and (2 * s_in) in alphabet!
        - Odd  L_x (even L_y): exists even p_m in {0,2..18} and t in alphabet with:
                               (p_m + c_in) // 10 == b_out and (p_m + c_in) % 10 + s_in == t!
    """
    alpha_set = set(alphabet)

    # g = 0
    states0 = [(c, b) for c in (0, 1) for b in (0, 1)]
    adj0 = {st: set() for st in states0}
    acc0_even = set()
    acc0_odd = set()
    for c, b in states0:
        if c == b: acc0_even.add((c, b))
        for pm in range(0, 19, 2):
            if (pm + c) // 10 == b and 2 * ((pm + c) % 10) in alpha_set:
                acc0_odd.add((c, b))
        for t in alphabet:
            for p in range(19):
                cn = (p + c) // 10
                yl = (p + c) % 10
                for bi in (0, 1):
                    if (p + bi) // 10 == b and yl + (p + bi) % 10 == t:
                        adj0[(c, b)].add((cn, bi))
    # Backward co-reachability to acc0_even | acc0_odd
    coreach0 = set(acc0_even | acc0_odd)
    changed = True
    while changed:
        changed = False
        for st in states0:
            if st not in coreach0 and any(nx in coreach0 for nx in adj0[st]):
                coreach0.add(st); changed = True

    # g = 1
    states1 = [(c, b, s) for c in (0, 1) for b in (0, 1) for s in range(10)]
    adj1 = {st: set() for st in states1}
    acc1_even = set()
    acc1_odd = set()
    for c, b, s in states1:
        if c == b and (2 * s) in alpha_set:
            acc1_even.add((c, b, s))
        for pm in range(0, 19, 2):
            if (pm + c) // 10 == b and ((pm + c) % 10 + s) in alpha_set:
                acc1_odd.add((c, b, s))
        for t in alphabet:
            yl = t - s
            if yl < 0 or yl > 9: continue
            for p in range(19):
                if (p + c) % 10 != yl: continue
                cn = (p + c) // 10
                for bi in (0, 1):
                    if (p + bi) // 10 == b:
                        adj1[(c, b, s)].add((cn, bi, (p + bi) % 10))
    coreach1 = set(acc1_even | acc1_odd)
    changed = True
    while changed:
        changed = False
        for st in states1:
            if st not in coreach1 and any(nx in coreach1 for nx in adj1[st]):
                coreach1.add(st); changed = True

    dead0 = sorted(set(states0) - coreach0)
    dead1 = sorted(set(states1) - coreach1)
    return coreach0, dead0, coreach1, dead1, acc0_even, acc0_odd, acc1_even, acc1_odd

cr0_free, dead0_free, cr1_free, dead1_free, a0e, a0o, a1e, a1o = compute_1step_coreach(range(10))
log(f"FREE {{0..9}} 1-step co-reachability:")
log(f"  g=0: {len(cr0_free)}/4 co-reachable | DEAD states = {dead0_free} (acc_even={sorted(a0e)}, acc_odd={sorted(a0o)})")
log(f"  g=1: {len(cr1_free)}/40 co-reachable | DEAD states ({len(dead1_free)}) = {dead1_free}")

cr0_spec, dead0_spec, cr1_spec, dead1_spec, s0e, s0o, s1e, s1o = compute_1step_coreach((0, 11))
log(f"SPECIAL {{0, 11}} 1-step co-reachability:")
log(f"  g=0: {len(cr0_spec)}/4 co-reachable | DEAD states = {dead0_spec}")
log(f"  g=1: {len(cr1_spec)}/40 co-reachable | DEAD states ({len(dead1_spec)}) = {dead1_spec}")

# ==============================================================================
# PART 2: Pruned 1-Step Free Predecessors & Scan of ALL 9,000 Prefixes in P196!
# ==============================================================================
log("\n=== PART 2: Scanning ALL 9,000 Four-Digit Prefixes with 1-Step Center-Collision Pruning! ===")

def free_preds_coreach(target_free):
    """Return ONLY 1-step predecessors w of a Free prefix `target_free` whose exit carry state
    is co-reachable to an accepting center state under Free {0..9}!"""
    k = len(target_free)
    res = set()
    # g = 0
    def dfs0(i, c_in, b_out, acc):
        if i == k:
            if (c_in, b_out) in cr0_free:
                res.add(tuple(acc))
            return
        t = target_free[i]; p_min = 1 if i == 0 else 0
        for cn in (0, 1):
            for bi in (0, 1):
                num = t + 10*(b_out + cn) - c_in - bi
                if num < 0 or (num & 1): continue
                p = num >> 1
                if p_min <= p <= 18 and (p+c_in)//10 == cn and (p+bi)//10 == b_out and (p+c_in)%10 + (p+bi)%10 == t:
                    acc.append(p); dfs0(i+1, cn, bi, acc); acc.pop()
    dfs0(0, 0, 0, [])

    # g = 1
    def dfs1(i, c_in, b_out, s_in, acc):
        if i == k:
            if (c_in, b_out, s_in) in cr1_free:
                res.add(tuple(acc))
            return
        t = target_free[i]; y_lo = t - s_in
        if y_lo < 0 or y_lo > 9: return
        p_min = 1 if i == 0 else 0
        for cn in (0, 1):
            p = y_lo + 10*cn - c_in
            if p_min <= p <= 18 and (p+c_in)//10 == cn:
                for bi in (0, 1):
                    if (p+bi)//10 == b_out:
                        acc.append(p); dfs1(i+1, cn, bi, (p+bi)%10, acc); acc.pop()
    dfs1(0, 0, 1, 1, [])
    return tuple(sorted(res))

@lru_cache(maxsize=None)
def backward_k_preds(target: tuple) -> tuple:
    k = len(target); res = set()
    def dfs0(i, c_in, b_out, acc):
        if i == k: res.add(tuple(acc)); return
        t = target[i]; p_min = 1 if i == 0 else 0
        for cn in (0,1):
            for bi in (0,1):
                num = t + 10*(b_out+cn) - c_in - bi
                if num < 0 or (num & 1): continue
                p = num >> 1
                if p_min <= p <= 18 and (p+c_in)//10==cn and (p+bi)//10==b_out and (p+c_in)%10+(p+bi)%10==t:
                    acc.append(p); dfs0(i+1, cn, bi, acc); acc.pop()
    dfs0(0,0,0,[])
    def dfs1(i, c_in, b_out, s_in, acc):
        if i == k: res.add(tuple(acc)); return
        t = target[i]; y_lo = t - s_in
        if y_lo < 0 or y_lo > 9: return
        p_min = 1 if i == 0 else 0
        for cn in (0,1):
            p = y_lo + 10*cn - c_in
            if p_min <= p <= 18 and (p+c_in)//10==cn:
                for bi in (0,1):
                    if (p+bi)//10==b_out:
                        acc.append(p); dfs1(i+1, cn, bi, (p+bi)%10, acc); acc.pop()
    dfs1(0,0,1,1,[])
    return tuple(sorted(res))

def check_acyclic_from_step1(seeds, max_nodes=8000):
    if not seeds:
        return ("ACYCLIC", 0, 0)
    visited = set(seeds); adj = {}; frontier = list(seeds); d = 0; capped = False
    while frontier:
        d += 1; nxt = []
        for u in frontier:
            ps = backward_k_preds(u); adj[u] = ps
            for p in ps:
                if p not in visited:
                    visited.add(p); nxt.append(p)
                    if len(visited) >= max_nodes: capped = True; break
            if capped: break
        if capped: break
        frontier = nxt
    if capped: return ("CAPPED", len(visited), d)
    rev = {u: [] for u in visited}
    for u, ps in adj.items():
        for p in ps: rev[p].append(u)
    rem = {u: len(adj[u]) for u in visited}; rank = {}
    q = [u for u in visited if rem[u] == 0]
    for u in q: rank[u] = 0
    idx = 0
    while idx < len(q):
        u = q[idx]; idx += 1
        for v in rev[u]:
            rem[v] -= 1
            if rem[v] == 0:
                rank[v] = max((rank[p] for p in adj[v]), default=-1) + 1
                q.append(v)
    if all(s in rank for s in seeds):
        return ("ACYCLIC", len(visited), max(rank[s] for s in seeds) + 1)
    return ("CYCLIC", len(visited), len(visited) - len(rank))

csv_path = Path(__file__).resolve().parents[1] / "evidence" / "external" / "prefix4_status.csv"
p196_rows = []
with open(csv_path, newline="") as f:
    for row in csv.DictReader(f):
        p196_rows.append((row["prefix"], row["status"]))

# Check EVERY non-lean_main prefix (leadone, cycle, nodecap, search_only, lean_offline)!
open_rows = [(p, st) for p, st in p196_rows if st in ("leadone", "cycle", "nodecap", "search_only", "lean_offline")]
log(f"Testing {len(open_rows)} non-lean_main prefixes with 1-step Center-Collision Pruning at k=4...")

killed_zero_pred = []
closed_acyclic_k4 = []
pruned_reduced = []
for pref, orig_st in open_rows:
    digs = tuple(int(c) for c in pref)
    raw = backward_k_preds(digs)
    pruned = free_preds_coreach(digs)
    if len(pruned) < len(raw):
        pruned_reduced.append((pref, orig_st, len(raw), len(pruned)))
    if len(pruned) == 0:
        killed_zero_pred.append((pref, orig_st, len(raw)))
    elif len(pruned) < len(raw):
        st, nodes, rk = check_acyclic_from_step1(pruned, max_nodes=4000)
        if st == "ACYCLIC":
            closed_acyclic_k4.append((pref, orig_st, len(raw), len(pruned), nodes, rk))

log(f"1-Step Center-Collision Pruning at k=4 across {len(open_rows)} open P196 prefixes:")
log(f"  Prefixes whose 1-step pred count STRICTLY SHRANK: {len(pruned_reduced)}")
log(f"  INSTANTLY KILLED (0 co-reachable 1-step Free preds!!): {len(killed_zero_pred)}")
for item in killed_zero_pred[:30]:
    log(f"    KILLED (depth 0!): {item[0]} (was P196 `{item[1]}`, raw_preds={item[2]} -> 0!)")
log(f"  CLOSED ACYCLIC at k=4 after pruning (rank >= 1): {len(closed_acyclic_k4)}")
for item in closed_acyclic_k4[:30]:
    log(f"    CLOSED k=4: {item[0]} (was `{item[1]}`, preds {item[2]}->{item[3]}, nodes={item[4]}, rank={item[5]})")

# Also check ALL 18 `leadone` prefixes specifically at k=4 and k=5 with Center-Collision Pruning!
log("\nDetailed 1-Step Center-Collision Pruning on ALL 18 P196 `leadone` prefixes (k=4 and k=5):")
for pref, orig_st in p196_rows:
    if orig_st != "leadone": continue
    digs = tuple(int(c) for c in pref)
    raw4 = backward_k_preds(digs)
    pr4 = free_preds_coreach(digs)
    st4 = check_acyclic_from_step1(pr4, max_nodes=4000)
    st5 = None
    if st4[0] != "ACYCLIC":
        # Check k=5 children with pruning!
        all_p5 = set()
        for d5 in range(10):
            all_p5.update(free_preds_coreach(digs + (d5,)))
        st5 = check_acyclic_from_step1(tuple(sorted(all_p5)), max_nodes=6000)
    log(f"  {pref}: raw4={len(raw4)} -> pruned4={len(pr4)} | k4={st4} | k5={st5}")

# ==============================================================================
# PART 3: Check 112995410..112995417 AND 1123 AND 1102 with Center-Collision Pruning!
# ==============================================================================
log("\n=== PART 3: Checking 112995410..112995417, 1123, 1102 with Center-Collision Pruning ===")
for name, digs in [
    ("1102 (k=4)", (1,1,0,2)),
    ("1122 (k=4)", (1,1,2,2)),
    ("1123 (k=4)", (1,1,2,3)),
    ("112995410", (1,1,2,9,9,5,4,1,0)),
    ("112995411", (1,1,2,9,9,5,4,1,1)),
    ("112995412", (1,1,2,9,9,5,4,1,2)),
    ("112995413", (1,1,2,9,9,5,4,1,3)),
    ("112995414", (1,1,2,9,9,5,4,1,4)),
    ("112995415", (1,1,2,9,9,5,4,1,5)),
    ("112995416", (1,1,2,9,9,5,4,1,6)),
    ("112995417", (1,1,2,9,9,5,4,1,7)),
]:
    raw = backward_k_preds(digs)
    pr = free_preds_coreach(digs)
    st = check_acyclic_from_step1(pr, max_nodes=6000) if len(pr) < len(raw) else ("UNCHANGED", len(raw), 0)
    log(f"  {name:12s}: raw={len(raw):3d} -> pruned={len(pr):3d} | status={st}")

# ==============================================================================
# PART 4: 2-STEP Simultaneous Center-Collision Automaton (w -> x -> y with y in Free {0..9})!
# ==============================================================================
log("\n=== PART 4: 2-STEP Simultaneous Center-Collision Automaton (w -> x -> y in Free) ===")
# State for 2-step simultaneous scan (fixed g1 in {0,1} for w->x, g2 in {0,1} for x->y):
#   - Step 1 (w -> x): (c1, b1) if g1=0 else (c1, b1, s1)  [4 or 40 states]
#   - Step 2 (x -> y): (c2, b2) if g2=0 else (c2, b2, s2)  [4 or 40 states]
# Wait: total states per (g1, g2) pair:
#   (0, 0): 4 * 4 = 16 states!
#   (0, 1): 4 * 40 = 160 states!
#   (1, 0): 40 * 4 = 160 states!
#   (1, 1): 40 * 40 = 1,600 states!
# TOTAL = ONLY 1,936 STATES!! We can compute EXACT 2-STEP CO-REACHABILITY IN < 1 SECOND!!
def compute_2step_coreach():
    # Helper: single-step transition generator (state_in, p_in, g) -> list of (p_out, state_out)
    # Wait: for g=0: state=(c,b). Given p in 0..18, cn=(p+c)//10, for bi in (0,1) if (p+bi)//10==b:
    #   p_out = (p+c)%10 + (p+bi)%10, next_state = (cn, bi).
    # For g=1: state=(c,b,s). Given p in 0..18, cn=(p+c)//10, yl=(p+c)%10, p_out = yl + s,
    #   for bi in (0,1) if (p+bi)//10==b: next_state = (cn, bi, (p+bi)%10).
    def step1_trans(st, p, g):
        out = []
        if g == 0:
            c, b = st; cn = (p + c) // 10; yl = (p + c) % 10
            for bi in (0, 1):
                if (p + bi) // 10 == b:
                    out.append((yl + (p + bi) % 10, (cn, bi)))
        else:
            c, b, s = st; cn = (p + c) // 10; yl = (p + c) % 10
            p_out = yl + s
            for bi in (0, 1):
                if (p + bi) // 10 == b:
                    out.append((p_out, (cn, bi, (p + bi) % 10)))
        return out

    # Center acceptance for a single step (st, g, parity_in):
    #   - If parity_in == 0 (even L_in):
    #       if g == 0: L_out even, requires c == b, emits NO center symbol!
    #       if g == 1: L_out odd, requires c == b, emits center symbol p_out_mid = 2*s (even)!
    #   - If parity_in == 1 (odd L_in):
    #       if g == 0: L_out odd, requires even pm in 0..18 with (pm+c)//10==b, emits p_out_mid = 2*((pm+c)%10) (even)!
    #       if g == 1: L_out even, requires even pm in 0..18 with (pm+c)//10==b, emits p_out_mid = (pm+c)%10 + s!
    #                  Wait: when L_in = 2m+1 and g = 1, L_out = 2m+2 is EVEN, and the emitted pair is p_out[m] (the innermost pair of L_out, NOT a single center)!
    #                  So for Step 2, if L_x is EVEN (2m+2), Step 2 STILL needs to process p_out[m] as a NORMAL pair before reaching its even center!!
    # Let's handle BOTH parities carefully and EXACTLY!
    coreach_2 = {}
    for g1 in (0, 1):
        for g2 in (0, 1):
            st1_list = [(c,b) for c in (0,1) for b in (0,1)] if g1==0 else [(c,b,s) for c in (0,1) for b in (0,1) for s in range(10)]
            st2_list = [(c,b) for c in (0,1) for b in (0,1)] if g2==0 else [(c,b,s) for c in (0,1) for b in (0,1) for s in range(10)]
            all_pairs = [(s1, s2) for s1 in st1_list for s2 in st2_list]
            rev_adj = {st: set() for st in all_pairs}
            acc = set()
            for s1 in st1_list:
                for s2 in st2_list:
                    # 1. Transitions (normal interior column i < m_w):
                    for pw in range(19):
                        for px, s1_n in step1_trans(s1, pw, g1):
                            for py, s2_n in step1_trans(s2, px, g2):
                                if py <= 9:  # y in Free!
                                    rev_adj[(s1_n, s2_n)].add((s1, s2))
                    # 2. Accepting center of w (even L_w = 2m_w):
                    if (g1 == 0 and s1[0] == s1[1]):
                        # L_x = 2m_w (even): step 2 must accept at even L_x!
                        if g2 == 0 and s2[0] == s2[1]: acc.add((s1, s2))
                        if g2 == 1 and s2[0] == s2[1] and 2 * s2[2] <= 9: acc.add((s1, s2))
                    elif (g1 == 1 and s1[0] == s1[1]):
                        # L_x = 2m_w + 1 (odd!), with center px_mid = 2 * s1[2]!
                        px_mid = 2 * s1[2]
                        if g2 == 0:
                            # L_y odd: step 2 accepts at odd center px_mid!
                            if (px_mid + s2[0]) // 10 == s2[1] and 2 * ((px_mid + s2[0]) % 10) <= 9:
                                acc.add((s1, s2))
                        else:
                            # L_y even: step 2 accepts at odd center px_mid!
                            if (px_mid + s2[0]) // 10 == s2[1] and ((px_mid + s2[0]) % 10 + s2[2]) <= 9:
                                acc.add((s1, s2))
                    # 3. Accepting center of w (odd L_w = 2m_w + 1):
                    for pm in range(0, 19, 2):
                        if g1 == 0:
                            if (pm + s1[0]) // 10 == s1[1]:
                                px_mid = 2 * ((pm + s1[0]) % 10)
                                # L_x is odd with center px_mid
                                if g2 == 0:
                                    if (px_mid + s2[0]) // 10 == s2[1] and 2 * ((px_mid + s2[0]) % 10) <= 9:
                                        acc.add((s1, s2))
                                else:
                                    if (px_mid + s2[0]) // 10 == s2[1] and ((px_mid + s2[0]) % 10 + s2[2]) <= 9:
                                        acc.add((s1, s2))
                        else:
                            # L_w = 2m_w + 1, g1 = 1 -> L_x = 2m_w + 2 (EVEN!), innermost pair px_last = (pm + s1[0])%10 + s1[2]!
                            if (pm + s1[0]) // 10 == s1[1]:
                                px_last = (pm + s1[0]) % 10 + s1[2]
                                # Step 2 processes px_last as ONE MORE normal pair, then accepts at even L_x!
                                for py, s2_n in step1_trans(s2, px_last, g2):
                                    if py <= 9:
                                        if g2 == 0 and s2_n[0] == s2_n[1]: acc.add((s1, s2))
                                        if g2 == 1 and s2_n[0] == s2_n[1] and 2 * s2_n[2] <= 9: acc.add((s1, s2))
            # Backward BFS from acc
            cr = set(acc)
            q = list(acc)
            idx = 0
            while idx < len(q):
                u = q[idx]; idx += 1
                for p_st in rev_adj[u]:
                    if p_st not in cr:
                        cr.add(p_st); q.append(p_st)
            coreach_2[(g1, g2)] = cr
            log(f"  2-step Free (g1={g1}, g2={g2}): {len(cr)}/{len(all_pairs)} co-reachable ({len(all_pairs)-len(cr)} DEAD states!)")
    return coreach_2

cr2_free = compute_2step_coreach()

# Test which of P196's remaining open 4-digit prefixes have ZERO 2-step co-reachable Free ancestors!
def has_2step_free_coreach(pref_digs):
    """Returns True iff there exists a 2-step prefix w -> x -> y (with y starting with pref_digs)
    ending in a 2-step co-reachable carry state!"""
    k = len(pref_digs)
    for g1 in (0, 1):
        for g2 in (0, 1):
            cr = cr2_free[(g1, g2)]
            st1_0 = (0, 0) if g1 == 0 else (0, 1, 1)
            st2_0 = (0, 0) if g2 == 0 else (0, 1, 1)
            # BFS across columns i = 0..k-1
            cur = {(st1_0, st2_0)}
            for i in range(k):
                t = pref_digs[i]
                pw_min = 1 if i == 0 else 0
                nxt = set()
                for s1, s2 in cur:
                    for pw in range(pw_min, 19):
                        # step 1
                        if g1 == 0:
                            c1, b1 = s1; cn1 = (pw+c1)//10; yl1 = (pw+c1)%10
                            s1_outs = [(yl1 + (pw+bi1)%10, (cn1, bi1)) for bi1 in (0,1) if (pw+bi1)//10 == b1]
                        else:
                            c1, b1, sc1 = s1; cn1 = (pw+c1)//10; yl1 = (pw+c1)%10
                            s1_outs = [(yl1 + sc1, (cn1, bi1, (pw+bi1)%10)) for bi1 in (0,1) if (pw+bi1)//10 == b1]
                        for px, s1_n in s1_outs:
                            if i == 0 and px == 0: continue
                            # step 2
                            if g2 == 0:
                                c2, b2 = s2; cn2 = (px+c2)//10; yl2 = (px+c2)%10
                                for bi2 in (0,1):
                                    if (px+bi2)//10 == b2 and yl2 + (px+bi2)%10 == t:
                                        nxt.add((s1_n, (cn2, bi2)))
                            else:
                                c2, b2, sc2 = s2; cn2 = (px+c2)//10; yl2 = (px+c2)%10
                                if yl2 + sc2 == t:
                                    for bi2 in (0,1):
                                        if (px+bi2)//10 == b2:
                                            nxt.add((s1_n, (cn2, bi2, (px+bi2)%10)))
                cur = nxt
                if not cur: break
            if any(st in cr for st in cur):
                return True
    return False

# Self-test has_2step_free_coreach on n = 1000..30000 whose T^2(n) is a Free palindrome!
def T_int(n): return n + int(str(n)[::-1])
def is_pal_int(n): s = str(n); return s == s[::-1]
test2_cnt = 0; test2_miss = 0
for n in range(100, 50000):
    x = T_int(n); y = T_int(x)
    if is_pal_int(y) and len(str(y)) == len(str(x)) and len(str(y)) >= 4:
        test2_cnt += 1
        digs = tuple(int(c) for c in str(y)[:4])
        if not has_2step_free_coreach(digs):
            test2_miss += 1
            log(f"  2-STEP SOUNDNESS MISS: n={n} -> x={x} -> y={y} digs={digs}")
            break
log(f"2-step Center-Collision soundness check (n=100..49999): {test2_cnt} Free 2-step hits, misses={test2_miss}")

# Now scan ALL open P196 4-digit prefixes with 2-step Center-Collision!
killed_1step_set = {x[0] for x in killed_zero_pred}
killed_2step_new = []
for pref, orig_st in open_rows:
    if pref in killed_1step_set: continue
    digs = tuple(int(c) for c in pref)
    if not has_2step_free_coreach(digs):
        killed_2step_new.append((pref, orig_st))
log(f"NEW prefixes KILLED by 2-Step Center-Collision (not killed at 1-step!): {len(killed_2step_new)}")
for item in killed_2step_new[:30]:
    log(f"  2-STEP KILLED: {item[0]} (was P196 `{item[1]}`)")

# Also check 1102 and 1122 and 1123 and 112995410..112995417 with 2-step!
for name, digs in [
    ("1102", (1,1,0,2)),
    ("1122", (1,1,2,2)),
    ("1123", (1,1,2,3)),
    ("1220", (1,2,2,0)),
    ("112995410", (1,1,2,9,9,5,4,1,0)),
    ("112995417", (1,1,2,9,9,5,4,1,7)),
]:
    log(f"  has_2step_free_coreach({name}) = {has_2step_free_coreach(digs)}")

# Quick check: 9999 up to 1000 steps
c9 = 9999; hit9 = None
for d in range(1, 1001):
    c9 = T_int(c9)
    if is_pal_int(c9): hit9 = d; break
log(f"9999 first hit in 1..1000 steps: {hit9}")
log("DONE!")
