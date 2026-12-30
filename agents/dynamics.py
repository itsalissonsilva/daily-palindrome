"""Decimal reverse-and-add gates. All checks here are finite."""
from itertools import product
import json
from pathlib import Path
from time import perf_counter

from research.prefix_replay import CASES, forward, relation, shortest
from research.energy_tail import local_bounds
from research.energy_backward import check_task as check_energy_task


STRATEGIES = {
    "decimal_reverse_cost": ("ReverseCost",
        "Check the reversed digit identity with and without a final carry. Verify the zero word criterion."),
    "decimal_endpoint_test": ("EndpointTest",
        "Separate the last stay and prove the remaining carry bits pack without decimal overlap. Audit safe and unsafe intervals."),
    "decimal_width_return": ("WidthReturn",
        "Verify existence and the width change, including consecutive growths and four stays."),
    "decimal_width_clock": ("WidthClock",
        "Use the order of two modulo nine on the orbit. Check all five elapsed times. The endpoint test is conditional on a genuine transition."),
    "decimal_width_induction": ("WidthReturn",
        "Keep both hypotheses explicit. Check the step-3514 substitution and distinguish the original trajectory from the alternative. No unconditional avoidance claim."),
    "decimal_palindrome_width_gap": ("WidthGap",
        "Check the seven-prefix exclusion, short rows, and the six-width example. A gap does not exclude isolated hits."),
    "decimal_flat_parent": ("FlatParent",
        "Derive the constant quotient and the exact outside sum. Check the reverse construction for valid rows."),
    "decimal_even_flat_depth": ("EvenFlat",
        "Check the four timings and 96 states against the center. Separate the even theorem from the seven-step odd family."),
    "decimal_common_timing": ("CommonTiming",
        "Verify the timing masks on both real examples and the four sharp internal exclusions. The uniform first-failure bound remains open."),
    "decimal_depth_family": ("DepthFamily",
        "Check all three growth timings, the repeated four fives and the sharp depth-four example. Other paths to the same endpoint remain open."),
    "decimal_growth_code": ("GrowthCode",
        "Verify the two exceptional symbols and reflected code. Audit the separate path-count bound with integer arithmetic."),
    "decimal_free_growth": ("GrowthCode",
        "Prove necessity by excluding mismatched carries, then test the constructive converse including the one-digit exception."),
    "decimal_depth_cut": ("FirstDepth",
        "Check the 2115 anchor, the depth cut and inherited phases. The uniform exclusion is still an open hypothesis."),
    "decimal_mirror_add_correct": ("Columns",
        "Induct on the columns to conserve value, then evaluate the reversed digits."),
    "decimal_palindrome_criterion": ("Criterion",
        "Match symmetric digits separately for equal width and overflow."),
    "decimal_window_limits": ("Residues",
        "Use the two-observation collision at step 23 and prove the residue laws by induction."),
    "decimal_backward_edge": ("Edges",
        "Relate the two inward carry boundaries to the same hidden pair sum."),
    "decimal_112_obstruction": ("Witnesses",
        "Propagate all possible hidden sums through the two published path fragments."),
    "decimal_family_obstruction": ("Witnesses",
        "Check all nine obstructions and prove a two-step inequality on the third and fourth digits."),
    "decimal_carry_alias": ("CarryAlias",
        "Check all 76 local replacements. Replay the step-2000 collision using integer addition, including the residue and the first hit."),
    "decimal_carry_separation": ("CarrySeparation",
        "Verify the 60 allowed sets against the real step-2000 signature. Test both predecessor widths and the genuine control path."),
    "decimal_alias_chain": ("AliasChain",
        "Audit the anchor link, predecessor and residue for each substitution. Keep the artificial path separate from 196."),
    "decimal_marked_chain": ("AliasChain",
        "Audit the strengthened path in Lean and independently replay both the 2000 and 2033 controls."),
    "decimal_three_state_all_seeds": ("AllSeedThree",
        "Verify the three-state rejection table and common final letter proof. Include the 413-window check with its distinct hypotheses."),
    "decimal_block_obstruction": ("BlockObstruction",
        "Check the generic obstruction in Lean and all 413 concrete witnesses separately. State the dependence on position and width explicitly."),
    "decimal_energy_reduction": ("Energy",
        "Check the first 261 steps. A hit forces Q ≤ 9S before it or Q ≤ 4S after it. "
        "Persistence above 9 remains a hypothesis."),
    "decimal_energy_transfer": ("EnergyTransfer",
        "Bound each successor mirror pair using the preceding sum and minimize over ambiguous carries."),
    "decimal_energy_history_obstruction": ("EnergyHistory",
        "Certify the observation collision and transport the comparison through five real steps."),
    "decimal_energy_inverse": ("EnergyInverse",
        "Read the carries inward from both ends and reject both candidate widths."),
    "decimal_energy_guard_loss": ("EnergyBarrier",
        "Check seven consecutive guarded rows, a failed lower bound and a strictly negative gap."),
    "decimal_energy_exterior": ("EnergyBarrier",
        "Charge each hidden column at most 20 units of deficit and project both possible carries. The exterior hypothesis remains open."),
    "decimal_energy_age": ("EnergyAge",
        "Telescope the outer-sum potentials from the verified width and outer sum at step 261."),
    "decimal_backward_blocks": ("CreditSearch",
        "Reject expensive terminal prefixes, trim safely and require both possible preceding carry projections."),
    "decimal_first_energy_loss": ("EnergyLoss",
        "Combine the time band, phase, credit budget and sound backward exclusions at every depth."),
    "decimal_splice_obstruction": ("EnergySplice",
        "Check the orbit at 260 and 261, both observation equalities and a concrete loss after 188 steps. Test compatibility farther backward."),
    "decimal_shared_inverse": ("FoldExamples",
        "Reconstruct shared parent rows, verify both center rules and check the two empty frontiers."),
    "decimal_credit_ancestry": ("PriorCredit",
        "Verify necessity of the linked positive-credit scan at each allowed depth. Test genuine comparison paths."),
    "decimal_renewal_test": ("SparseRenewal",
        "Audit the executable projection, forced interval of failed probes and conditional bound. The all-time premise is open."),
    "decimal_batch_inheritance": ("Inheritance",
        "Verify the two-carry restriction lemma, credit monotonicity and inheritance at a fresh starting point."),
    "decimal_quadratic_deficit": ("Deficit",
        "Sum signed deficits aimed at the same terminal time. Check overlap and the step-406 limitation separately."),
    "decimal_anchor_exact": ("Rooted",
        "Check phase, the actual folded root and the unique emitted row. Test both long comparisons at their terminal indices."),
    "decimal_failure_reduction": ("SplitBound",
        "Check the oldest lag, the strict mass inequality and the conditional conclusion. Both infinite estimates are open."),
    "decimal_carry_reset": ("CarryReset",
        "Verify the first differing position in both projections, including empty and all-nine prefixes."),
    "decimal_retention_iff": ("Trail",
        "Check growth, saturation and the accumulated nine count. The resulting uniform bound is open."),
    "decimal_exterior_margin": ("Residual",
        "Decompose credit modulo nine and prove the sufficient score and the resulting energy margin."),
    "decimal_exception_union": ("Windows",
        "Charge each failed start only once, with its complete lookahead. Keep the union bound conditional."),
    "decimal_single_credit_tail": ("CreditTail",
        "Check the 80 linked finite certificates and the implication from the exterior credit hypothesis. The tail is open."),
    "decimal_switch_floor": ("SwitchCredit",
        "Verify the switch refund and aggregate payments for either growth bit. The uniform floor is open."),
    "decimal_residue_rescue": ("Compensation",
        "Audit the exact correction, strict cutoff and rescue at 306."),
    "decimal_two_step_transfer": ("Pairing",
        "Check both widths and the change of pairing. Reproduce the unrooted 2609 control."),
    "decimal_adaptive_window": ("Adaptive",
        "Use the whole moving sum of nines and prove both directions, including a collapsed prefix."),
    "decimal_exterior_decision": ("ExteriorDecision",
        "Verify the no-growth bound, shifted chord bound and conditional implication. The cover is open."),
    "decimal_three_layer_exclusion": ("Strip",
        "Check all eight growth histories in the kernel, then verify the two-step lift into the folded control."),
    "decimal_interior_examples": ("Placement",
        "Replay the three complete decimal examples. Enumerate arbitrary boundary states separately from the Lean existence result."),
    "decimal_shared_bands": ("Bands",
        "Check the low, high and central carry arguments and the motion of both boundaries. Replay a comparison that loses energy."),
    "decimal_inner_payment": ("InsideCredit",
        "Count the central interval once at both parities. Test the sharp shortfall and the interior contribution at 1288 and 2089."),
    "decimal_shared_tail": ("SharedTail",
        "Audit the loss implication for every completion and the full-window alternative. The uniform cover remains open."),
    "decimal_box_window": ("BoxWindow",
        "Check all 116 rows of intervals and every growth decision from step 2000 through 2115."),
    "decimal_arbitrary_mask": ("ManyBands",
        "Check the two separated bands for all seven early deficits over two successive windows without refreshing."),
    "decimal_layered_exclusion": ("Layered",
        "Replay the five grafts at the start of their shared histories and check widths at the oldest layer."),
    "decimal_no_hull_renewal": ("NoHull",
        "Check the diameter spread law and the no-growth argument. The bound fails even if the actual energy stays positive."),
    "decimal_renewal_cover": ("BoxRenewal",
        "Check successor inclusion for every completion as a hypothesis. Audit the local repair at 2116 and record the unresolved closure."),
}


def step(n):
    return n + int(str(n)[::-1])


def sums(n):
    s = str(n)
    return [int(a) + int(b) for a, b in zip(s, reversed(s))]


def energy_gap(n, bound=9):
    return sum(p * (p - bound) for p in sums(n))


def columns(p):
    n, unit, carry = 0, 1, 0
    for x in p:
        carry, d = divmod(x + carry, 10)
        n += d * unit
        unit *= 10
    return n + unit * carry


def palindrome(n):
    return str(n) == str(n)[::-1]


def predecessors(target):
    """Invert both scans. Incoming high bit and low outgoing bit determine p."""
    def walk(i, low, high, shifted, prev):
        if i == len(target):
            yield ()
            return
        for v, c in product(range(2), repeat=2):
            if shifted:
                x = target[i] - prev + 10*c - low
            else:
                x, rem = divmod(target[i] + 10*(high+c) - low - v, 2)
                if rem:
                    continue
            if not (int(i == 0) <= x <= 18):
                continue
            if (x + v)//10 != high or (x + low)//10 != c:
                continue
            for tail in walk(i+1, c, v, shifted, (x+v) % 10):
                yield (x,) + tail

    for overflow in (0, 1):
        yield from walk(0, 0, overflow, overflow, 1)


def control620():
    # 620 cannot arise from the overflow branch (it starts with 1).
    # Thus the input's first five sums are 620ab for decimal digits a,b.
    layer = {(6, 2, 0, a, b) for a, b in product(range(10), repeat=2)}
    counts = []
    for _ in range(13):
        counts.append(len(layer))
        if not layer:
            break
        layer = {p for row in layer for p in predecessors(row)}
    if len(counts) != 13 or counts[-1]:
        raise ValueError(counts)
    # A start shorter than five digits enters the above regime at the first
    # width crossing. Check all hits up to that crossing plus twelve steps.
    for seed in range(1, 10000):
        n, t = seed, 0
        while n < 10000:
            n, t = step(n), t + 1
            if t > 12 and str(n).startswith("620") and palindrome(n):
                raise ValueError((seed, t, n))
        for _ in range(12):
            n, t = step(n), t + 1
            if t > 12 and str(n).startswith("620") and palindrome(n):
                raise ValueError((seed, t, n))
    n = 19014942070
    for _ in range(12):
        if palindrome(n):
            raise ValueError(n)
        n = step(n)
    if n != 62003033030026:
        raise ValueError(n)
    return counts


def window(n):
    s = str(n)
    return len(s), s[:4], s[-4:], n % 99


def histories():
    n = 196
    for t in range(2000):
        if n % 9 != 196 * pow(2, t, 9) % 9 or (t >= 3 and n % 11):
            raise ValueError((t, n))
        if t == 23:
            z = 900502875998
            if (window(n), window(step(n))) != (window(z), window(step(z))):
                raise ValueError("observations differ")
            if palindrome(step(step(n))) or not palindrome(step(step(z))):
                raise ValueError("outcomes do not separate")
        n = step(n)


def evidence():
    path = Path(__file__).resolve().parents[1] / "research" / "prefix_evidence.json"
    records = json.loads(path.read_text(encoding="utf-8"))
    if tuple(r["case"] for r in records) != CASES:
        raise ValueError("incomplete cycle evidence")
    return records


def check_fragment(block):
    rows = block["rows"]
    edges = list(zip(rows[1:], rows))
    if len(edges) != block["length"] or not edges:
        raise ValueError(block)
    for p, target in edges:
        if not any(forward(p, u)[0] == target for u in (0, 1)):
            raise ValueError("invalid visible transition")
    result = shortest(edges, False)
    if not result or result["length"] != len(edges):
        raise ValueError("expected a minimal impossible fragment")


def analyze(task):
    start = perf_counter()
    notes = {}
    if task in ("decimal_mirror_add_correct", "decimal_palindrome_criterion"):
        count = 100000
        for n in range(1, count+1):
            p = sums(n)
            if task == "decimal_mirror_add_correct":
                ok = columns(p) == step(n)
            else:
                ok = palindrome(step(n)) == (max(p) < 10 or set(p) <= {0, 11})
            if not ok:
                raise ValueError((task, n))
        unit = "seeds"
    elif task == "decimal_window_limits":
        histories()
        count, unit = 2000, "orbit states"
    elif task == "decimal_backward_edge":
        count, unit = 0, "folded transitions"
        for n in range(10, 10000):
            p, y = sums(n), sums(step(n))
            for k in range(1, len(p)):
                if y[k] not in relation(p[:k], y[:k])[p[k]]:
                    raise ValueError((n, k))
                count += 1
        notes["control620_layers"] = control620()
    elif task == "decimal_112_obstruction":
        record = evidence()[0]
        check_fragment(record["entry_obstruction"])
        check_fragment(record["obstruction"])
        count, unit = 2, "112 path fragments"
    elif task == "decimal_family_obstruction":
        for record in evidence():
            check_fragment(record["obstruction"])
        for n in range(1, 100001):
            y = step(step(n))
            s = str(y)
            if len(s) >= 4 and s.startswith("11") and palindrome(y) and int(s[2]) > int(s[3])+1:
                raise ValueError((n, y))
        count, unit = len(CASES), "cycle witnesses"
        notes["double_steps"] = 100000
    elif task in ("decimal_carry_alias", "decimal_carry_separation"):
        from research.carry_alias import review
        count, unit, details = review(task)
        notes.update(details)
    elif task in ("decimal_alias_chain", "decimal_marked_chain", "decimal_block_obstruction",
                  "decimal_three_state_all_seeds"):
        from research.persistence_review import review
        count, unit, details = review(task)
        notes.update(details)
    elif task in ("decimal_growth_code", "decimal_free_growth", "decimal_depth_cut",
                  "decimal_depth_family"):
        from research.first_depth import review
        count, unit, details = review(task)
        notes.update(details)
    elif task == "decimal_palindrome_width_gap":
        from research.width_gap import review
        count, unit, details = review()
        notes.update(details)
    elif task in ("decimal_reverse_cost", "decimal_endpoint_test", "decimal_width_return",
                  "decimal_width_clock", "decimal_width_induction"):
        from research.width_return import review
        count, unit, details = review(task)
        notes.update(details)
    elif task in ("decimal_flat_parent", "decimal_even_flat_depth", "decimal_common_timing"):
        from research.flat_depth import review
        count, unit, details = review(task)
        notes.update(details)
    elif task == "decimal_energy_reduction":
        count, unit = 100000, "positive seeds"
        branches = [0, 0]
        for n in range(1, count + 1):
            y = step(n)
            if palindrome(y):
                grew = len(str(y)) > len(str(n))
                branches[grew] += 1
                if (energy_gap(y, 4) if grew else energy_gap(n)) > 0:
                    raise ValueError(("energy dichotomy", n, y))
        if not all(branches):
            raise ValueError("both hit branches must be exercised")
        x = 196
        low = []
        for t in range(546):
            if energy_gap(x) <= 0:
                low.append(t)
            x = step(x)
            if palindrome(x):
                raise ValueError(("unexpected hit", t + 1))
        if low != [5, 11, 15, 19, 30, 35, 40, 93, 260]:
            raise ValueError(("unexpected low-energy steps", low))
        notes.update(same_width_hits=branches[0], overflow_hits=branches[1],
                     orbit_steps=546, low_energy_inputs=low)
    elif task == "decimal_energy_transfer":
        count, unit = 100000, "positive seeds"
        strict = 0
        for n in range(1, count + 1):
            y = step(n)
            scores = local_bounds(sums(n))
            if scores[len(str(y)) - len(str(n))] > energy_gap(y):
                raise ValueError(("invalid local bound", n))
            strict += min(scores) > 0
        notes["both_bounds_positive"] = strict
    elif task in ("decimal_energy_history_obstruction", "decimal_energy_inverse",
                  "decimal_energy_guard_loss", "decimal_energy_exterior"):
        count, unit = check_energy_task(task)
    elif task == "decimal_energy_age":
        n = 196
        for t in range(2001):
            w = len(str(n))
            if t >= 261 and not (2*w+29 <= t <= 4*w-199):
                raise ValueError(("age", t, w))
            n = step(n)
        count, unit = 1740, "orbit states from step 261"
    elif task == "decimal_backward_blocks":
        from research.credit_blocks import small_blocks
        blocks = small_blocks(1000)
        count, unit = len(blocks), "consecutive exterior certificates"
        notes["covered_steps"] = sum(r[2] for r in blocks)
    elif task == "decimal_first_energy_loss":
        from research.credit_reverse import census
        rows = [census(w) for w in range(3, 8)]
        if [r["depth"] for r in rows] != [1, 2, 5, 6, 7]:
            raise ValueError(("small-width rank", rows))
        count, unit = sum(r["low"] for r in rows), "low-energy mirror-sum rows"
        notes["maximum_width"] = 7
    elif task == "decimal_splice_obstruction":
        from research.credit_chains import controls
        comparisons, real = controls()
        count, unit = len(comparisons), "anchor comparisons"
        notes["actual_ancestor_rows_at_depth_four"] = str(real[-1][0])
    elif task == "decimal_shared_inverse":
        from research.credit_chains import controls, earlier_controls
        rows, positive = controls()
        if [len(v) for _,v in rows] != [2,4] or not positive[-1][0]:
            raise ValueError("inverse control mismatch")
        count, unit = len(rows)+len(earlier_controls())+1, "folded ancestry controls"
    elif task == "decimal_credit_ancestry":
        from research.credit_debt import cases
        checks = list(cases())
        count, unit = sum(depth for _,depth,_ in checks), "linked comparison steps"
        notes["comparison_depths"] = [depth for _,depth,_ in checks]
    elif task == "decimal_renewal_test":
        from research.sparse_renewal import scalar, controls
        failed, exhausted, low, _ = scalar(0,196,600)
        if exhausted is not None or low is not None or len(failed) != 6:
            raise ValueError("sparse probe replay")
        count, unit = 340, "finite renewal probes"
        notes.update(missed_probes=len(failed), comparison_exhaustion=[r[2] for r in controls()],
                     all_time_budget_proved=False)
    elif task in ("decimal_batch_inheritance", "decimal_quadratic_deficit",
                  "decimal_anchor_exact", "decimal_failure_reduction"):
        from research.terminal_deficits import audit
        count, unit, details = audit(task)
        notes.update(details)
    elif task in ("decimal_carry_reset", "decimal_retention_iff", "decimal_exterior_margin",
                  "decimal_exception_union", "decimal_single_credit_tail"):
        from research.carry_balance import review
        count, unit, details = review(task)
        notes.update(details)
    elif task in ("decimal_switch_floor", "decimal_residue_rescue", "decimal_two_step_transfer",
                  "decimal_adaptive_window", "decimal_exterior_decision"):
        from research.exterior_transfer import review
        count, unit, details = review(task)
        notes.update(details)
    elif task in ("decimal_three_layer_exclusion", "decimal_interior_examples",
                  "decimal_shared_bands", "decimal_inner_payment", "decimal_shared_tail"):
        from research.shared_bands import review
        count, unit, details = review(task)
        notes.update(details)
    elif task in ("decimal_box_window", "decimal_arbitrary_mask", "decimal_layered_exclusion",
                  "decimal_no_hull_renewal", "decimal_renewal_cover"):
        from research.renewal_audit import review
        count, unit, details = review(task)
        notes.update(details)
    else:
        raise ValueError(task)
    return dict(hypothesis=task, base=10, tested_count=count, unit=unit,
                verified_empirically=True, counterexamples_found=0, counterexamples=[],
                samples=[], elapsed_seconds=round(perf_counter()-start, 4), **notes)
