import json
from itertools import product
from pathlib import Path
import re
import unittest

from agents.dynamics import check_fragment, control620, evidence, predecessors
from research.prefix_replay import forward, relation
from agents.dynamics import analyze, energy_gap, step, sums
from research.energy_tail import check_predecessors, collision, inverse_stops, local_bounds, moments
from agents.pm import DEFAULT_CURRICULUM, ProjectManager


class DynamicsTests(unittest.TestCase):
    def test_energy_controls(self):
        self.assertGreater(energy_gap(55), 0)
        self.assertLess(energy_gap(step(55)), 0)
        self.assertEqual(energy_gap(29, 11), 0)
        self.assertLessEqual(energy_gap(step(29), 4), 0)
        n = 196
        for _ in range(10):
            n = step(n)
        self.assertEqual(moments(n), (44, 484))
        self.assertNotEqual(str(step(n)), str(step(n))[::-1])
        for task in ("decimal_energy_reduction", "decimal_energy_transfer"):
            self.assertTrue(analyze(task)["verified_empirically"])

    def test_energy_permutation_and_bound(self):
        check_predecessors()
        x, z = collision()
        self.assertEqual(local_bounds(sums(x)), (2920, 608))
        self.assertEqual(energy_gap(step(x)), 876)
        self.assertEqual(energy_gap(step(z)), -92)
        self.assertLessEqual(local_bounds(sums(z))[1], -92)

    def test_inverse_stops_matches_direct_arithmetic(self):
        # T(n) > n, so this covers every positive preimage for these targets.
        outputs = {step(n) for n in range(1, 10000)}
        for n in range(1, 10000):
            self.assertEqual(None in inverse_stops(n).values(), n in outputs, n)

    def test_energy_queue(self):
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        items = {i["id"]: i for i in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(items["LYC-009"]["dependencies"], ["LYC-003"])
        self.assertEqual(items["LYC-010"]["dependencies"], ["LYC-009"])

    def test_inverse_exactly_matches_both_carry_scans(self):
        # Complete two-column projection, including unreachable targets.
        truth = {}
        for x, y, bit in product(range(1, 19), range(19), range(2)):
            out, _ = forward([x, y], bit)
            truth.setdefault(tuple(out), set()).add((x, y))
        for target in product(range(19), repeat=2):
            self.assertEqual(set(predecessors(target)), truth.get(target, set()))

    def test_620_control(self):
        self.assertEqual(control620()[-2:], [57, 0])

    def test_hidden_state_matches_direct_extension(self):
        for p in ([1, 5, 10, 11, 5, 9, 12, 4], [10, 4, 6, 14, 9, 9, 0, 2]):
            for u in (0, 1):
                target = forward(p, u)[0]
                allowed = relation(p, target)
                for q in range(19):
                    outputs = [forward(p+[q], v)[0] for v in (0, 1)]
                    self.assertEqual(allowed[q], {y[-1] for y in outputs if y[:-1] == target})

    def test_lean_fragments_match_saved_replay(self):
        # Source rows are stored backwards. Lean uses chronological order.
        paths = set()
        for rec in evidence():
            for fragment in (rec["obstruction"], rec["entry_obstruction"]):
                if fragment:
                    check_fragment(fragment)
                    paths.add(tuple(tuple(p) for p in reversed(fragment["rows"])))
        source = Path(__file__).resolve().parents[1] / "formal/Continuum/Witnesses.lean"
        checked = re.findall(r"def path\w+ : Rows :=\s*(\[\[.*?\]\])",
                             source.read_text(encoding="utf-8"), re.S)
        self.assertEqual(paths, {tuple(map(tuple, json.loads(s))) for s in checked})
        self.assertEqual(len(paths), 10)
