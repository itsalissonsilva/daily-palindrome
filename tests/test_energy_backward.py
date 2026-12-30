from pathlib import Path
import re
import unittest

from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.energy_backward import gap, protection, short_loss
from research.energy_tail import (collision, lifted_collision, triple_collision, pairs, step,
                                  inverse_stops)


class EnergyBackwardTests(unittest.TestCase):
    def test_strategy_and_empirical_checks(self):
        rows = {r["id"]: r for r in DEFAULT_CURRICULUM["frontier"]}
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        for i in range(11, 15):
            row = rows[f"LYC-{i:03}"]
            self.assertEqual(row["dependencies"], [f"LYC-{i-1:03}"])
            spec = ProofStrategist().decompose(row["id"], row)
            self.assertEqual(spec["target_declaration"], row["lemma_name"])
            self.assertEqual(spec["recommended_module"], "Continuum." + row["module"])
            self.assertTrue(analyze(row["lemma_name"])["verified_empirically"])

    def test_concrete_seeds_match_lean(self):
        root = Path(__file__).resolve().parents[1] / "formal" / "Continuum"
        lean = "\n".join((root / name).read_text(encoding="utf8")
                         for name in ("EnergyHistory.lean", "EnergyInverse.lean"))
        seeds = {k: int(v) for k, v in re.findall(r"def ((?:alt|orbit)\d+) : Nat := (\d+)", lean)}
        for t, make in ((401, triple_collision), (543, lifted_collision), (544, collision)):
            real, alt = make()
            self.assertEqual(alt, seeds[f"alt{t}"])
            self.assertNotIn(None, inverse_stops(alt).values())
            if t == 401:
                self.assertEqual(real, seeds["orbit401"])

    def test_streak_then_loss(self):
        rows = short_loss()
        self.assertEqual(rows[-1][1], -56)
        self.assertGreater(rows[-2][1], 0)
        self.assertLess(rows[-2][-1], 0)
        for x, y in zip(rows, rows[1:]):
            self.assertEqual(step(x[0]), y[0])

    def test_both_carries_protect_all_completions(self):
        for mask in ("9{}9", "4{}5", "99{}00", "80{}91", "19{}90"):
            k = mask.index("{")
            for middle in ("", "0", "999", "8911"):
                n = int(mask.format(middle))
                self.assertGreaterEqual(gap(step(n)), 2*protection(pairs(n), k))
        with self.assertRaises(ValueError):
            protection([1, 2, 1], 2)
