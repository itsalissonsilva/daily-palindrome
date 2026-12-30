from collections import defaultdict
from itertools import product
from collections import Counter
import unittest

from research.energy_tail import pairs, step
from research.credit_reverse import low_rows, gap, parents, phase_seed, census
from research.credit_blocks import small_blocks, common
from research.credit_completion import check
from research.credit_chains import count_chains, earlier_controls
from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.prefix_replay import forward


class CreditTests(unittest.TestCase):
    def test_completion_bounds(self):
        for n in (10**59, 10**60-1, 1234567890**7, 196**32):
            for k in (1, 8, 20):
                for h in (1, 2, 6, 8):
                    lower, upper = check(n, k, h)
                    self.assertLessEqual(lower, upper)

    def test_new_targets(self):
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        for row in DEFAULT_CURRICULUM["frontier"]:
            if row["id"] in ("LYC-015","LYC-016","LYC-017","LYC-018","LYC-019","LYC-020","LYC-021"):
                plan = ProofStrategist().decompose(row["id"], row)
                self.assertEqual(row["lemma_name"], plan["target_declaration"])
                self.assertEqual(plan["recommended_module"], "Continuum."+row["module"])
                self.assertTrue(analyze(row["lemma_name"])["verified_empirically"])

    def test_chained_carries(self):
        # Every ancestor of an output below 10000 is also below 10000.
        seen = defaultdict(set)
        for n in range(1,10000):
            x = n
            for h in range(1,5):
                x = step(x)
                if x >= 10000:
                    break
                seen[tuple(pairs(x)),h].add(tuple(pairs(n)))
        for row in {tuple(pairs(n)) for n in range(1,10000)}:
            for h in range(1,5):
                self.assertEqual(count_chains(row,h)[0],len(seen[row,h]),(row,h))
        self.assertEqual(len(earlier_controls()),2)

    def test_reverse_search_matches_all_outputs_below_10000(self):
        actual = defaultdict(set)
        phase = set()
        all_rows = set()
        for n in range(1, 10000):
            row = tuple(pairs(n))
            all_rows.add(row)
            if n % 11 == 0 and n % 3 != 0:
                phase.add(row)
            y = step(n)
            if y < 10000:
                actual[tuple(pairs(y))].add(row)
        for row in all_rows:
            self.assertEqual(actual[row], set(parents(row)), row)
            seed = phase_seed(row)
            self.assertEqual(seed is not None, row in phase, row)
            if seed is not None:
                self.assertEqual(tuple(pairs(seed)), row)
                self.assertTrue(seed % 11 == 0 and seed % 3 != 0)
        for w in range(1, 5):
            rows = list(low_rows(w, Counter()))
            self.assertEqual(len(rows), len(set(rows)))
            self.assertEqual(set(rows), {p for p in all_rows if len(p)==w and gap(p)<=0})

    def test_common_outer_columns(self):
        for p in product(range(19), repeat=2):
            w = common(p)
            for u in (0, 1):
                self.assertEqual(w, forward(p, u)[0][:len(w)])

    def test_finite_rank(self):
        result = census(6)
        self.assertEqual((result["low"],result["phase"],result["depth"]), (1386,878,6))

    def test_checkpoint_contiguity(self):
        rows = small_blocks(850)
        t = 260
        for start, width, delay, k, margin in rows:
            self.assertEqual(start,t)
            self.assertGreater(margin,0)
            self.assertGreater(k,0)
            self.assertLessEqual(2*k,width)
            t += delay
        self.assertEqual(t,850)
