from copy import deepcopy
import unittest
from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.persistence_review import chain, read
from research.verify_one_carry import check, permutations


class PersistenceReviewTests(unittest.TestCase):
    def test_daily_gate(self):
        state = deepcopy(DEFAULT_CURRICULUM)
        ProjectManager._migrate_state(state)
        ProjectManager.validate_state(state)
        for i in range(48,51):
            task = next(t for t in state["frontier"] if t["id"] == f"LYC-{i:03}")
            plan = ProofStrategist().decompose(task["id"],task)
            self.assertEqual(plan["target_declaration"],task["lemma_name"])
            self.assertEqual(plan["recommended_module"],"Continuum."+task["module"])
            result = analyze(task["lemma_name"])
            self.assertTrue(result["verified_empirically"])
            if i == 50:
                self.assertEqual(result["positions"],413)
                self.assertEqual(result["longest"],63)

    def test_reject_invalid_substitutions(self):
        with self.assertRaises(AssertionError):
            chain(read("alias_chain.json"),True)
        bad = read("refined_2000.json")
        bad["predecessors"].reverse()
        with self.assertRaises(AssertionError):
            chain(bad,True)

    def test_short_even_obstructions(self):
        from research.three_states import check as check_tail, all_seeds
        self.assertEqual(check_tail()["maxima"],[0,16,15])
        data = all_seeds()
        self.assertEqual(data["cases"],190)
        self.assertEqual([c[:2] for c in data["second_row"]],[(6,13),(8,11),(8,13),(8,18)])

    def test_external_controls(self):
        self.assertTrue({1999,2006}.issubset(permutations()))
        report = check()
        self.assertEqual(report["single"][:2], (33,528))
        self.assertEqual(sum(report[f"phase_{i}"][0] for i in range(6)),72)
