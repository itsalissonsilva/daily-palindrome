from copy import deepcopy
import unittest

from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.first_depth import encode, growth_parent, row, send, step


class FirstDepthTests(unittest.TestCase):
    def test_reviews(self):
        state = deepcopy(DEFAULT_CURRICULUM)
        ProjectManager._migrate_state(state)
        ProjectManager.validate_state(state)
        results = []
        for index in range(51,55):
            task = next(x for x in state["frontier"] if x["id"] == f"LYC-{index:03}")
            plan = ProofStrategist().decompose(task["id"],task)
            self.assertEqual(plan["target_declaration"],task["lemma_name"])
            self.assertEqual(plan["recommended_module"],"Continuum."+task["module"])
            results.append(analyze(task["lemma_name"]))
        self.assertEqual(results[0]["certificates"],
                         [(21,111111),(63,90910),(202,69859),(679,37156)])
        self.assertEqual(results[1]["growth_images"],2779)
        self.assertEqual(results[2]["control"], (292,132,0))
        self.assertEqual(results[3]["sizes"],[3,0,4])
        self.assertEqual(results[3]["sharp"],132937738230)

    def test_growth_edges(self):
        self.assertIsNone(growth_parent((2,2)))
        self.assertEqual(growth_parent((1,1)),5)
        self.assertIsNone(growth_parent((1,1,2,1,1,2,1,1)))
        # x=9 beside x=0, and an odd center requiring the extra nine.
        for q in [(9,9,0,0,9,9),(1,1,3,3,1,1)]:
            self.assertEqual(row(step(growth_parent(q))),q)
        with self.assertRaises(ValueError):
            growth_parent((1,3,1))

    def test_observed_growth_and_shared_layers(self):
        symbols = set()
        for seed in range(1,2500):
            n = seed
            states = None
            for _ in range(10):
                m = step(n)
                q = row(m)
                if len(q) > len(str(n)):
                    symbols.update(encode(n))
                    states = ((0,1,1),)
                elif states:
                    states = ((0,0,10),)+states
                if states and max(q) <= 9:
                    self.assertLessEqual(len(states),4)
                    active = {states}
                    for digit in q[:len(q)//2]:
                        active = {out for s in active for out in send(s,digit)}
                    self.assertTrue(active)
                n = m
        self.assertEqual(symbols,set(range(-1,11)))
