from copy import deepcopy
import unittest

from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.flat_depth import flat, timing
from research.first_depth import step, row


class FlatDepthTests(unittest.TestCase):
    def test_daily_queue(self):
        state = deepcopy(DEFAULT_CURRICULUM)
        ProjectManager._migrate_state(state)
        ProjectManager.validate_state(state)
        results = []
        for index in range(55,58):
            task = next(x for x in state["frontier"] if x["id"] == f"LYC-{index:03}")
            plan = ProofStrategist().decompose(task["id"],task)
            self.assertEqual(plan["target_declaration"],task["lemma_name"])
            self.assertEqual(plan["recommended_module"],"Continuum."+task["module"])
            results.append(analyze(task["lemma_name"]))
        self.assertEqual(results[0]["flat_images"],15)
        self.assertEqual(results[1]["sizes"],[7,4,5,80])
        self.assertEqual(results[1]["counts"],[(7,120,169),(4,2,2),(5,0,0),(89,66,86)])
        self.assertEqual(results[1]["cycle"],3)
        self.assertEqual(results[2]["modes"],[[0,1],[2,3]])
        self.assertEqual(results[2]["branches"]["030100"],[1,1,1,1])

    def test_timing_coverage_on_actual_rows(self):
        for seed in (79,549,99,9029,13294938230,1293910,10517):
            n = seed
            k = None
            for d in range(30):
                p = row(n)
                if max(p) <= 9:
                    self.assertGreaterEqual(d,4)
                    for i in range(len(p)-1):
                        word = "".join(map(str,p[i:-1]))
                        self.assertIn(k,timing(word))
                    if seed in (13294938230,1293910):
                        self.assertTrue(flat(p))
                        self.assertEqual(len(p)%2,int(seed==1293910))
                    break
                y = step(n)
                if len(str(y)) > len(p):
                    k = 0
                elif k is not None:
                    k += 1
                n = y
            else:
                self.fail(seed)

    def test_factors_are_distinct_from_full_words(self):
        self.assertEqual(timing("030100"),[])
        self.assertIn(0,timing("222222"))
        self.assertFalse(flat((1,2,2,3,1)))
        self.assertTrue(flat((1,1)))
