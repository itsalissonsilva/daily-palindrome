import unittest
from copy import deepcopy
import json
from pathlib import Path

from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.dynamics import analyze
from agents.strategist import ProofStrategist
from research.box_renewal import advance, history, slack
from research.branched_renewal import middle, outer
from research.credit_frontier import price
from research.energy_tail import pairs, step
from research.transfer_control import orbit


class BoxRenewalTests(unittest.TestCase):
    def test_prepared_tasks(self):
        default = deepcopy(DEFAULT_CURRICULUM)
        state = json.loads((Path(__file__).resolve().parents[1]/"pm_state.json").read_text(encoding="utf8"))
        for curriculum in (default, state):
            ProjectManager._migrate_state(curriculum)
            ProjectManager.validate_state(curriculum)
        for i in range(41,46):
            task_id = f"LYC-{i:03}"
            task, saved = [next(u for u in c["frontier"] if u["id"] == task_id) for c in (default,state)]
            for field in ("module","lemma_name","dependencies","empirical_task"):
                self.assertEqual(task[field],saved[field])
            plan = ProofStrategist().decompose(task_id,task)
            self.assertEqual(task["lemma_name"],plan["target_declaration"])
            self.assertEqual("Continuum."+task["module"],plan["recommended_module"])
            result = analyze(task["lemma_name"])
            self.assertTrue(result["verified_empirically"])
            if i == 45:
                self.assertFalse(result["cover_proved"])
                self.assertEqual(result["repaired"],12)

    def test_exact_rows_and_regions(self):
        for n in range(1000,10000):
            p = pairs(n)
            actual = pairs(step(n))
            self.assertEqual(advance([(x,x) for x in p]),[(x,x) for x in actual])
            g = len(actual)-len(p)
            self.assertIn((g,bytes(actual[:1])),[outer(bytes(p[:1]),c) for c in range(2)])
            self.assertIn(bytes(actual[1+g:-1-g]),[middle(bytes(p[1:-1]),c,g) for c in range(2)])

    def test_two_layer_pruning(self):
        rows = history(orbit(2000),116,[(208,250)])
        self.assertEqual(slack(rows[-1]),-40)
        self.assertEqual(price(rows,1),("survive",0,39))
        self.assertEqual(price(rows,2),("empty",332,124))
