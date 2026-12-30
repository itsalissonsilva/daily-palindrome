from copy import deepcopy
import unittest

from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM,ProjectManager
from agents.strategist import ProofStrategist
from research.exterior_transfer import scan
from research.ancestry_strip import trace
from research.energy_tail import pairs,step


class ExteriorTransferTests(unittest.TestCase):
    def test_tasks(self):
        state=deepcopy(DEFAULT_CURRICULUM)
        ProjectManager.validate_state(state)
        for i in range(31,36):
            task=next(row for row in state["frontier"] if row["id"]==f"LYC-{i:03}")
            plan=ProofStrategist().decompose(task["id"],task)
            self.assertEqual(task["lemma_name"],plan["target_declaration"])
            self.assertEqual("Continuum."+task["module"],plan["recommended_module"])
            result=analyze(task["lemma_name"])
            self.assertTrue(result["verified_empirically"])
            if i==35:
                self.assertFalse(result["cover_proved"])

    def test_real_ancestors_survive(self):
        for n in (100000,909090,999999,520009,123456,999990,199999):
            y=n
            for d in range(1,4):
                y=step(y)
                self.assertGreater(trace(pairs(y)[:3],d)[-1],0)
        self.assertEqual(trace([6,9,9,10,12,11,4,8,11,11,16,8,9,10,10],3)[-1],27)

    def test_full_unpaid_window(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional array calculations")
        from research.joint_window import check
        result=check(10000)
        self.assertEqual(result["minimum_gap"],29178)
        self.assertEqual(result["failed"],result["delay"])
        self.assertEqual(result["exterior_45"],23558)

    def test_moving_cutoff(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional array calculations")
        data=scan(2251)
        self.assertEqual(data["first"]["carry_shortfall"],[2011,839,440,9450,10180])
        self.assertEqual(data["minimum"]["chord_1"],[702,2245])
        self.assertEqual(data["minimum"]["18A_digit_floor_1"],[682,2245])
        self.assertEqual(data["windows"][2245],[938,27,7,401,326,394])
        self.assertEqual(data["minimum"]["columns_to_failure"],[69,2245])
        self.assertEqual(data["first"]["early_rescue"],[306,136,58,1350,1440])
