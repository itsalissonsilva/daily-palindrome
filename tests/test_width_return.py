import unittest
from copy import deepcopy
from math import gcd
from random import Random

from agents.dynamics import analyze
from agents.pm import ProjectManager, DEFAULT_CURRICULUM
from agents.strategist import ProofStrategist
from research.periodic_collision import synthesize, profile, actual, two_predecessors
from research.width_return import endpoint, block
from research.first_depth import step


class WidthReturnTests(unittest.TestCase):
    def test_milestones(self):
        pm = ProjectManager("pm_state.json")
        state = deepcopy(DEFAULT_CURRICULUM)
        ProjectManager._migrate_state(state)
        ProjectManager.validate_state(state)
        values = []
        for i in range(58, 64):
            name = f"LYC-{i:03}"
            item = pm.get_item(name)
            original = next(x for x in state["frontier"] if x["id"] == name)
            for key in ("module", "lemma_name", "dependencies", "empirical_task"):
                self.assertEqual(item[key], original[key])
            plan = ProofStrategist().decompose(name, item)
            self.assertEqual(plan["target_declaration"], item["lemma_name"])
            self.assertEqual(plan["recommended_module"], "Continuum."+item["module"])
            values.append(analyze(item["lemma_name"]))
        self.assertEqual(values[0]["growth"], 17450)
        self.assertEqual(values[1]["stays"], [2549, 1569, 6120, 5602, 1610])
        self.assertEqual(values[1]["unsafe"], [0, 663, 3963, 4466, 1570])
        self.assertEqual(values[2]["stays"], [116, 473, 172, 101, 35])
        self.assertEqual(values[3]["separate"], [7, 15, 18, 19, 33, 65, 290, 533])
        self.assertTrue(values[4]["conditional"])
        self.assertEqual(values[5]["survivors"], [9, 23, 6, 12, 7, 2, 0])
        self.assertEqual(values[5]["times"], [0, 4, 7, 10, 12, 14])

    def test_sharpness(self):
        n = 213231311
        widths = set()
        for _ in range(15):
            n = step(n)
            if str(n) == str(n)[::-1]:
                widths.add(len(str(n)))
        self.assertEqual(widths, set(range(9, 15)))

    def test_clock_and_changed_carry_location(self):
        self.assertEqual(endpoint(1067869, 60744805), (True, 1222210))
        z, traces = block(94039)
        self.assertEqual((z, traces), (187088, []))
        self.assertEqual(endpoint(94039, z), (True, 0))
        with self.assertRaises(ValueError):
            endpoint(99, 999)

    def test_synthesis(self):
        rng = Random(196)
        for q in (1, 2, 3, 4, 5, 7, 9, 12, 18):
            stride = 9
            while gcd(stride, q) != 1:
                stride += 1
            for m in (2, 3, 4, 5, 9, 11):
                for parity in (0, 1):
                    target = [tuple(rng.randrange(m) for _ in range(q)) for _ in range(4)]
                    w = 2*(24+8*(m-1)*stride*q)+parity
                    d = synthesize(w, q, m, target)
                    self.assertEqual(profile(d, q, m), target)

    def test_substitution(self):
        self.assertEqual(two_predecessors()[0], (3512, 1474, 55, 2, 18, 17))
        v, target, records = actual()
        self.assertEqual(target, [(0, 2), (1, 4), (4, 1), (0, 6)])
        self.assertEqual(records[3], (3516, 1475, 88, 5, 18, 9))
        x = step(v)
        z, traces = block(x)
        self.assertEqual(len(traces), 2)
        self.assertFalse(endpoint(x, z)[0])
        self.assertEqual(str(z), str(z)[::-1])
