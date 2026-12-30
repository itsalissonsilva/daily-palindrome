import unittest

from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.carry_alias import options, palindrome, replace, signature
from research.energy_tail import pairs, step
from research.transfer_control import carries


class CarrySeparationTests(unittest.TestCase):
    def test_daily_gate(self):
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        for task in DEFAULT_CURRICULUM["frontier"]:
            if task["id"] in ("LYC-046", "LYC-047"):
                plan = ProofStrategist().decompose(task["id"],task)
                self.assertEqual(plan["target_declaration"],task["lemma_name"])
                self.assertEqual(plan["recommended_module"],"Continuum."+task["module"])
                result = analyze(task["lemma_name"])
                self.assertTrue(result["verified_empirically"])
                if task["id"] == "LYC-047":
                    self.assertFalse(result["closure_proved"])

    def test_predecessor_screen_is_not_preserved(self):
        from research.carry_alias import predecessor_prefix
        path = (57299,156574,632225,1154461,2798972)
        self.assertEqual(tuple(map(step,path[:-1])),path[1:])
        self.assertEqual([x%99 for x in path],[77,55,11,22,44])
        self.assertEqual([predecessor_prefix(path[1],g)["dead_after"] for g in (0,1)],[1,2])
        self.assertTrue(all(max(pairs(x))>=10 for x in path[:3]))
        self.assertLess(max(pairs(path[3])),10)
        self.assertEqual([palindrome(x) for x in path],[False]*4+[True])

    def test_replacement_at_both_parities(self):
        for n in range(1,10000):
            c = carries(n)
            if c[-1]:
                continue
            p = pairs(n)
            q = [replace(v,c[i],c[-2-i]) for i,v in enumerate(p)]
            self.assertEqual(q,q[::-1])
            self.assertIn(q[0],options(n)[0])
            # Realize the entire modified word, including an even middle sum.
            d = [0]*len(q)
            for i,v in enumerate(q[:len(q)//2]):
                d[i],d[~i] = v//2,(v+1)//2
            if len(q)%2:
                d[len(q)//2] = q[len(q)//2]//2
            z = int("".join(map(str,reversed(d))))
            self.assertEqual(pairs(z),q)
            self.assertEqual(signature(z)[1:],signature(n)[1:])
            self.assertTrue(palindrome(step(step(z))))
