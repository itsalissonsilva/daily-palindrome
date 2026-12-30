import unittest
from agents.pm import ProjectManager,DEFAULT_CURRICULUM
from agents.strategist import ProofStrategist
from agents.dynamics import analyze
from research.band_escape import replay,CONTROLS
from research.shared_bands import scan,verify_endpoint
from research.strip_placement import forward_one,choices


class SharedBandTests(unittest.TestCase):
    def test_prepared_tasks(self):
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        for i in range(36,41):
            task=next(u for u in DEFAULT_CURRICULUM["frontier"] if u["id"]==f"LYC-{i:03}")
            plan=ProofStrategist().decompose(task["id"],task)
            self.assertEqual(task["lemma_name"],plan["target_declaration"])
            self.assertEqual("Continuum."+task["module"],plan["recommended_module"])
            result=analyze(task["lemma_name"])
            self.assertTrue(result["verified_empirically"])
            if i==40:
                self.assertFalse(result["cover_proved"])

    def test_unrestricted_frames(self):
        for a in range(2):
            for b in range(2):
                for pending in range(-1,10):
                    s=a,b,pending
                    direct={(q,u,v) for u in range(19) for q,v in forward_one(u,s)}
                    backward={(q,u,v) for q in range(19) for u,v in choices(q,s,False)}
                    self.assertEqual(direct,backward)

    def test_full_window_controls(self):
        for args in CONTROLS:
            result=replay(*args)
            self.assertGreaterEqual(result["steps"],result["needed"])
            self.assertGreater(result["min_prior"],0)
            self.assertLess(result["control"],0)
            self.assertGreater(result["actual"],0)

    def test_omissions(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional array calculations")
        data=scan(2700)
        self.assertEqual(data["early"],[274,290,382,406,545,579,919])
        self.assertEqual(data["minimum"]["combined"][:2],[1992,2089])
        self.assertEqual(data["components"],[352,346,1,2])
        self.assertEqual(data["failures"],[])
        for t,record in data["examples"].items():
            self.assertEqual(verify_endpoint(t),record)
        self.assertLessEqual(verify_endpoint(406)[6],0)
