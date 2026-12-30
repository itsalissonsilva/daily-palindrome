from itertools import product
import unittest
from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM, ProjectManager
from agents.strategist import ProofStrategist
from research.credit_blocks import common
from research.prefix_replay import forward
from research.terminal_deficits import agreement_length, scalar, replay
from research.sparse_renewal import scalar as probes
from research.credit_reverse import gap


class TestTerminalDeficits(unittest.TestCase):
    def test_queue(self):
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        for row in DEFAULT_CURRICULUM["frontier"]:
            if row["id"] in ("LYC-022","LYC-023","LYC-024","LYC-025"):
                plan = ProofStrategist().decompose(row["id"],row)
                self.assertEqual(row["lemma_name"],plan["target_declaration"])
                self.assertEqual("Continuum."+row["module"],plan["recommended_module"])
                self.assertTrue(analyze(row["lemma_name"])["verified_empirically"])

    def test_carry_reset_and_restriction(self):
        for p in product(range(19),repeat=3):
            w = common(p)
            u = common(p[:2])
            self.assertEqual(w[:len(u)],u)
            for bit in (0,1):
                _,(_,_,pending) = forward(p,bit)
                self.assertEqual(len(w),agreement_length(p,int(pending is not None)))
        for length in range(1,30):
            w = [9]*length
            self.assertEqual(common(w),[])
            self.assertEqual(agreement_length(w,1),0)

    def test_cluster_accounting(self):
        union = set()
        raw = []
        for t,p,obs in scalar(0,196,650):
            r = len(obs)
            d = [b-c for _,c,b in obs]
            self.assertEqual(d,sorted(d))
            union.update(t-i for i,x in enumerate(d,1) if x>=0)
            if 2*sum(d) >= 5*r*(r+1)-30*r:
                raw.append(t)
            if t==406:
                self.assertEqual((sum(d),gap(p)),(28,892))
        self.assertEqual(raw,[406])
        self.assertEqual(sorted(union),[j for j,_ in probes(0,196,650)[0]])

    def test_vectorized(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional vectorized check")
        a = replay(2100)
        self.assertEqual(a["failed_starts"],[395,396,400,401,537,538])
        self.assertEqual(a["quadratic_inconclusive"],[406])
        self.assertEqual(a["actual_width_inconclusive"],[])
        self.assertEqual(a["split_inconclusive"],[])
        self.assertEqual(a["minima"]["actual_width"],[22,406])
