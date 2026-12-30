import unittest
from agents.dynamics import analyze
from agents.pm import DEFAULT_CURRICULUM,ProjectManager
from agents.strategist import ProofStrategist
from research.carry_balance import check,weights
from research.credit_reverse import cost
from research.window_families import verify


class CarryBalanceTests(unittest.TestCase):
    def test_prepared_queue(self):
        ProjectManager.validate_state(DEFAULT_CURRICULUM)
        tasks=[row for row in DEFAULT_CURRICULUM["frontier"] if row["id"] in
               ("LYC-026","LYC-027","LYC-028","LYC-029","LYC-030")]
        self.assertEqual(len(tasks),5)
        for row in tasks:
            plan=ProofStrategist().decompose(row["id"],row)
            self.assertEqual(row["lemma_name"],plan["target_declaration"])
            self.assertEqual("Continuum."+row["module"],plan["recommended_module"])
            self.assertTrue(analyze(row["lemma_name"])["verified_empirically"])

    def test_identity(self):
        for q in range(19):
            self.assertEqual(cost(q),18*max(0,q-9)+cost(q%9))
            self.assertLessEqual(sum(weights(q)),cost(q))
            for incoming in (0,1):
                outgoing,digit=divmod(q+incoming,10)
                contribution=(digit+1-incoming) if outgoing else 0
                self.assertEqual(max(q-9,0),contribution)

    def test_exceptions(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional array calculations")
        out=check(2250)
        self.assertEqual(out["early"][1236]["nines"],12)
        self.assertEqual(out["early"][1288]["credit"],4938)
        self.assertEqual(out["union"],[395,396,400,401,537,538])
        self.assertEqual(out["exceptions"],[])
        self.assertEqual(out["minimum"]["trim"][:2],[9,2224])
        self.assertEqual(out["minimum"]["reduced"][:2],[664,2245])

    def test_full_window_controls(self):
        try:
            import numpy
        except ImportError:
            self.skipTest("optional array calculations")
        a=verify(10000,"many_nines")
        b=verify(10000,"low_credit")
        self.assertEqual(a["delay"],229)
        self.assertEqual((a["nines"],b["nines"]),(1500,0))
        self.assertGreater(a["terminal_credit_slack"],0)
        self.assertLess(b["terminal_credit_slack"],0)
