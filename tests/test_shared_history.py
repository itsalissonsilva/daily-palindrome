import unittest

from research.shared_history import (
    CYCLE, FRONT, INNER, allows, check, exact_parents, first_path, joint,
    row, sharp, step,
)


class SharedHistoryTests(unittest.TestCase):
    def test_witnesses_and_gap(self):
        data = check()
        self.assertEqual(data["last growth masks"], [list(range(4))]*2)
        self.assertEqual(data["exterior schedules"], ["GGG", "GGS"])
        self.assertEqual(data["interior schedules"], ["GS", "SG", "SS"])
        self.assertEqual(data["joint"], [True, True])
        self.assertEqual(data["exact levels"], [[4, 0, 0, 0, 0], [8, 3, 2, 1, 1]])
        self.assertEqual(first_path(1293910, 5), (row(102111020), "GGSSS"))

    def test_distances(self):
        for j in range(24):
            q, modes = first_path(sharp(j), 2)
            self.assertEqual(q[:4], FRONT)
            self.assertEqual(q[5+j:12+j], INNER)
            self.assertEqual(modes, "GS")
        self.assertTrue(joint(first_path(sharp(0), 2)[0], "GS"))

    def test_carry_loops(self):
        for a in CYCLE:
            for modes in ("GSG", "SSS", "GGG"):
                self.assertTrue(allows((a,)*4, modes, False))
        self.assertFalse(allows((1,), "S", True))

    def test_exact_and_local_on_small_inputs(self):
        for n in range(1, 1001):
            p = row(n)
            q = row(step(n))
            mode = "G" if len(q) > len(p) else "S"
            self.assertIn(p, exact_parents(q, mode))
            self.assertTrue(joint(q, mode))
