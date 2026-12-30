import unittest

from research.alternating_center import column_step
from research.self_similar_interior import ring_pair, complement, wrap
from research.three_boundary import trace
from research.mixed_seam import (
    C0, CYCLE, cap, center, digits, finite_prefix, port_law, ports,
    renewal, replay, requirement,
)
from research.exceptional_dynamics import step, advance, ordinary_defects, stay
from research.seam_linear import nil, verify


class ExceptionalTests(unittest.TestCase):
    def test_signed_wave_inverse(self):
        for i in range(6):
            e = [int(i == j) for j in range(6)]
            for _ in range(6):
                e = nil(e)
            self.assertEqual(e, [0]*6)
        self.assertEqual(verify()[1], [0, 2, 5, 3, 5, 2])

    def test_threshold_birth_and_runs(self):
        for length in (1, 8, 93):
            left = [17, 3, 4]+[9]*length+[15, 0]
            p = left+left[::-1]
            r = step(p)
            self.assertEqual(r.d[3:3+length], [1]*length)
            self.assertEqual(r.q[3:4+length], [14]+[9]*(length-1)+[5])
            self.assertEqual(r.y[4:3+length], [9]*(length-1))
            self.assertEqual(r.y, column_step(column_step(p)))
            self.assertEqual(r.k, trace(p)[3])
        self.assertEqual(stay([4, 9, 9, 14], hi=1)[0], [9]*4)
        self.assertEqual(stay([4, 9, 9, 14], hi=0)[0], [9, 9, 9, 8])

    def test_spatial_wave(self):
        p = [9]+C0+[9]+complement(C0)
        original = p
        for t in range(48):
            if t == 8:
                self.assertEqual(p, original[2:]+original[:2])
            if t == 24:
                self.assertEqual(p, complement(original))
            if t:
                self.assertNotEqual(p, original)
            q, p = ring_pair(p)
        self.assertEqual(p, original)

    def test_prefix_and_insertion(self):
        a = finite_prefix()
        for t in range(24):
            c = CYCLE[t % 8][0]
            following = CYCLE[(t+1) % 8][0]
            nxt = cap(a, t)
            ext = [9]+c+[9]+complement(c)
            goal = [9]+following+[9]+complement(following)
            self.assertEqual(cap(a+ext, t), nxt+goal)
            self.assertEqual(cap(a+ext*3, t), nxt+goal*3)
            a = nxt
        required = finite_prefix()+([9]+C0+[9]+complement(C0))*2
        mismatch = [j for j, (u, v) in enumerate(zip(a, required, strict=True)) if u != v]
        self.assertEqual((len(a), len(mismatch), mismatch[0]), (207, 72, 42))
        self.assertEqual((a[42], required[42]), (1, 2))
        self.assertFalse(renewal(finite_prefix()))
        self.assertFalse(renewal(finite_prefix(), 48))

    def test_physical_frame_failure(self):
        a = finite_prefix()
        initial = p = wrap(a, center(0))
        self.assertEqual(len(p), 373)
        n = int(digits(p))
        currents = []
        for t in range(86):
            self.assertEqual(port_law(ports(a, t), t), t < 85)
            if t == 85:
                self.assertEqual(ports(a, t), (0, 2, 1, 1))
            a = cap(a, t)
            for _ in range(2):
                result = step(p)
                self.assertFalse(list(ordinary_defects([x % 9 for x in p], result.k)))
                currents.append(result.k)
                for goal in (result.q, result.y):
                    n += int(str(n)[::-1])
                    s = str(n)
                    self.assertNotEqual(s, s[::-1])
                    self.assertEqual([int(x)+int(y) for x, y in zip(s, s[::-1])], goal)
                p = result.y
            self.assertEqual(p, wrap(a, center(t+1)))
        self.assertEqual(advance(initial, currents), [x % 9 for x in p])
        self.assertEqual(requirement(86)[0], 1)
        self.assertEqual(a[-1], 4)
        with self.assertRaisesRegex(ValueError, "polarity"):
            cap(a, 86)
        for _ in range(4):
            p = column_step(p)
        m = len(p)//2
        self.assertEqual(p[m-3:m+4], [8, 4, 10, 14, 10, 4, 8])
        self.assertNotEqual(p[m-3:m+4], center(87))

    def test_scaled_family(self):
        self.assertEqual(len(replay(2, as_integer=True)), 709)


if __name__ == "__main__":
    unittest.main()
