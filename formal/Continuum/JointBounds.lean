import Continuum.ExteriorDecision

namespace Continuum.JointBounds

/-- Arithmetic of the unrooted family. The digit inductions supplying
    the hypotheses are given separately in the research note. -/
theorem left_edge (d g stay bad : Nat)
    (steps : g+stay ≤ d) (rare : 3*bad ≤ d+2)
    (account : d ≤ g+2*stay+bad+1) :
    6*(3+d-stay) ≤ 24+4*d+3*g := by omega

theorem core_energy (w edge i g c : Nat) (large : 10000 ≤ w)
    (band : 1000*edge = 435*w) (short : 1000*i ≤ 23*w)
    (fast : 2*g ≤ i+3) (count : g ≤ i)
    (core : 182*(w+g-2*(edge+g+(i-g)/4+1)) ≤ c) :
    20*(w+g) < c := by omega

theorem all_lags (w edge d g l c : Nat) (large : 10000 ≤ w)
    (band : 1000*edge = 435*w) (short : 1000*d ≤ 23*w)
    (count : g ≤ d) (bound : 6*l ≤ 24+4*d+3*g)
    (outside : c ≤ 182*(l + (45*(w+g)/100 - (edge-d+g)))) :
    c < 10*(w+g) := by omega

end Continuum.JointBounds
