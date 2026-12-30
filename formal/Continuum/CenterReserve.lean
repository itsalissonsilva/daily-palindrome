import Continuum.InsideCredit

namespace Continuum
open InsideCredit Residual FoldInverse EnergySearch Bands
namespace CenterReserve

def full (p : List Nat) := (p.filter (· == 18)).length

theorem mass (p : List Nat) : 180*full p ≤ score p := by
  induction p with
  | nil => simp [full,score]
  | cons a p ih =>
    unfold score full at ih ⊢
    by_cases h : a = 18
    · subst a
      have w : weight 18 = 180 := by decide
      simp only [List.filter_cons,beq_self_eq_true,ite_true,List.length_cons,List.map_cons,
        List.sum_cons,w]
      omega
    simp [h]
    omega

/-- Pure count test for the protected core of the joint control family.
    The bounds on its size and width are separate hypotheses. -/
theorem enough (w edge i g a b : Nat) (n : Nat) (pos : 0 < n)
    (large : 10000 ≤ w) (band : 1000*edge = 435*w) (short : 1000*i ≤ 23*w)
    (fast : 2*g ≤ i+3) (count : g ≤ i) (len : (row n).length = w+g)
    (core : w+g-2*(edge+g+(i-g)/4+1) ≤ full (middle (row n) b)) :
    20*(row n).length < known (row n) a b := by
  have s := mass (middle (row n) b)
  have e := estimate_le n b a pos
  unfold estimate at e
  omega

end CenterReserve
end Continuum
