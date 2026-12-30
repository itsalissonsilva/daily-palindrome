import Continuum.BoxRules
namespace Continuum

/-- Necessary inequalities for propagating independent interval widths
    with a common growth bit, allowing further outward rounding. -/
structure Spreads (w : Nat → Nat) (d : Nat → Nat → Nat) : Prop where
  step : ∀ t, w t ≤ w (t+1) ∧ w (t+1) ≤ w t + 1
  large : ∀ b, ∃ t ≥ b, b ≤ w t
  level : ∀ b, ∃ t ≥ b, w (t+1) = w t
  stays : ∀ t i, i < w t → min 9 (d t i) ≤ d (t+1) i
  moves : ∀ t i, i < w t → min 9 (d t i) ≤ d (t+1) (i+(w (t+1)-w t))
  doubles : ∀ t i, i < w t → w (t+1) = w t → 2*min 9 (d t i) ≤ d (t+1) i

namespace Spreads
variable {w : Nat → Nat} {d : Nat → Nat → Nat}

theorem mono (h : Spreads w d) {s t : Nat} (le : s ≤ t) : w s ≤ w t := by
  induction t with
  | zero => simp [show s = 0 by omega]
  | succ t ih =>
    by_cases e : s = t+1
    · simp [e]
    exact Nat.le_trans (ih (by omega)) (h.step _).1

theorem persist (h : Spreads w d) (i s t b : Nat) (le : s ≤ t) (fit : i < w s)
    (hot : b ≤ d s i) (limit : b ≤ 9) : b ≤ d t i := by
  induction t with
  | zero => rwa [show 0 = s by omega]
  | succ t ih =>
    by_cases e : s = t+1
    · rwa [← e]
    have lt : s ≤ t := by omega
    have := h.stays t i (Nat.lt_of_lt_of_le fit (h.mono lt))
    have := ih lt
    omega

theorem amplify (h : Spreads w d) {i s b : Nat} (fit : i < w s)
    (hot : b ≤ d s i) (limit : b ≤ 9) :
    ∃ t, i < w t ∧ 2*b ≤ d t i := by
  obtain ⟨t,le,eq⟩ := h.level s
  have ht := Nat.lt_of_lt_of_le fit (h.mono le)
  have := h.persist i s t b le fit hot limit
  have := h.doubles t i ht eq
  exact ⟨t+1,by omega,by omega⟩

theorem front (h : Spreads w d) {i s : Nat} (fit : i < w s)
    (hot : 9 ≤ d s i) (t : Nat) (le : s ≤ t) :
    ∀ j, i ≤ j → j ≤ i+(w t-w s) → 9 ≤ d t j := by
  induction t with
  | zero =>
    intro j lo hi
    have : s = 0 := by omega
    subst s
    rwa [show j = i by omega]
  | succ t ih =>
    intro j lo hi
    by_cases e : s = t+1
    · subst s
      rwa [show j = i by omega]
    have lt : s ≤ t := by omega
    have := h.mono lt
    have := h.step t
    by_cases b : j ≤ i+(w t-w s)
    · have := ih lt j lo b
      have := h.stays t j (by omega)
      omega
    have prev := ih lt (j-1) (by omega) (by omega)
    have mov := h.moves t (j-1) (by omega)
    rw [show j-1+(w (t+1)-w t) = j by omega] at mov
    omega

end Spreads

/-- If any coordinate is uncertain, some later row has so many full
    intervals that even maximal credit everywhere else cannot pay. -/
theorem decimal_spread_limit {w : Nat → Nat} {d : Nat → Nat → Nat}
    (h : Spreads w d) {s i : Nat} (fit : i < w s) (lo : 0 < d s i) :
    ∃ t l r, s ≤ t ∧ l ≤ r ∧ r ≤ w t ∧
      (∀ j, l ≤ j → j < r → 18 ≤ d t j) ∧ 182*(w t-(r-l)) ≤ 20*w t := by
  obtain ⟨t1,a,b⟩ := h.amplify fit (show 1 ≤ d s i from lo) (by decide)
  obtain ⟨t2,c,e⟩ := h.amplify a b (by decide)
  obtain ⟨t3,f,g⟩ := h.amplify c e (by decide)
  obtain ⟨u,p,q⟩ := h.amplify f g (by decide)
  obtain ⟨v,hv,z⟩ := h.large (10*w u + u + s)
  obtain ⟨t,ht,same⟩ := h.level v
  have := h.mono ht
  have := h.mono (show u ≤ t by omega)
  refine ⟨t+1,i,i+(w t-w u)+1,by omega,by omega,by omega,?_,by omega⟩
  intro j j1 j2
  have := h.front p (by omega) t (by omega) j j1 (by omega)
  have := h.doubles t j (by omega) same
  omega

end Continuum
