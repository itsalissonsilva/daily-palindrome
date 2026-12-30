import Continuum.EndpointTest

namespace Continuum
open RA EnergySearch FoldInverse
namespace WidthReturn

def Grows (x : Nat) := width (reverseAdd x) = width x+1

/-- From a pre-growth input x, grow once and then stay k times. -/
def Block (x k z : Nat) := Grows x ∧ Stays (reverseAdd x) k ∧
  z = decimalOrbit (reverseAdd x) k ∧ Grows z

theorem unchanged (y k : Nat) (st : Stays y k) :
    width (decimalOrbit y k) = width y := by
  induction k with
  | zero => rfl
  | succ k ih => exact (st k (by omega)).trans (ih fun i h => st i (by omega))

theorem bound (y k : Nat) (pos : 0 < y) (st : Stays y k) : k ≤ 4 := by
  have h := (span y k pos).2.2
  have w := unchanged _ _ st
  have b := (bounds (outer (decimalOrbit y k))).2
  omega

theorem next_growth (y : Nat) (pos : 0 < y) :
    ∃ k, Stays y k ∧ Grows (decimalOrbit y k) := by
  apply Classical.byContradiction
  intro no
  have h (k : Nat) : Stays y k := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases e : i = k
      · subst i
        have b : ¬ Grows (decimalOrbit y k) := fun g => no ⟨k,ih,g⟩
        obtain ⟨g,l,s⟩ := DepthFamily.delta _ (span y k pos).1
        unfold Grows at b
        rw [decimalOrbit]
        omega
      exact ih _ (by omega)
  have := bound y 5 pos (h 5)
  omega

theorem block_size (x k z : Nat) (pos : 0 < x) (b : Block x k z) :
    0 < z ∧ width z = width x+1 ∧ k ≤ 4 := by
  obtain ⟨g,s,rfl,_⟩ := b
  have p : 0 < reverseAdd x := by unfold reverseAdd; omega
  exact ⟨(span _ k p).1,(unchanged _ _ s).trans g,bound _ _ p s⟩

theorem growth_safe (x : Nat) (pos : 0 < x) (g : Grows x) : ¬ Free (row x) := by
  obtain ⟨⟨r⟩,_,sym,_⟩ := real_run x pos
  intro f
  have z := ((free_iff r sym).mp f).2
  have sz := r.size
  rw [z,pairs_length] at sz
  unfold Grows width at g
  omega

theorem join (n i j : Nat) :
    decimalOrbit (decimalOrbit n i) j = decimalOrbit n (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg reverseAdd ih

/-- Absolute time and the entire endpoint remain available to the invariant. -/
def Closed (I : Nat → Nat → Prop) := ∀ t x k z, 0 < x → I t x → Block x k z →
  Test (reverseAdd x) k z ∧ I (t+1+k) z

theorem all_safe (I : Nat → Nat → Prop) (closed : Closed I) (d t x : Nat)
    (pos : 0 < x) (g : Grows x) (inv : I t x) : ¬ Free (row (decimalOrbit x d)) := by
  induction d using Nat.strongRecOn generalizing t x with
  | ind d ih =>
    cases d with
    | zero => exact growth_safe x pos g
    | succ d =>
      have p : 0 < reverseAdd x := by unfold reverseAdd; omega
      obtain ⟨k,s,gz⟩ := next_growth _ p
      let z := decimalOrbit (reverseAdd x) k
      have b : Block x k z := ⟨g,s,rfl,gz⟩
      obtain ⟨test,iz⟩ := closed _ _ _ _ pos inv b
      obtain ⟨pz,_,lim⟩ := block_size _ _ _ pos b
      rw [Nat.add_comm d 1,← join]
      change ¬ Free (row (decimalOrbit (reverseAdd x) d))
      by_cases lt : d < k
      · exact (decimal_endpoint_test _ k p s lim).mp test d lt
      have h := ih (d-k) (by omega) _ _ pz gz iz
      unfold z at h
      rw [join,show k+(d-k) = d by omega] at h
      exact h

end WidthReturn
open WidthReturn

theorem decimal_width_return (x : Nat) (pos : 0 < x) (g : Grows x) :
    ∃ k z, Block x k z ∧ width z = width x+1 ∧ k ≤ 4 ∧
      (Test (reverseAdd x) k z ↔ Safe (reverseAdd x) k) := by
  have p : 0 < reverseAdd x := by unfold reverseAdd; omega
  obtain ⟨k,s,gz⟩ := next_growth _ p
  have b := bound _ _ p s
  exact ⟨k,_,⟨g,s,rfl,gz⟩,(unchanged _ _ s).trans g,b,decimal_endpoint_test _ _ p s b⟩

/-- The two hypotheses are proof obligations. No invariant is assumed to exist. -/
theorem decimal_width_induction (I : Nat → Nat → Prop)
    (base : I 1 887) (closed : Closed I) :
    ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  intro t pt pal
  obtain ⟨d,f⟩ := FirstDepth.first_of_hit t pt pal
  have h := (decimal_first_depth d f).1
  have b := all_safe I closed (d-1) 1 887 (by decide) (by unfold Grows; decide +kernel) base
  rw [show 887 = decimalOrbit 196 1 by decide +kernel,shift,show 1+(d-1)=d by omega] at b
  exact b f.1

end Continuum

#print axioms Continuum.decimal_width_return
#print axioms Continuum.decimal_width_induction
