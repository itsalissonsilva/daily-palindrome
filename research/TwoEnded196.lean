import Continuum.Settlement

namespace Continuum.TwoEnded

open RA EnergySearch FoldInverse WidthReturn Settlement

abbrev Relation := List Nat → List Nat → Nat → Prop

def Covers (R : Relation) : Prop :=
  ∀ y t, 0 < y → Free (row y) → R (row (decimalOrbit 196 2115)) (row y) t

/-- A cut can depend on the endpoints. Its right side covers every possible
    intermediate integer whose subsequent row agrees with the target. -/
def Cuts (K : Nat) (R : Relation) : Prop :=
  ∀ x y t, 0 < x → 0 < y → R (row x) (row y) t →
    (t ≤ K ∧ row (decimalOrbit x t) ≠ row y) ∨
    ∃ i j, i ≤ K ∧ j ≤ K ∧ 0 < i+j ∧ i+j ≤ t ∧
      ∀ z, 0 < z → row (decimalOrbit z j) = row y →
        R (row (decimalOrbit x i)) (row z) (t-(i+j))

theorem exclude {K : Nat} {R : Relation} (cut : Cuts K R) (x y t : Nat)
    (px : 0 < x) (py : 0 < y) (marked : R (row x) (row y) t) :
    row (decimalOrbit x t) ≠ row y := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    rcases cut x y t px py marked with short | ⟨i,j,_,_,pos,fit,trim⟩
    · exact short.2
    intro hit
    have hz := (span x (t-j) px).1
    have last : row (decimalOrbit (decimalOrbit x (t-j)) j) = row y := by
      rw [join, show t-j+j=t by omega]
      exact hit
    apply ih (t-(i+j)) (by omega) _ _ (span x i px).1 hz (trim _ hz last)
    rw [join, show i+(t-(i+j))=t-j by omega]

theorem avoidance {K : Nat} {R : Relation} (cover : Covers R) (cut : Cuts K R) :
    Avoids 196 := by
  have pa := (span 196 2115 (by decide)).1
  apply anchor_iff.mpr
  apply (family_iff _ pa).mp
  apply (avoids_iff _ pa).mpr
  intro t f
  have py := (span _ t pa).1
  exact exclude cut _ _ t pa py (cover _ t py f) rfl

theorem same_future {x y : Nat} (e : row x = row y) (d : Nat) :
    row (decimalOrbit x d) = row (decimalOrbit y d) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    have h : reverseAdd (decimalOrbit x d) = reverseAdd (decimalOrbit y d) := by
      rw [← decimal_mirror_add_correct, ← decimal_mirror_add_correct]
      unfold row at ih
      rw [ih]
    exact congrArg row h

/-- The unrestricted relation characterizes avoidance. The open problem is
    to find a description with independently checkable coverage and cuts. -/
theorem characterization :
    Avoids 196 ↔ ∃ R : Relation, Covers R ∧ Cuts 1 R := by
  constructor
  · intro safe
    let R : Relation := fun a b t =>
      ∀ n, row n = a → row (decimalOrbit n t) ≠ b
    refine ⟨R, ?_, ?_⟩
    · intro y t _ f n e hit
      have h := restart ((avoids_iff 196 (by decide)).mp safe) 2115 t
      apply h
      rw [← same_future e t, hit]
      exact f
    · intro x y t _ _ marked
      by_cases small : t ≤ 1
      · exact .inl ⟨small, marked x rfl⟩
      right
      refine ⟨1,1,by decide,by decide,by omega,by omega,?_⟩
      intro z _ last n e middle
      apply marked x rfl
      have m : row (decimalOrbit x (t-1)) = row z := by
        rw [← middle, same_future e, join, show 1+(t-(1+1))=t-1 by omega]
      rw [← last, ← same_future m, join, show t-1+1=t by omega]
  · rintro ⟨_, cover, cut⟩
    exact avoidance cover cut

#print axioms exclude
#print axioms avoidance
#print axioms characterization

end Continuum.TwoEnded
