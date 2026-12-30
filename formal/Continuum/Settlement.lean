import Continuum.WidthReturn

namespace Continuum.Settlement
open RA EnergySearch FoldInverse WidthReturn

def Avoids (n : Nat) : Prop :=
  ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit n t)

def Survives (n : Nat) : Prop :=
  ∀ i, ¬ Free (row (decimalOrbit n i))

/-- A special overflow hit leaves a free row at the time of the hit. -/
theorem avoids_iff (n : Nat) (pos : 0 < n) : Avoids n ↔ Survives n := by
  constructor
  · intro h i f
    exact h (i+1) (by omega)
      ((decimal_palindrome_criterion _ (span n i pos).1).mpr (.inl f))
  · rintro h (_ | i) ht pal
    · omega
    have p := (span n i pos).1
    rcases (decimal_palindrome_criterion _ p).mp pal with f | s
    · exact h i f
    · exact h (i+1) (FirstDepth.special _ p s)

theorem restart {n : Nat} (h : Survives n) (k : Nat) :
    Survives (decimalOrbit n k) := by
  intro i
  rw [join]
  exact h (k+i)

theorem same_row {x y : Nat} (e : row x = row y) (h : Survives x) :
    Survives y := by
  have eq : reverseAdd x = reverseAdd y := by
    rw [← decimal_mirror_add_correct, ← decimal_mirror_add_correct]
    unfold row at e
    rw [e]
  rintro (_ | i)
  · change ¬ Free (row y)
    rw [← e]
    exact h 0
  · rw [Nat.add_comm, ← join]
    change ¬ Free (row (decimalOrbit (reverseAdd y) i))
    rw [← eq]
    exact restart h 1 i

/-- The return time can depend on the whole row. Safe checks inputs 0 through d-1. -/
def Returns (L : List Nat → Prop) : Prop :=
  ∀ x, 0 < x → L (row x) →
    ∃ d, 0 < d ∧ Safe x d ∧ L (row (decimalOrbit x d))

theorem family_iff (n : Nat) (pos : 0 < n) :
    Avoids n ↔ ∃ L, L (row n) ∧ Returns L := by
  rw [avoids_iff n pos]
  constructor
  · intro h
    refine ⟨fun r => ∃ y, row y = r ∧ Survives y, ⟨n,rfl,h⟩, ?_⟩
    rintro x _ ⟨y,e,hy⟩
    have hx := same_row e hy
    exact ⟨1, by decide, fun i _ => hx i, decimalOrbit x 1, rfl, restart hx 1⟩
  · rintro ⟨L,base,step⟩ i
    induction i using Nat.strongRecOn generalizing n with
    | ind i ih =>
      obtain ⟨d,hd,safe,mem⟩ := step n pos base
      by_cases lt : i < d
      · exact safe i lt
      have tail := ih (i-d) (by omega) _ (span n d pos).1 mem
      rw [join, show d+(i-d) = i by omega] at tail
      exact tail

/-- Starting beyond the last free row supplies a possibly different seed. -/
theorem existence_iff :
    (∃ n, 0 < n ∧ Avoids n) ↔
    ∃ n, 0 < n ∧ ∃ k, ∀ t, k ≤ t → ¬ Free (row (decimalOrbit n t)) := by
  constructor
  · rintro ⟨n,p,h⟩
    exact ⟨n,p,0,fun t _ => (avoids_iff n p).mp h t⟩
  · rintro ⟨n,p,k,h⟩
    have q := (span n k p).1
    refine ⟨_,q,(avoids_iff _ q).mpr ?_⟩
    intro i
    rw [join]
    exact h _ (by omega)

theorem termination_iff :
    (∀ n, 0 < n → ∃ t, 0 < t ∧ IsPalindrome 10 (decimalOrbit n t)) ↔
    ∀ n, 0 < n → ∀ k, ∃ t, k ≤ t ∧ Free (row (decimalOrbit n t)) := by
  constructor
  · intro hits n p k
    apply Classical.byContradiction
    intro no
    obtain ⟨m,q,h⟩ := existence_iff.mpr ⟨n,p,k,fun t ht f => no ⟨t,ht,f⟩⟩
    obtain ⟨t,ht,pal⟩ := hits m q
    exact h t ht pal
  · intro free n p
    obtain ⟨i,_,f⟩ := free n p 0
    exact ⟨i+1,by omega,(decimal_palindrome_criterion _ (span n i p).1).mpr (.inl f)⟩

/-- Arbitrarily long safe runs suffice when the initial seeds have one common bound. -/
theorem bounded_iff (b : Nat) :
    (∃ n, 0 < n ∧ n ≤ b ∧ Avoids n) ↔
    ∀ d, ∃ n, 0 < n ∧ n ≤ b ∧ Safe n d := by
  constructor
  · rintro ⟨n,p,small,h⟩ d
    exact ⟨n,p,small,fun i _ => (avoids_iff n p).mp h i⟩
  · intro runs
    induction b with
    | zero =>
      obtain ⟨n,p,small,_⟩ := runs 1
      omega
    | succ b ih =>
      by_cases h : Survives (b+1)
      · exact ⟨b+1,by omega,Nat.le_refl _,(avoids_iff _ (by omega)).mpr h⟩
      obtain ⟨i,f⟩ : ∃ i, Free (row (decimalOrbit (b+1) i)) := by
        apply Classical.byContradiction
        exact fun no => h fun i f => no ⟨i,f⟩
      suffices shorter : ∀ d, ∃ n, 0 < n ∧ n ≤ b ∧ Safe n d by
        obtain ⟨n,p,small,a⟩ := ih shorter
        exact ⟨n,p,by omega,a⟩
      intro d
      obtain ⟨n,p,small,s⟩ := runs (d+i+1)
      have ne : n ≠ b+1 := by
        rintro rfl
        exact s i (by omega) f
      exact ⟨n,p,by omega,fun j hj => s j (by omega)⟩

theorem anchor_iff :
    Avoids 196 ↔ ∃ L, L (row (decimalOrbit 196 2115)) ∧ Returns L := by
  have p := (span 196 2115 (by decide)).1
  rw [← family_iff _ p, avoids_iff _ p]
  constructor
  · exact fun h => restart ((avoids_iff 196 (by decide)).mp h) 2115
  · intro h t ht pal
    obtain ⟨d,f⟩ := FirstDepth.first_of_hit t ht pal
    have hd := (decimal_first_depth d f).1
    have s := h (d-2115)
    rw [join, show 2115+(d-2115) = d by omega] at s
    exact s f.1

theorem least_iff :
    Avoids 196 ↔ Avoids 196 ∧ ∀ n, 0 < n → Avoids n → 196 ≤ n := by
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  intro n p hn
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨i,hi,_,pal⟩ := decimal_hits_below_196.1 n p lt
  exact hn i hi pal

end Continuum.Settlement

#print axioms Continuum.Settlement.family_iff
#print axioms Continuum.Settlement.existence_iff
#print axioms Continuum.Settlement.termination_iff
#print axioms Continuum.Settlement.bounded_iff
#print axioms Continuum.Settlement.anchor_iff
#print axioms Continuum.Settlement.least_iff
