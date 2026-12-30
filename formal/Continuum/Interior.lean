import Std

/- On a region with zero carries during every stay, a growth forms sums
   of adjacent codes. A stay doubles and the next code folds at 9.
   We choose coordinates in which the two parents are j and j+1. -/
namespace Continuum.Interior

def Fold (q y : Int) : Prop :=
  0 ≤ q ∧ q ≤ 9 ∧ ((q ≤ 4 ∧ y = 2*q) ∨ (5 ≤ q ∧ y = 2*q - 9))

def Plane (x : Int → Int → Int) : Prop :=
  ∀ t j, Fold (x t j + x t (j+1)) (x (t+1) j)

variable {x : Int → Int → Int}

theorem bounds (p : Plane x) (t j : Int) : 0 ≤ x t j ∧ x t j ≤ 9 := by
  have h := p (t-1) j
  rw [Int.sub_add_cancel] at h
  unfold Fold at h
  omega

theorem adjacent (p : Plane x) (t j : Int) : x t j + x t (j+1) ≤ 8 := by
  have h := p t j
  have a := p (t+1) (j-1)
  rw [Int.sub_add_cancel] at a
  have b := p (t+1) j
  have c := p (t+2) (j-1)
  rw [Int.sub_add_cancel] at c
  have ha := bounds p (t+1) (j-1)
  have hb := bounds p (t+1) (j+1)
  have ht : t+1+1 = t+2 := by omega
  rw [ht] at a b
  unfold Fold at *
  omega

def Positive (x : Int → Int → Int) : Prop := ∀ t j, 1 ≤ x t j

theorem noTwo (p : Plane x) (pos : Positive x) (t j : Int) : x t j ≠ 2 := by
  have h := p (t-1) j
  rw [Int.sub_add_cancel] at h
  have a := pos (t-1) j
  have b := pos (t-1) (j+1)
  unfold Fold at h
  omega

theorem small (p : Plane x) (pos : Positive x) (t j : Int) : x t j ≤ 5 := by
  have a := adjacent p t (j-1)
  rw [Int.sub_add_cancel] at a
  have b := adjacent p t j
  have c := adjacent p (t+1) (j-1)
  rw [Int.sub_add_cancel] at c
  have l := pos t (j-1)
  have r := pos t (j+1)
  have u := p t (j-1)
  rw [Int.sub_add_cancel] at u
  have v := p t j
  unfold Fold at u v
  omega

theorem seven (p : Plane x) (pos : Positive x) (t j : Int) :
    x t j + x t (j+1) ≤ 7 := by
  have h := p t j
  have a := adjacent p t j
  have b := small p pos (t+1) j
  unfold Fold at h
  omega

theorem alphabet (p : Plane x) (pos : Positive x) (t j : Int) :
    x t j = 1 ∨ x t j = 3 ∨ x t j = 4 := by
  have h := p (t-1) j
  rw [Int.sub_add_cancel] at h
  have lo := pos t j
  have hi := small p pos t j
  have ne := noTwo p pos t j
  suffices x t j ≠ 5 by omega
  intro eq
  have l := small p pos (t-1) j
  have r := small p pos (t-1) (j+1)
  have nl := noTwo p pos (t-1) j
  have nr := noTwo p pos (t-1) (j+1)
  have a := seven p pos t (j-1)
  rw [Int.sub_add_cancel] at a
  have b := seven p pos t j
  have u := p (t-1) (j-1)
  rw [Int.sub_add_cancel, Int.sub_add_cancel] at u
  have v := p (t-1) (j+1)
  rw [Int.sub_add_cancel] at v
  have vl := pos (t-1) (j-1)
  have vr := pos (t-1) (j+1+1)
  have nvl := noTwo p pos (t-1) (j-1)
  have nvr := noTwo p pos (t-1) (j+1+1)
  have sl := adjacent p (t-1) (j-1)
  rw [Int.sub_add_cancel] at sl
  have sr := adjacent p (t-1) (j+1)
  unfold Fold at h u v
  omega

theorem edge (p : Plane x) (pos : Positive x) (t j : Int) :
    (x t j = 3 ∧ x t (j+1) = 3 ∧ x (t+1) j = 3) ∨
    (x t j = 4 ∧ x t (j+1) = 1 ∧ x (t+1) j = 1) ∨
    (x t j = 1 ∧ x t (j+1) = 4 ∧ x (t+1) j = 1) ∨
    (x t j = 1 ∧ x t (j+1) = 1 ∧ x (t+1) j = 4) := by
  have a := alphabet p pos t j
  have b := alphabet p pos t (j+1)
  have c := alphabet p pos (t+1) j
  have h := p t j
  unfold Fold at h
  omega

theorem noTriple (p : Plane x) (pos : Positive x) (t j : Int) :
    ¬ (x t j = 1 ∧ x t (j+1) = 1 ∧ x t (j+1+1) = 1) := by
  have a := edge p pos t j
  have b := edge p pos t (j+1)
  have c := edge p pos (t+1) j
  omega

theorem triples (p : Plane x) (pos : Positive x) (t j : Int) :
    (x t j = 3 ∧ x t (j+1) = 3 ∧ x t (j+1+1) = 3) ∨
    (x t j + x t (j+1) + x t (j+1+1) = 6 ∧ x (t+1) j = x t (j+1+1)) := by
  have a := edge p pos t j
  have b := edge p pos t (j+1)
  have c := edge p pos t (j+1+1)
  have d := noTriple p pos t j
  have e := noTriple p pos (t+1) j
  omega

end Continuum.Interior

#print axioms Continuum.Interior.triples
