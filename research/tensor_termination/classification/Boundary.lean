import Std

namespace Boundary

variable {V : Type}

inductive Walk (E : V → V → Prop) : V → Nat → Prop where
  | empty (v) : Walk E v 0
  | step {v w n} : E v w → Walk E w n → Walk E v (n+1)

theorem bound {E : V → V → Prop} (h : V → Nat)
    (dec : ∀ v w, E v w → h w < h v)
    {v n} (a : Walk E v n) : n ≤ h v := by
  induction a with
  | empty => exact Nat.zero_le _
  | @step v w n e _ ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (dec v w e))

theorem smallest (P : Nat → Prop) (N : Nat) (a : P N) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, p⟩ := h
      exact ih j hj p
    · refine ⟨n, a, ?_⟩
      intro k pk
      exact Nat.le_of_not_gt (fun hlt => h ⟨k, hlt, pk⟩)

theorem nilpotent_iff (E : V → V → Prop) (N : Nat) :
    (∀ v, ¬ Walk E v N) ↔
    ∃ h : V → Nat, (∀ v, h v < N) ∧ (∀ v w, E v w → h w < h v) := by
  classical
  constructor
  · intro no
    have ex (v : V) := smallest (fun n => ¬ Walk E v n) N (no v)
    let m (v : V) := Classical.choose (ex v)
    have spec (v : V) : (¬ Walk E v (m v)) ∧ ∀ k, (¬ Walk E v k) → m v ≤ k :=
      Classical.choose_spec (ex v)
    have pos (v : V) : m v ≠ 0 := by
      have h : ¬ Walk E v (m v) := (spec v).1
      intro hv
      rw [hv] at h
      exact h (.empty v)
    refine ⟨fun v => m v - 1, ?_, ?_⟩
    · intro v
      have hv : m v ≤ N := (spec v).2 N (no v)
      have := pos v
      change m v - 1 < N
      omega
    · intro v w e
      have zv := pos v
      have zw := pos w
      have cut : ¬ Walk E w (m v - 1) := by
        intro tail
        have path : Walk E v (m v - 1 + 1) := .step e tail
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m v)] at path
        exact (spec v).1 path
      have h : m w ≤ m v - 1 := (spec w).2 _ cut
      change m w - 1 < m v - 1
      omega
  · rintro ⟨h, top, dec⟩ v a
    exact Nat.not_le_of_lt (top v) (bound h dec a)

inductive Paid (R : V → V → Nat → Prop) : V → V → Nat → Prop where
  | nil (v) : Paid R v v 0
  | next {x y z c d} : R x y c → Paid R y z d → Paid R x z (c+d)

theorem paid_bound {R : V → V → Nat → Prop} (w : V → Nat)
    (localBound : ∀ x y c, R x y c → c + w y ≤ w x)
    {x y t} (path : Paid R x y t) : t + w y ≤ w x := by
  induction path with
  | nil => simp
  | @next x y z c d e _ ih =>
    have := localBound x y c e
    omega

def delay : List Bool → List Bool
  | [] => []
  | [_] => [true]
  | a :: b :: xs => true :: true :: (a :: b :: xs).take xs.length

def gate : List Bool → List Bool
  | false :: false :: xs => false :: true :: delay xs
  | xs => xs

theorem gate_idempotent (xs : List Bool) : gate (gate xs) = gate xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases a
    · cases xs with
      | nil => rfl
      | cons b xs => cases b <;> rfl
    · rfl

end Boundary
