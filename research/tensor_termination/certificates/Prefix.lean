import Std

/- Any alphabet with a zero digit. Words run from low to high.
   A nonempty all-zero word already has value zero. -/

namespace Prefix

variable {D : Type}

def step (rule : D → List D) : List D → List D
  | [] => []
  | d :: s => rule d ++ s

def run (rule : D → List D) (s : List D) : Nat → List D
  | 0 => s
  | k+1 => step rule (run rule s k)

def cost (w : D → Nat) (s : List D) : Nat := (s.map w).sum

def val (q : Nat) (digit : D → Nat) : List D → Nat
  | [] => 0
  | d :: s => digit d + q * val q digit s

theorem val_append (q : Nat) (digit : D → Nat) (s t : List D) :
    val q digit (s ++ t) = val q digit s + q ^ s.length * val q digit t := by
  induction s with
  | nil => simp [val]
  | cons d s ih =>
    simp only [List.cons_append, val, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    rw [← Nat.mul_assoc, Nat.mul_comm q (q ^ s.length)]

theorem decrease (rule : D → List D) (w : D → Nat)
    (hw : ∀ d, cost w (rule d) < w d) (s : List D) (hs : s ≠ []) :
    cost w (step rule s) < cost w s := by
  cases s with
  | nil => contradiction
  | cons d t =>
    simpa [step, cost] using Nat.add_lt_add_right (hw d) (cost w t)

theorem reaches_zero (q : Nat) (digit : D → Nat) (rule : D → List D) (w : D → Nat)
    (hw : ∀ d, cost w (rule d) < w d) (s : List D) :
    val q digit (run rule s (cost w s)) = 0 := by
  have decay : ∀ k, cost w (run rule s k) ≤ cost w s - k := by
    intro k
    induction k with
    | zero => simp [run]
    | succ k ih =>
      rw [run]
      by_cases h : run rule s k = []
      · simp [h, step, cost]
      · have hlt := decrease rule w hw _ h
        omega
  have le := decay (cost w s)
  by_cases h : run rule s (cost w s) = []
  · simp [h, val]
  · have hlt := decrease rule w hw _ h
    omega

def trapped (bad : D → Prop) (s : List D) : Prop := ∃ d ∈ s, bad d

theorem avoids_zero (q : Nat) (hq : 0 < q) (digit : D → Nat)
    (rule : D → List D) (bad : D → Prop)
    (positive : ∀ d, bad d → 0 < digit d)
    (closed : ∀ d, bad d → trapped bad (rule d))
    (s : List D) (hs : trapped bad s) (k : Nat) :
    0 < val q digit (run rule s k) := by
  have keep (t : List D) (h : trapped bad t) : trapped bad (step rule t) := by
    obtain ⟨i, hi, hib⟩ := h
    cases t with
    | nil => simp at hi
    | cons d t =>
      rw [step]
      rcases List.mem_cons.mp hi with rfl | rest
      · obtain ⟨j, hj, hjb⟩ := closed i hib
        exact ⟨j, List.mem_append_left _ hj, hjb⟩
      · exact ⟨i, List.mem_append_right _ rest, hib⟩
  have safe : trapped bad (run rule s k) := by
    induction k with
    | zero => exact hs
    | succ k ih => exact keep _ ih
  suffices ∀ t, trapped bad t → 0 < val q digit t from this _ safe
  intro t
  induction t with
  | nil => simp [trapped]
  | cons d t ih =>
    rintro ⟨i, hi, hib⟩
    rw [val]
    rcases List.mem_cons.mp hi with rfl | rest
    · exact Nat.add_pos_left (positive i hib) _
    · exact Nat.add_pos_right _ (Nat.mul_pos hq (ih ⟨i, rest, hib⟩))

#print axioms val_append
#print axioms reaches_zero
#print axioms avoids_zero
end Prefix
