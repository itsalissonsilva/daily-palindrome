import Continuum.SplitBound
namespace Continuum
open RA Inherit EnergySearch Deficit

namespace Reset

/-- Position just after the last non-nine, or zero. -/
def cut (w : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if digit w i = 9 then cut w i else i+1

def nines (w : List Nat) := w.length - cut w w.length

theorem spec (w : List Nat) (k : Nat) :
    cut w k ≤ k ∧
    (0 < cut w k → digit w (cut w k - 1) ≠ 9) ∧
    ∀ i, cut w k ≤ i → i < k → digit w i = 9 := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [cut]
    split
    · refine ⟨by omega,ih.2.1,?_⟩
      intro i lo hi
      by_cases h : i = k
      · subst i; assumption
      exact ih.2.2 i lo (by omega)
    · exact ⟨by omega,by simpa,by intros; omega⟩

theorem before (w : List Nat) {u i : Nat} (bit : u ≤ 1) (h : i ≤ nines w) :
    hi w u i = u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (digit w (w.length-1-i) + hi w u i)/10 = u
    have a := spec w w.length
    rw [ih (by omega), a.2.2 _ (by unfold nines at h; omega) (by unfold nines at h; omega)]
    omega

theorem bit (w : List Nat) (b : bounded w) (i : Nat) (le : i ≤ w.length) :
    hi w 0 i ≤ 1 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    change (digit w (w.length-1-i) + hi w 0 i)/10 ≤ 1
    have := b (w.length-1-i) (by omega)
    have := ih (by omega)
    omega

theorem after (w : List Nat) (b : bounded w) (i : Nat) (lt : nines w < i) (le : i ≤ w.length) :
    hi w 0 i = hi w 1 i := by
  induction i with
  | zero => omega
  | succ i ih =>
    change (digit w (w.length-1-i)+hi w 0 i)/10 = (digit w (w.length-1-i)+hi w 1 i)/10
    by_cases h : nines w < i
    · rw [ih h (by omega)]
    have a := spec w w.length
    have e : w.length-1-i = cut w w.length-1 := by unfold nines at *; omega
    rw [e,before w (by decide) (by omega),before w (by decide) (by omega)]
    have nz := a.2.1 (by unfold nines at *; omega)
    -- The previous two carries first coalesce at a non-nine decimal sum.
    have lim : digit w (cut w w.length-1) ≤ 18 := by
      exact b _ (by omega)
    omega

private theorem prefixLength (a b : List Nat) (n : Nat) (le : n ≤ a.length)
    (size : a.length = b.length)
    (same : ∀ i, i < n → digit a i = digit b i)
    (diff : n < a.length → digit a n ≠ digit b n) : Probe.agree a b = n := by
  induction n generalizing a b with
  | zero =>
    cases a with
    | nil => simp [Probe.agree]
    | cons x a =>
      cases b with
      | nil => simp at size
      | cons y b =>
        have h : x ≠ y := diff (by simp)
        simp [Probe.agree,h]
  | succ n ih =>
    cases a with
    | nil => simp at le
    | cons x a =>
      cases b with
      | nil => simp at size
      | cons y b =>
        have h : x = y := same 0 (by omega)
        subst y
        simp only [List.length_cons] at le size
        rw [Probe.agree, ite_eq_left rfl, ih a b (by omega) (by omega)]
        · exact fun i hi => same (i+1) (by omega)
        · exact fun hi => diff (by simpa)

private theorem emit (w : List Nat) (u i : Nat) (lt : i < w.length) :
    digit (project w u) i = (digit w i + lo w i)%10 +
      if hi w u w.length = 0 then top w u i
      else if i = 0 then 1 else top w u (i-1) := by
  rw [get _ _ (by simpa [project])]
  simp [project]

theorem allNine (w : List Nat) (z : cut w w.length = 0) :
    (Probe.next w).length = 0 := by
  by_cases empty : w.length = 0
  · simp [Probe.next,project,empty]
  have a := before w (u:=0) (i:=w.length) (by decide) (by simp [nines,z])
  have b := before w (u:=1) (i:=w.length) (by decide) (by simp [nines,z])
  have eq : Probe.agree (project w 0) (project w 1) = 0 := by
    apply prefixLength _ _ _ (by omega) (by simp [project]) (by intros; omega)
    intro _
    rw [emit _ _ _ (by omega),emit _ _ _ (by omega),a,b]
    have v := (spec w w.length).2.2 0 (by omega) (by omega)
    have c := before w (u:=0) (i:=w.length-1-0) (by decide) (by unfold nines; omega)
    simp only [top,c,v]
    simp
  simp [Probe.next,eq]

theorem formula (w : List Nat) (b : bounded w) (nz : cut w w.length ≠ 0) :
    (Probe.next w).length = cut w w.length - 1 + hi w 0 w.length := by
  have a := spec w w.length
  have g := bit w b w.length (by omega)
  have both := after w b w.length (by unfold nines; omega) (by omega)
  let m := cut w w.length-1 + hi w 0 w.length
  have topEq (i : Nat) (e : i < cut w w.length-1) : top w 0 i = top w 1 i := by
    unfold top
    rw [after w b (w.length-1-i) (by unfold nines; omega) (by omega)]
  have topNe : top w 0 (cut w w.length-1) ≠ top w 1 (cut w w.length-1) := by
    unfold top
    rw [before w (by decide) (by unfold nines; omega),before w (by decide) (by unfold nines; omega)]
    omega
  have len : m ≤ w.length := by unfold m; omega
  have h : Probe.agree (project w 0) (project w 1) = m := by
    apply prefixLength _ _ _ (by simpa [project]) (by simp [project])
    · intro i hi
      rw [emit _ _ _ (by omega),emit _ _ _ (by omega),← both]
      split
      · rw [topEq i (by unfold m at hi; omega)]
      split
      · rfl
      rw [topEq (i-1) (by unfold m at hi; omega)]
    · intro hi
      have lt : m < w.length := by simpa [project] using hi
      rw [emit _ _ _ lt,emit _ _ _ lt,← both]
      split
      · rw [show m = cut w w.length-1 by unfold m; omega]
        omega
      rw [ite_eq_right (show m ≠ 0 by unfold m; omega),
          ite_eq_right (show m ≠ 0 by unfold m; omega),
          show m-1 = cut w w.length-1 by unfold m; omega]
      omega
  unfold Probe.next
  rw [List.length_take,h,Nat.min_eq_left (by simpa [project])]

end Reset
open Reset

theorem decimal_carry_reset (w : List Nat) (b : bounded w) :
    (Probe.next w).length =
      if cut w w.length = 0 then 0 else cut w w.length - 1 + hi w 0 w.length := by
  split
  · exact allNine _ (by assumption)
  · exact formula _ b (by assumption)

end Continuum
