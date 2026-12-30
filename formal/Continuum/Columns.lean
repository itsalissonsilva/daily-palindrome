import Continuum.ReverseAdd

namespace Continuum
namespace RA

def val : List Nat → Nat
  | [] => 0
  | a :: l => a + 10 * val l

def digit (l : List Nat) (i : Nat) := l[i]?.getD 0

@[simp] theorem digit_zero (a : Nat) (l : List Nat) : digit (a :: l) 0 = a := rfl
@[simp] theorem digit_succ (a i : Nat) (l : List Nat) :
    digit (a :: l) (i+1) = digit l i := rfl

theorem get (l : List Nat) (i : Nat) (hi : i < l.length) :
    digit l i = l[i] := by simp [digit, hi]

theorem mirror (l : List Nat) (i : Nat) (hi : i < l.length) :
    digit l.reverse i = digit l (l.length - 1 - i) := by
  rw [get _ _ (by simpa using hi), List.getElem_reverse, get _ _ (by omega)]

theorem symmetric_iff (l : List Nat) :
    l = l.reverse ↔ ∀ i < l.length, digit l i = digit l (l.length - 1 - i) := by
  constructor
  · intro h i hi
    rw [← mirror l i hi]
    exact congrArg (fun ds => digit ds i) h
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [← get _ _ hi, ← get _ _ hj, mirror _ _ hi]
    exact h i hi

def Valid (l : List Nat) : Prop :=
  ∀ i < l.length, digit l i < 10 ∧ (i+1 = l.length → 0 < digit l i)

theorem extract (n f : Nat) (h : n ≤ f) :
    val (digitsFuel 10 n f) = n ∧ Valid (digitsFuel 10 n f) := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this, digitsFuel, val, Valid]
  | succ f ih =>
    by_cases hn : n = 0
    · simp [hn, digitsFuel_zero, val, Valid]
    rw [digitsFuel, ite_eq_right hn]
    obtain ⟨hv, hd⟩ := ih (n/10) (by omega)
    constructor
    · rw [val, hv]; omega
    · intro i hi
      cases i with
      | zero =>
        simp only [digit_zero, List.length_cons]
        refine ⟨by omega, ?_⟩
        intro he
        have he' := List.eq_nil_of_length_eq_zero (l := digitsFuel 10 (n/10) f) (by omega)
        rw [he', val] at hv
        omega
      | succ i =>
        simp only [List.length_cons] at hi ⊢
        exact ⟨(hd i (by omega)).1, fun e => (hd i (by omega)).2 (by omega)⟩

theorem canonical (l : List Nat) (h : Valid l) (f : Nat) (hf : val l ≤ f) :
    digitsFuel 10 (val l) f = l := by
  induction l generalizing f with
  | nil => simp [val, digitsFuel_zero]
  | cons a l ih =>
    have ha := h 0 (by simp)
    simp only [List.length_cons, digit_zero] at ha
    have ht : Valid l := by
      intro i hi
      have ht := h (i+1) (by simpa)
      simpa using ht
    have pos : 0 < val (a :: l) := by
      by_cases hz : val l = 0
      · have he := ih ht 0 (by omega)
        rw [hz, digitsFuel_zero] at he
        have hl : l.length = 0 := by simp [← he]
        rw [val]; omega
      · rw [val]; omega
    cases f with
    | zero => omega
    | succ f =>
      rw [digitsFuel, ite_eq_right (by omega)]
      rw [val] at hf ⊢
      rw [show (a + 10 * val l) % 10 = a by omega,
          show (a + 10 * val l) / 10 = val l by omega, ih ht f (by omega)]

def pairs (l : List Nat) := List.zipWith (· + ·) l l.reverse

@[simp] theorem pairs_length (l : List Nat) : (pairs l).length = l.length := by
  simp [pairs]

theorem pair_at (l : List Nat) (i : Nat) (hi : i < l.length) :
    digit (pairs l) i = digit l i + digit l (l.length - 1 - i) := by
  rw [← mirror _ _ hi, get _ _ (by simpa), get _ _ hi, get _ _ (by simpa)]
  simp [pairs, List.getElem_zipWith]

theorem zip_val (l r : List Nat) (h : l.length = r.length) :
    val (l.zipWith (· + ·) r) = val l + val r := by
  induction l generalizing r with
  | nil =>
    have hr : r.length = 0 := h.symm
    simp [val, List.eq_nil_of_length_eq_zero hr]
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.zipWith_cons_cons, val, ih r (by simpa using h)]
      omega

theorem horner (l : List Nat) (a : Nat) :
    l.reverse.foldl (fun x d => 10*x+d) a = 10^l.length*a + val l := by
  induction l with
  | nil => simp [val]
  | cons d l ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons, ih, val, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (10^l.length) 10, Nat.mul_assoc]
    omega

def addCols : List Nat → Nat → List Nat
  | [], c => if c = 0 then [] else [c]
  | p :: ps, c => (p+c)%10 :: addCols ps ((p+c)/10)

theorem add_val (ps : List Nat) (c : Nat) : val (addCols ps c) = val ps + c := by
  induction ps generalizing c with
  | nil => by_cases h : c = 0 <;> simp [h, addCols, val]
  | cons p ps ih => rw [addCols, val, ih, val]; omega

end RA
open RA

theorem decimal_mirror_add_correct (n : Nat) :
    val (addCols (pairs (digits 10 n)) 0) = reverseAdd n := by
  have hv : val (digits 10 n) = n := by
    by_cases hn : n = 0
    · simp [hn, digits, val]
    · simpa [digits, hn] using (extract n (n+1) (by omega)).1
  have hr := horner (digits 10 n).reverse 0
  simp only [List.reverse_reverse, Nat.mul_zero, Nat.zero_add] at hr
  unfold reverseAdd decimalReverse
  rw [add_val, Nat.add_zero, pairs, zip_val _ _ (by simp), hv, hr]

end Continuum
