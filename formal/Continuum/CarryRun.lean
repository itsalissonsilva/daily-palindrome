import Continuum.Columns
namespace Continuum.RA

structure Run (p y : List Nat) (start : Nat) where
  c : Nat → Nat
  init : c 0 = start
  bit : ∀ i, c i ≤ 1
  col : ∀ i < p.length, digit p i + c i = digit y i + 10*c (i+1)
  size : y.length = p.length + c p.length
  last : digit y p.length = c p.length
  valid : Valid y

def Good (p : List Nat) : Prop :=
  ∀ i < p.length, digit p i ≤ 18 ∧ (i+1 = p.length → 0 < digit p i)

noncomputable def run (p : List Nat) (s : Nat) (hp : Good p) (hs : s ≤ 1) :
    Run p (addCols p s) s := by
  induction p generalizing s with
  | nil =>
    refine ⟨fun _ => s, rfl, fun _ => hs, ?_, ?_, ?_, ?_⟩
    · simp
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rfl
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rfl
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
      · simp [addCols, Valid]
      · intro i hi
        have : i = 0 := by simp [addCols] at hi; omega
        subst i
        exact ⟨by decide, fun _ => by decide⟩
  | cons a p ih =>
    have ha := hp 0 (by simp)
    simp only [digit_zero, List.length_cons] at ha
    have ht : Good p := by
      intro i hi
      simpa using hp (i+1) (by simpa)
    let r := ih ((a+s)/10) ht (by omega)
    have hsize := r.size
    have hc := r.init
    rw [addCols]
    refine ⟨fun | 0 => s | i+1 => r.c i, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact hs
      · exact r.bit i
    · rintro (_ | i) hi
      · simp only [digit_zero]; omega
      · exact r.col i (by simpa using hi)
    · simp only [List.length_cons]; omega
    · exact r.last
    · rintro (_ | i) hi
      · simp only [digit_zero, List.length_cons]
        refine ⟨by omega, ?_⟩
        intro h
        have hz : p.length = 0 := by omega
        rw [hz] at hsize
        omega
      · simpa using r.valid i (by simpa using hi)

theorem pair_props (l : List Nat) (hl : Valid l) :
    Good (pairs l) ∧ ∀ i < (pairs l).length,
      digit (pairs l) i = digit (pairs l) ((pairs l).length - 1 - i) := by
  simp only [Good, pairs_length]
  constructor
  · intro i hi
    rw [pair_at _ _ hi]
    have h := hl i hi
    have j := hl (l.length - 1 - i) (by omega)
    constructor
    · omega
    · intro hlast
      have := h.2 hlast
      omega
  · intro i hi
    rw [pair_at _ _ hi, pair_at _ _ (by omega),
        show l.length - 1 - (l.length - 1 - i) = i by omega, Nat.add_comm]

theorem real_run (n : Nat) (hn : 0 < n) :
    Nonempty (Run (pairs (digits 10 n)) (digits 10 (reverseAdd n)) 0) ∧
    Good (pairs (digits 10 n)) ∧
    (∀ i < (pairs (digits 10 n)).length, digit (pairs (digits 10 n)) i =
      digit (pairs (digits 10 n)) ((pairs (digits 10 n)).length - 1 - i)) ∧
    0 < (pairs (digits 10 n)).length := by
  have h : val (digits 10 n) = n ∧ Valid (digits 10 n) := by
    simpa [digits, Nat.ne_of_gt hn] using extract n (n+1) (by omega)
  obtain ⟨hp, sym⟩ := pair_props _ h.2
  let r := run _ 0 hp (by omega)
  have he := canonical _ r.valid (reverseAdd n + 1) (by rw [decimal_mirror_add_correct]; omega)
  rw [decimal_mirror_add_correct] at he
  have hr : reverseAdd n ≠ 0 := by unfold reverseAdd; omega
  refine ⟨?_, hp, sym, ?_⟩
  · have heq : digits 10 (reverseAdd n) = addCols (pairs (digits 10 n)) 0 := by
      simpa [digits, hr] using he
    rw [heq]
    exact ⟨r⟩
  · rw [pairs_length]
    have hv := h.1
    apply Nat.pos_of_ne_zero
    intro hz
    rw [List.eq_nil_of_length_eq_zero hz, val] at hv
    omega

end Continuum.RA
