import Continuum.ReverseAdd
import Continuum.Columns

/-!
Line 3 — Carry Dynamics: Kernel-Checked No-Go Theorem for Closed Width-2 Interior Witness Families.

Using a compact cover of 138 positive non-Lychrel integers (max seed 11696,
max first-hit step 16), we prove in the Lean 4 kernel that EVERY one of the 361
possible width-2 pair-sum blocks `(a, b) ∈ {0..18}²` occurs inside a positive integer whose
decimal reverse-and-add orbit reaches a palindrome.

Consequently, NO nonempty family `F : Nat → Nat → Prop` of width-2 interior pair-sum blocks can be
both closed under `reverseAdd` and safe (palindrome-avoiding).
-/
namespace Continuum.Research.Line3NoGo

open Continuum Continuum.RA

/-- A positive integer `n` contains the contiguous width-2 pair-sum block `(a, b)` in `pairs (digits 10 n)`. -/
def HasBlock2 (F : Nat → Nat → Prop) (n : Nat) : Prop :=
  ∃ i, i + 1 < (digits 10 n).length ∧
    F (digit (pairs (digits 10 n)) i) (digit (pairs (digits 10 n)) (i + 1))

/-- Compact 138-seed cover of all 361 width-2 pair-sum blocks `(a, b) ∈ [0..18]²`,
    each paired with its positive palindrome hit step `d ∈ [1..16]`. -/
def coverSeeds : List (Nat × Nat) := [
  (10011, 1),
  (10022, 1),
  (10030, 1),
  (10040, 1),
  (10050, 1),
  (10060, 1),
  (10070, 1),
  (10080, 1),
  (10090, 1),
  (10142, 1),
  (10152, 1),
  (10162, 1),
  (10172, 1),
  (10182, 1),
  (10192, 1),
  (10255, 1),
  (10266, 1),
  (10274, 1),
  (10284, 1),
  (10294, 1),
  (10386, 1),
  (10396, 1),
  (10609, 2),
  (10619, 2),
  (10629, 2),
  (10639, 2),
  (10649, 2),
  (10659, 2),
  (10669, 2),
  (10699, 2),
  (10689, 3),
  (10897, 3),
  (11696, 3),
  (2009, 1),
  (1290, 2),
  (1490, 2),
  (1590, 2),
  (1694, 2),
  (2029, 2),
  (2039, 2),
  (2049, 2),
  (2099, 2),
  (2199, 2),
  (2399, 2),
  (6019, 2),
  (1790, 3),
  (1891, 3),
  (2079, 3),
  (4059, 3),
  (4069, 3),
  (5999, 4),
  (6089, 4),
  (171, 2),
  (172, 2),
  (173, 2),
  (179, 2),
  (189, 2),
  (239, 2),
  (279, 2),
  (289, 2),
  (379, 2),
  (409, 2),
  (419, 2),
  (429, 2),
  (459, 2),
  (469, 2),
  (479, 2),
  (509, 2),
  (609, 2),
  (619, 2),
  (659, 2),
  (669, 2),
  (709, 2),
  (719, 2),
  (809, 2),
  (859, 2),
  (909, 2),
  (1492, 2),
  (2499, 2),
  (4099, 2),
  (5099, 2),
  (6039, 2),
  (6099, 2),
  (6299, 2),
  (8019, 2),
  (8099, 2),
  (9099, 2),
  (184, 3),
  (185, 3),
  (186, 3),
  (194, 3),
  (199, 3),
  (249, 3),
  (299, 3),
  (389, 3),
  (399, 3),
  (449, 3),
  (489, 3),
  (499, 3),
  (1294, 3),
  (1594, 3),
  (1595, 3),
  (1596, 3),
  (1597, 3),
  (1695, 3),
  (1696, 3),
  (4699, 3),
  (10839, 3),
  (10840, 3),
  (10919, 3),
  (10929, 3),
  (10939, 3),
  (10944, 3),
  (195, 4),
  (629, 4),
  (679, 4),
  (699, 4),
  (749, 4),
  (839, 4),
  (1892, 4),
  (1893, 4),
  (5799, 4),
  (6899, 4),
  (7899, 4),
  (8299, 4),
  (9079, 4),
  (9799, 4),
  (10672, 4),
  (5899, 5),
  (10980, 5),
  (1896, 6),
  (8999, 6),
  (3899, 7),
  (4899, 7),
  (8059, 8),
  (7699, 11),
  (849, 14),
  (1496, 16)
]

private def containsPair (ps : List Nat) (a b : Nat) : Bool :=
  match ps with
  | x :: y :: rest => (x == a && y == b) || containsPair (y :: rest) a b
  | _ => false

private theorem containsPair_sound (ps : List Nat) (a b : Nat)
    (h : containsPair ps a b = true) :
    ∃ i, i + 1 < ps.length ∧ digit ps i = a ∧ digit ps (i + 1) = b := by
  induction ps with
  | nil => simp [containsPair] at h
  | cons x tail ih =>
    cases tail with
    | nil => simp [containsPair] at h
    | cons y rest =>
      simp only [containsPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | hrec
      · exact ⟨0, by simp, rfl, rfl⟩
      · obtain ⟨i, hi, ha, hb⟩ := ih hrec
        exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, ha, hb⟩

private def validSeed (p : Nat × Nat) : Bool :=
  let (n, d) := p
  (0 < n) && (0 < d) &&
    let ds := digits 10 (decimalOrbit n d)
    ds == ds.reverse

private def allSeedsHit : Bool :=
  coverSeeds.all validSeed

private def allBlocksCovered : Bool :=
  (List.range 19).all fun a =>
    (List.range 19).all fun b =>
      coverSeeds.any fun p => containsPair (pairs (digits 10 p.1)) a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem allSeedsHit_true : allSeedsHit = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem allBlocksCovered_true : allBlocksCovered = true := by
  decide +kernel

/-- Every width-2 pair-sum block `(a, b) ∈ [0..18]²` occurs inside a positive integer
    that reaches a decimal palindrome in at most 16 reverse-and-add steps. -/
theorem every_width2_block_hits_palindrome (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 18) :
    ∃ n d i, 0 < n ∧ 0 < d ∧ d ≤ 16 ∧
      i + 1 < (digits 10 n).length ∧
      digit (pairs (digits 10 n)) i = a ∧
      digit (pairs (digits 10 n)) (i + 1) = b ∧
      IsPalindrome 10 (decimalOrbit n d) := by
  have hcov := List.all_eq_true.mp allBlocksCovered_true a (List.mem_range.mpr (by omega))
  have hcov2 := List.all_eq_true.mp hcov b (List.mem_range.mpr (by omega))
  obtain ⟨⟨n, d⟩, hmem, hpair⟩ := List.any_eq_true.mp hcov2
  have hval := List.all_eq_true.mp allSeedsHit_true (n, d) hmem
  simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
  obtain ⟨⟨hn, hd⟩, hpal⟩ := hval
  obtain ⟨i, hi, ha', hb'⟩ := containsPair_sound _ a b hpair
  have hd_le : d ≤ 16 := by
    have hmax : coverSeeds.all (fun p => decide (p.2 ≤ 16)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hmax (n, d) hmem)
  rw [pairs_length] at hi
  exact ⟨n, d, i, hn, hd, hd_le, hi, ha', hb', hpal⟩

private theorem orbit_pos (n k : Nat) (hn : 0 < n) : 0 < decimalOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [decimalOrbit, reverseAdd]; omega

private theorem hasBlock2_iter {F : Nat → Nat → Prop}
    (hclosed : ∀ n, 0 < n → HasBlock2 F n → HasBlock2 F (reverseAdd n))
    (n k : Nat) (hn : 0 < n) (h : HasBlock2 F n) : HasBlock2 F (decimalOrbit n k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact hclosed _ (orbit_pos n k hn) ih

/-- Main No-Go Theorem (Line 3):
    No nonempty family `F` of width-2 interior pair-sum blocks can be closed under `reverseAdd`
    and guarantee non-palindromic successors on all positive integers. -/
theorem no_closed_width2_interior_witness (F : Nat → Nat → Prop)
    (hne : ∃ a b, a ≤ 18 ∧ b ≤ 18 ∧ F a b)
    (hclosed : ∀ n, 0 < n → HasBlock2 F n → HasBlock2 F (reverseAdd n))
    (hsafe : ∀ n, 0 < n → HasBlock2 F n → ¬ IsPalindrome 10 (reverseAdd n)) : False := by
  obtain ⟨a, b, ha, hb, hFab⟩ := hne
  obtain ⟨n, d, i, hn, hd, _, hi, ha', hb', hpal⟩ := every_width2_block_hits_palindrome a b ha hb
  have hhas : HasBlock2 F n := ⟨i, hi, by rw [ha', hb']; exact hFab⟩
  have hprev : HasBlock2 F (decimalOrbit n (d - 1)) := hasBlock2_iter hclosed n (d - 1) hn hhas
  have hnot := hsafe _ (orbit_pos n (d - 1) hn) hprev
  have hd_eq : decimalOrbit n d = reverseAdd (decimalOrbit n (d - 1)) := by
    have h1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rfl
  exact hnot (hd_eq ▸ hpal)

#print axioms every_width2_block_hits_palindrome
#print axioms no_closed_width2_interior_witness

end Continuum.Research.Line3NoGo
