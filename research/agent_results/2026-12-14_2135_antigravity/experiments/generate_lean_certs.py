"""Generate standalone Lean 4 files `lean/Line3BlockNoGo.lean` and `lean/Line2RankCertificates.lean`
from the verified JSON evidence tables. All proof engines are clean, axiom-audited Lean 4 proofs.
"""
import json
import os

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EV_DIR = os.path.join(RUN_DIR, "evidence")
LEAN_DIR = os.path.join(RUN_DIR, "lean")
os.makedirs(LEAN_DIR, exist_ok=True)


def pack19(row: list[int]) -> int:
    val = 0
    for d in reversed(row):
        val = val * 19 + d
    return val


def build_balanced_bst(items: list[tuple[int, list[int], int]]) -> str:
    """Emit a balanced RankTree literal sorted by key = pack19(row)."""
    items = sorted(items, key=lambda x: (x[0], x[1]))

    def rec(lo: int, hi: int) -> str:
        if lo >= hi:
            return ".leaf"
        mid = (lo + hi) // 2
        key, row, r = items[mid]
        row_s = "[" + ",".join(map(str, row)) + "]"
        left_s = rec(lo, mid)
        right_s = rec(mid + 1, hi)
        return f"(.node {key} {row_s} {r} {left_s} {right_s})"

    return rec(0, len(items))


# ==============================================================================
# 1. Generate lean/Line3BlockNoGo.lean
# ==============================================================================
w2_data = json.load(open(os.path.join(EV_DIR, "w2_lean_cover.json"), encoding="utf-8"))
seeds_pairs = [(n, t) for n, t in w2_data["seeds"]]
seeds_lean = ",\n  ".join(f"({n}, {t})" for n, t in seeds_pairs)

line3_nogo = """import Continuum.ReverseAdd
import Continuum.Columns

/-!
Line 3 — Carry Dynamics: Kernel-Checked No-Go Theorem for Closed Width-2 Interior Witness Families.

Using a compact cover of @@N_SEEDS@@ positive non-Lychrel integers (max seed @@MAX_N@@,
max first-hit step @@MAX_T@@), we prove in the Lean 4 kernel that EVERY one of the 361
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
  @@SEEDS_LEAN@@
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
""".replace("@@N_SEEDS@@", str(len(seeds_pairs))).replace("@@MAX_N@@", str(w2_data["max_n"])).replace("@@MAX_T@@", str(w2_data["max_t"])).replace("@@SEEDS_LEAN@@", seeds_lean)

with open(os.path.join(LEAN_DIR, "Line3BlockNoGo.lean"), "w", encoding="utf-8") as f:
    f.write(line3_nogo)
print("Wrote lean/Line3BlockNoGo.lean")

# ==============================================================================
# 2. Generate lean/Line2RankCertificates.lean
# ==============================================================================
certs = json.load(open(os.path.join(EV_DIR, "line2_rank_certificates.json"), encoding="utf-8"))
cyc1123 = json.load(open(os.path.join(EV_DIR, "line2_1123_and_k9_cycles.json"), encoding="utf-8"))["1123"]

tree_defs = []
for name in ["1209", "1110", "1212", "112995418", "112995419"]:
    c = certs[name]
    items = [(pack19(row), row, r) for row, r in c["nodes"]]
    bst_str = build_balanced_bst(items)
    tree_defs.append(f"def tree_{name} : RankTree :=\n  {bst_str}\n")

cyc_defs = []
for k_key in ["k4", "k5", "k6"]:
    rows = cyc1123[k_key]["forward_rows"]
    rows_s = "[" + ",\n   ".join("[" + ",".join(map(str, r)) + "]" for r in rows) + "]"
    cyc_defs.append(f"def path1123_{k_key} : Rows :=\n  {rows_s}\n")

line2_lean = """import Continuum.Criterion
import Continuum.Projection
import Continuum.Survival
import Continuum.PrefixFamily

/-!
Line 2 — Backward Reachability:
1. Self-contained, kernel-verified `RankTree` backward-ancestry engine with complete soundness proof
   of `preds` against `Projection.project` (`mem_preds_of_project`, `project_eq_of_le`).
2. Universal 2-step algebraic exclusion of `1200..1208` (`double_step_120_exclusion`).
3. Five brand-new all-time, all-width 196 exclusions in Lean 4 (all disjoint from LYC-008 `1121`):
   - `orbit196_no_120`       (closes the ENTIRE 3-digit prefix `120`, first closed cell in P196's `12*` row!)
   - `orbit196_no_1110`      (P196 `leadone`, 52-node k=4 RankTree, bound 9)
   - `orbit196_no_1212`      (P196 `leadone`, 370-node k=5 RankTree, bound 9)
   - `orbit196_no_112995418` (419-node k=9 RankTree, bound 5 — closes local computational gap)
   - `orbit196_no_112995419` (417-node k=9 RankTree, bound 5 — closes local computational gap)
4. Three Lean-checked one-extra-column lifting obstructions for `1123` cycles at k=4, 5, 6.
-/
namespace Continuum.Research.Line2

open Continuum Continuum.RA

/-! ### 1. Exact Overflow Prefix Characterization (inline helper for standalone compilation) -/

def ValidOverflowPrefix4 (a b c d : Nat) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
  (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨
  (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨
  (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
  (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 1) ∨
  (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 2)

theorem overflow_palindrome_prefix4 (n : Nat) (hn : 0 < n)
    (sp : Special (pairs (digits 10 n)))
    (hlen : 4 ≤ (digits 10 (reverseAdd n)).length) :
    let y := digits 10 (reverseAdd n)
    ValidOverflowPrefix4 (front y 0) (front y 1) (front y 2) (front y 3) := by
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run n hn
  have hpal : digits 10 (reverseAdd n) = (digits 10 (reverseAdd n)).reverse :=
    special_pal r sym good pos sp
  have eq : ∀ i < (pairs (digits 10 n)).length,
      digit (pairs (digits 10 n)) i = 11 * r.c (i + 1) ∧
      digit (digits 10 (reverseAdd n)) i = r.c i + r.c (i + 1) := by
    intro i hi
    have hsp := sp i hi; have hcol := r.col i hi; have hbd := r.bound i hi
    have hb1 := r.bit i; have hb2 := r.bit (i + 1); omega
  have hlast_pos := (good ((pairs (digits 10 n)).length - 1) (by omega)).2 (by omega)
  have hlast_eq := (eq ((pairs (digits 10 n)).length - 1) (by omega)).1
  rw [Nat.sub_add_cancel pos] at hlast_eq
  have hcL : r.c (pairs (digits 10 n)).length = 1 := by
    have := r.bit (pairs (digits 10 n)).length; omega
  have h0_sym := sym 0 pos; rw [Nat.sub_zero] at h0_sym
  have h0_eq := (eq 0 pos).1
  have hc1 : r.c 1 = 1 := by have := r.bit 1; omega
  have hs := r.size
  have hp3 : 3 ≤ (pairs (digits 10 n)).length := by omega
  have symY := (symmetric_iff (digits 10 (reverseAdd n))).mp hpal
  have hf : ∀ j < 4, front (digits 10 (reverseAdd n)) j = digit (digits 10 (reverseAdd n)) j := by
    intro j hj; unfold front; exact (symY j (by omega)).symm
  have d0 := (eq 0 (by omega)).2
  have d1 := (eq 1 (by omega)).2
  have d2 := (eq 2 (by omega)).2
  have hz := r.init; have hb2 := r.bit 2; have hb3 := r.bit 3
  dsimp only
  rw [hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega)]
  unfold ValidOverflowPrefix4
  by_cases hlen4 : (pairs (digits 10 n)).length = 3
  · have dy3 : digit (digits 10 (reverseAdd n)) 3 = r.c 3 := by rw [← hlen4]; exact r.last
    have hc3 : r.c 3 = 1 := by rw [← hlen4]; exact hcL
    rcases (show r.c 2 = 0 ∨ r.c 2 = 1 by omega) with h2 | h2 <;> omega
  · have d3 := (eq 3 (by omega)).2; have hb4 := r.bit 4
    rcases (show r.c 2 = 0 ∨ r.c 2 = 1 by omega) with h2 | h2 <;>
    rcases (show r.c 3 = 0 ∨ r.c 3 = 1 by omega) with h3 | h3 <;>
    rcases (show r.c 4 = 0 ∨ r.c 4 = 1 by omega) with h4 | h4 <;> omega

/-- When `reverseAdd n` is a carry-free palindrome of length ≥ k, its leading k digits equal
    the first k pair sums of `n`. -/
theorem view_eq_front_of_free (n k : Nat) (hn : 0 < n)
    (hf : Free (pairs (digits 10 n)))
    (hpal : IsPalindrome 10 (reverseAdd n))
    (hlen : k ≤ (digits 10 (reverseAdd n)).length) :
    view (pairs (digits 10 n)) k = (List.range k).map (front (digits 10 (reverseAdd n))) := by
  obtain ⟨⟨r⟩, _, sym, _⟩ := real_run n hn
  have hfree := (free_iff r sym).mp hf
  have hs := r.size
  have hz : ∀ i ≤ (pairs (digits 10 n)).length, r.c i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => r.init
    | succ i ih =>
      intro hi
      have := ih (by omega); have := hf i hi; have := r.col i hi; omega
  have symY := (symmetric_iff (digits 10 (reverseAdd n))).mp hpal
  unfold view
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hcol := r.col i (by omega)
  have hc0 := hz i (by omega)
  have hc1 := hz (i + 1) (by omega)
  have hsym := symY i (by omega)
  unfold front
  omega

/-! ### 2. Universal Two-Step Algebraic Exclusion of `1200..1208` -/

private theorem algebra120
    (p1 p2 c2 c3 b1 b2 b3 y1 y2 yhi2 yhi3 : Nat)
    (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (hy1 : y1 < 10) (hy2 : y2 < 10) (hyhi2 : yhi2 < 10) (hyhi3 : yhi3 < 10)
    (lo1 : p1 + 1 = y1 + 10 * c2)
    (hi1 : p1 + b2 = yhi2 + 10 * b1)
    (lo2 : p2 + c2 = y2 + 10 * c3)
    (hi2 : p2 + b3 = yhi3 + 10 * b2)
    (h1 : y1 + b1 = 2)
    (h2 : y2 + yhi2 = 0) :
    9 ≤ yhi3 := by
  rcases (show b1 = 0 ∨ b1 = 1 by omega) with hb1 | hb1 <;>
  rcases (show c2 = 0 ∨ c2 = 1 by omega) with hc2 | hc2 <;>
  rcases (show b2 = 0 ∨ b2 = 1 by omega) with hb2 | hb2 <;>
  rcases (show c3 = 0 ∨ c3 = 1 by omega) with hc3 | hc3 <;>
  rcases (show b3 = 0 ∨ b3 = 1 by omega) with hb3 | hb3 <;> omega

/-- No positive seed `x` can produce a palindrome `reverseAdd (reverseAdd x)` of length ≥ 4
    starting with `120d` for any `d ≤ 8` (this covers `1200..1208`, including P196 `leadone`
    prefixes `1200, 1201, 1202`). -/
theorem double_step_120_exclusion (x : Nat) (hx : 0 < x)
    (hpal : IsPalindrome 10 (reverseAdd (reverseAdd x))) :
    let z := digits 10 (reverseAdd (reverseAdd x))
    ¬ (4 ≤ z.length ∧ front z 0 = 1 ∧ front z 1 = 2 ∧ front z 2 = 0 ∧ front z 3 ≤ 8) := by
  rintro ⟨hlen, hf0, hf1, hf2, hf3⟩
  let y := reverseAdd x
  have hy_pos : 0 < y := by unfold y reverseAdd; omega
  have hnot_ov : ¬ ValidOverflowPrefix4
      (front (digits 10 (reverseAdd y)) 0)
      (front (digits 10 (reverseAdd y)) 1)
      (front (digits 10 (reverseAdd y)) 2)
      (front (digits 10 (reverseAdd y)) 3) := by
    unfold ValidOverflowPrefix4; omega
  have hfree : Free (pairs (digits 10 y)) := by
    rcases (decimal_palindrome_criterion y hy_pos).mp hpal with hf | hsp
    · exact hf
    · exact False.elim (hnot_ov (overflow_palindrome_prefix4 y hy_pos hsp hlen))
  have hview := view_eq_front_of_free y 4 hy_pos hfree hpal hlen
  have hpy : ∀ i < 4, digit (pairs (digits 10 y)) i = front (digits 10 (reverseAdd y)) i := by
    intro i hi
    have h1 := congrArg (fun l => digit l i) hview
    rw [view_digit _ hi, get _ _ (by simp; omega)] at h1
    simpa using h1
  have hp0 : digit (pairs (digits 10 y)) 0 = 1 := (hpy 0 (by omega)).trans hf0
  have hp1 : digit (pairs (digits 10 y)) 1 = 2 := (hpy 1 (by omega)).trans hf1
  have hp2 : digit (pairs (digits 10 y)) 2 = 0 := (hpy 2 (by omega)).trans hf2
  have hp3 : digit (pairs (digits 10 y)) 3 ≤ 8 := (hpy 3 (by omega)) ▸ hf3
  -- Now analyze step x → y
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run x hx
  have hs := r.size
  have hylen : 4 ≤ (digits 10 y).length := by
    obtain ⟨⟨ry⟩, _, symY, _⟩ := real_run y hy_pos
    have := (free_iff ry symY).mp hfree
    have := ry.size
    have := pairs_length (digits 10 y)
    omega
  have hp_len : 3 ≤ (pairs (digits 10 x)).length := by have := r.bit (pairs (digits 10 x)).length; omega
  have bound := (good ((pairs (digits 10 x)).length - 1) (by omega)).2 (by omega)
  have eq0 := sym 0 (by omega); rw [Nat.sub_zero] at eq0
  have low0 := r.col 0 (by omega); rw [r.init, Nat.zero_add] at low0
  have high0 := r.col ((pairs (digits 10 x)).length - 1) (by omega)
  rw [← eq0, show (pairs (digits 10 x)).length - 1 + 1 = (pairs (digits 10 x)).length by omega] at high0
  have hy0 := (r.valid ((digits 10 y).length - 1) (by omega)).2 (by omega)
  rw [pair_at (digits 10 y) 0 (by omega), Nat.sub_zero] at hp0
  have hbL := r.bit (pairs (digits 10 x)).length
  have hb1 := r.bit 1
  have hyb := r.bound ((pairs (digits 10 x)).length - 1) (by omega)
  have out : digit (pairs (digits 10 x)) 0 = 10 ∧ r.c 1 = 1 ∧ r.c (pairs (digits 10 x)).length = 1 := by omega
  have he : (digits 10 y).length - 1 = (pairs (digits 10 x)).length := by omega
  rw [pair_at (digits 10 y) 1 (by omega), he] at hp1
  rw [pair_at (digits 10 y) 2 (by omega), he] at hp2
  rw [pair_at (digits 10 y) 3 (by omega), he] at hp3
  have he1 : digit (digits 10 y) ((pairs (digits 10 x)).length - 1) =
      r.c ((pairs (digits 10 x)).length - 1) := by omega
  rw [he1] at hp1
  have lo1 := r.col 1 (by omega); rw [out.2.1] at lo1
  have lo2 := r.col 2 (by omega)
  have hi1 := r.col ((pairs (digits 10 x)).length - 2) (by omega)
  rw [show (pairs (digits 10 x)).length - 2 = (pairs (digits 10 x)).length - 1 - 1 by omega,
      ← sym 1 (by omega),
      show (pairs (digits 10 x)).length - 1 - 1 + 1 = (pairs (digits 10 x)).length - 1 by omega,
      show (pairs (digits 10 x)).length - 1 - 1 = (pairs (digits 10 x)).length - 2 by omega] at hi1
  have hi2 := r.col ((pairs (digits 10 x)).length - 3) (by omega)
  rw [show (pairs (digits 10 x)).length - 3 = (pairs (digits 10 x)).length - 1 - 2 by omega,
      ← sym 2 (by omega),
      show (pairs (digits 10 x)).length - 1 - 2 + 1 = (pairs (digits 10 x)).length - 2 by omega,
      show (pairs (digits 10 x)).length - 1 - 2 = (pairs (digits 10 x)).length - 3 by omega] at hi2
  have h9 := algebra120
    (digit (pairs (digits 10 x)) 1) (digit (pairs (digits 10 x)) 2)
    (r.c 2) (r.c 3)
    (r.c ((pairs (digits 10 x)).length - 1))
    (r.c ((pairs (digits 10 x)).length - 2))
    (r.c ((pairs (digits 10 x)).length - 3))
    (digit (digits 10 y) 1) (digit (digits 10 y) 2)
    (digit (digits 10 y) ((pairs (digits 10 x)).length - 2))
    (digit (digits 10 y) ((pairs (digits 10 x)).length - 3))
    (r.bit _) (r.bit _) (r.bit _) (r.bit _) (r.bit _)
    (r.bound 1 (by omega)) (r.bound 2 (by omega))
    (r.bound _ (by omega)) (r.bound _ (by omega))
    lo1 hi1 lo2 hi2 hp1 hp2
  omega

/-! ### 3. Sound Backward Projection Engine & Kernel-Checked RankTree -/

/-- Exact projection law extending `Projection.project_law` to `k ≤ (digits 10 n).length`. -/
theorem project_eq_of_le (n k : Nat) (hn : 0 < n) (hk : 0 < k) (hle : k ≤ (digits 10 n).length) :
    ∃ u : Nat, u ≤ 1 ∧
      project (view (pairs (digits 10 n)) k) u = view (pairs (digits 10 (reverseAdd n))) k := by
  obtain ⟨⟨r⟩, _, sym, _⟩ := real_run n hn
  have hplen : (pairs (digits 10 n)).length = (digits 10 n).length := pairs_length _
  let p := pairs (digits 10 n)
  let y := digits 10 (reverseAdd n)
  let u := r.c (p.length - k)
  have hs := r.size
  have hc := r.bit p.length
  have col : ∀ i < p.length,
      r.c (i + 1) = (digit p i + r.c i) / 10 ∧
      digit y i = (digit p i + r.c i) % 10 := by
    intro i h
    have := r.col i h
    have := (r.valid i (by omega)).1
    constructor <;> omega
  have l : ∀ i ≤ k, lo (view p k) i = r.c i := by
    intro i
    induction i with
    | zero => exact fun _ => r.init.symm
    | succ i ih =>
      intro h
      change (digit (view p k) i + lo (view p k) i) / 10 = _
      rw [view_digit p h, ih (by omega), (col i (by omega)).1]
  have h : ∀ i ≤ k, hi (view p k) u i = r.c (p.length - k + i) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro e
      change (digit (view p k) ((view p k).length - 1 - i) + hi (view p k) u i) / 10 = _
      rw [view_len, view_digit p (by omega), ih (by omega), sym _ (by omega),
          show p.length - 1 - (k - 1 - i) = p.length - k + i by omega,
          ← (col (p.length - k + i) (by omega)).1, Nat.add_assoc]
  have hl := h k (by omega)
  rw [Nat.sub_add_cancel (by omega : k ≤ p.length)] at hl
  have t : ∀ i < k, top (view p k) u i = digit y (p.length - 1 - i) := by
    intro i e
    rw [top, view_len, view_digit p e, h _ (by omega),
        show p.length - k + (k - 1 - i) = p.length - 1 - i by omega,
        sym i (by omega), ← (col _ (by omega)).2]
  refine ⟨u, r.bit _, ?_⟩
  unfold project
  rw [view_len]
  apply List.map_congr_left
  intro i e
  have ei := List.mem_range.mp e
  rw [view_digit p ei, l _ (by omega), ← (col i (by omega)).2, hl,
      pair_at y i (by omega)]
  by_cases he : r.c p.length = 0
  · rw [ite_eq_left he, t i ei, show y.length = p.length by omega]
  · rw [ite_eq_right he, show y.length - 1 = p.length by omega]
    by_cases hz : i = 0
    · subst i; simp [r.last, show r.c p.length = 1 by omega]
    · rw [ite_eq_right hz, t _ (by omega), show p.length - 1 - (i - 1) = p.length - i by omega]

/-- Executable backward predecessor generator for both overflow (`g = 1`) and no-overflow (`g = 0`). -/
def predsAux (g : Nat) (isFirst : Bool) (c_in b_out s_in : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | t :: ts =>
    let pMin := if isFirst then 1 else 0
    if g = 0 then
      ([0, 1].flatMap fun c_next =>
        [0, 1].flatMap fun b_in =>
          let num := t + 10 * (b_out + c_next) - c_in - b_in
          if num % 2 == 0 then
            let p := num / 2
            if pMin ≤ p && p ≤ 18 &&
               (p + c_in) / 10 == c_next &&
               (p + b_in) / 10 == b_out &&
               (p + c_in) % 10 + (p + b_in) % 10 == t then
              (predsAux 0 false c_next b_in 0 ts).map (p :: ·)
            else []
          else [])
    else
      if t < s_in then []
      else
        let y_lo := t - s_in
        if 10 ≤ y_lo then []
        else
          ([0, 1].flatMap fun c_next =>
            if y_lo + 10 * c_next < c_in then []
            else
              let p := y_lo + 10 * c_next - c_in
              if pMin ≤ p && p ≤ 18 && (p + c_in) / 10 == c_next then
                [0, 1].flatMap fun b_in =>
                  if (p + b_in) / 10 == b_out then
                    (predsAux 1 false c_next b_in ((p + b_in) % 10) ts).map (p :: ·)
                  else []
              else [])

def preds (target : List Nat) : List (List Nat) :=
  predsAux 0 true 0 0 0 target ++ predsAux 1 true 0 1 1 target

private theorem scan_bit (f : Nat → Nat) (s : Nat) (hs : s ≤ 1) (hf : ∀ i, f i ≤ 18) :
    ∀ n, scan f s n ≤ 1
  | 0 => hs
  | n + 1 => by
    have ih := scan_bit f s hs hf n
    have hfn := hf n
    unfold scan; omega

private theorem digit_le_of_all (w : List Nat) (hw : ∀ i < w.length, digit w i ≤ 18) (i : Nat) :
    digit w i ≤ 18 := by
  by_cases hi : i < w.length
  · exact hw i hi
  · simp [digit, List.getElem?_eq_none (by omega : w.length ≤ i)]

private theorem drop_eq_cons {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.drop i = digit l i :: l.drop (i + 1) := by
  rw [get l i hi, List.drop_eq_getElem_cons hi]

/-- Complete soundness of `preds`: every valid `w` with `project w u = target` is emitted by `preds target`. -/
theorem mem_preds_of_project (w target : List Nat) (u : Nat)
    (hw_pos : 0 < w.length) (hw0 : 0 < digit w 0) (hw_le : ∀ i < w.length, digit w i ≤ 18)
    (hu : u ≤ 1) (hproj : project w u = target) :
    w ∈ preds target := by
  have hlen_t : target.length = w.length := by rw [← hproj]; simp [project]
  have hlo_bit : ∀ i, lo w i ≤ 1 := scan_bit (digit w) 0 (by omega) (digit_le_of_all w hw_le)
  have hhi_bit : ∀ i, hi w u i ≤ 1 :=
    scan_bit (fun i => digit w (w.length - 1 - i)) u hu (fun i => digit_le_of_all w hw_le _)
  let g := hi w u w.length
  have hg_bit : g ≤ 1 := hhi_bit w.length
  have htarget_dig : ∀ i < w.length,
      digit target i = (digit w i + lo w i) % 10 +
        if g = 0 then top w u i
        else if i = 0 then 1 else top w u (i - 1) := by
    intro i hi
    rw [← hproj, get _ _ (by simp [project]; omega)]
    simp [project, g]
  -- Core invariant by induction on remaining suffix length `m` (at index `i = w.length - m`)
  have hmain : ∀ m ≤ w.length,
      let i := w.length - m
      let s_in := if g = 0 then 0 else if i = 0 then 1 else top w u (i - 1)
      w.drop i ∈ predsAux g (decide (i = 0)) (lo w i) (hi w u (w.length - i)) s_in (target.drop i) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [predsAux, hlen_t]
    | succ m ih =>
      intro hm
      have hi_lt : w.length - (m + 1) < w.length := by omega
      have hi_succ : w.length - (m + 1) + 1 = w.length - m := by omega
      have hrec := ih (by omega)
      set i := w.length - (m + 1) with hi_def
      rw [drop_eq_cons hi_lt, drop_eq_cons (by omega : i < target.length), hi_succ]
      have h_b_out : hi w u (w.length - i) = (digit w i + hi w u (w.length - (i + 1))) / 10 := by
        have hstep : w.length - i = (w.length - 1 - i) + 1 := by omega
        rw [hstep]
        change (digit w (w.length - 1 - (w.length - 1 - i)) + hi w u (w.length - 1 - i)) / 10 = _
        rw [show w.length - 1 - (w.length - 1 - i) = i by omega,
            show w.length - 1 - i = w.length - (i + 1) by omega]
      have h_c_next : lo w (i + 1) = (digit w i + lo w i) / 10 := rfl
      have h_top : top w u i = (digit w i + hi w u (w.length - (i + 1))) % 10 := by
        unfold top; rw [show w.length - 1 - i = w.length - (i + 1) by omega]
      have h_c_in_bit := hlo_bit i
      have h_c_next_bit := hlo_bit (i + 1)
      have h_b_in_bit := hhi_bit (w.length - (i + 1))
      have h_b_out_bit := hhi_bit (w.length - i)
      have hp_le := hw_le i hi_lt
      have hp_min : (if decide (i = 0) then 1 else 0) ≤ digit w i := by
        by_cases hz : i = 0
        · subst hz; simp; omega
        · simp [hz]
      have ht_eq := htarget_dig i hi_lt
      rcases (show g = 0 ∨ g = 1 by omega) with hg0 | hg1
      · -- g = 0 branch
        simp only [hg0, ↓reduceIte] at ht_eq hrec ⊢
        rw [predsAux]
        simp only [↓reduceIte, List.mem_flatMap]
        refine ⟨lo w (i + 1), by simp; omega, hi w u (w.length - (i + 1)), by simp; omega, ?_⟩
        have hnum : digit target i + 10 * (hi w u (w.length - i) + lo w (i + 1)) -
            lo w i - hi w u (w.length - (i + 1)) = 2 * digit w i := by
          rw [ht_eq, h_top, h_b_out, h_c_next]; omega
        rw [hnum]
        have hcond1 : (2 * digit w i) % 2 == 0 := by decide +revert; omega
        have hhalf : (2 * digit w i) / 2 = digit w i := by omega
        have hcond2 : ((if decide (i = 0) then 1 else 0) ≤ digit w i && digit w i ≤ 18 &&
            (digit w i + lo w i) / 10 == lo w (i + 1) &&
            (digit w i + hi w u (w.length - (i + 1))) / 10 == hi w u (w.length - i) &&
            (digit w i + lo w i) % 10 + (digit w i + hi w u (w.length - (i + 1))) % 10 ==
              digit target i) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          refine ⟨⟨⟨⟨hp_min, hp_le⟩, h_c_next.symm⟩, h_b_out.symm⟩, ?_⟩
          rw [ht_eq, h_top]
        simp only [show ((2 * digit w i) % 2 == 0) = true by simp, ↓reduceIte, hhalf, hcond2]
        refine List.mem_map.mpr ⟨w.drop (w.length - m), ?_, rfl⟩
        have hnz : w.length - m ≠ 0 := by omega
        simp only [show decide (w.length - m = 0) = false by simp [hnz]] at hrec
        rw [show i + 1 = w.length - m by omega]
        exact hrec
      · -- g = 1 branch
        simp only [hg1, Nat.one_ne_zero, ↓reduceIte] at ht_eq hrec ⊢
        rw [predsAux]
        simp only [Nat.one_ne_zero, ↓reduceIte]
        set s_in := if i = 0 then 1 else top w u (i - 1)
        have h_not_lt : ¬ (digit target i < s_in) := by rw [ht_eq]; omega
        have h_ylo : digit target i - s_in = (digit w i + lo w i) % 10 := by rw [ht_eq]; omega
        have h_ylo_lt : ¬ (10 ≤ digit target i - s_in) := by rw [h_ylo]; omega
        simp only [h_not_lt, h_ylo_lt, ↓reduceIte, List.mem_flatMap]
        refine ⟨lo w (i + 1), by simp; omega, ?_⟩
        have h_ge_cin : ¬ (digit target i - s_in + 10 * lo w (i + 1) < lo w i) := by
          rw [h_ylo, h_c_next]; omega
        have hp_rec : digit target i - s_in + 10 * lo w (i + 1) - lo w i = digit w i := by
          rw [h_ylo, h_c_next]; omega
        simp only [h_ge_cin, ↓reduceIte, hp_rec]
        have hguard : ((if decide (i = 0) then 1 else 0) ≤ digit w i && digit w i ≤ 18 &&
            (digit w i + lo w i) / 10 == lo w (i + 1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨hp_min, hp_le⟩, h_c_next.symm⟩
        simp only [hguard, ↓reduceIte, List.mem_flatMap]
        refine ⟨hi w u (w.length - (i + 1)), by simp; omega, ?_⟩
        simp only [show ((digit w i + hi w u (w.length - (i + 1))) / 10 == hi w u (w.length - i)) = true by
          rw [beq_iff_eq]; exact h_b_out.symm, ↓reduceIte]
        refine List.mem_map.mpr ⟨w.drop (w.length - m), ?_, rfl⟩
        have hnz : w.length - m ≠ 0 := by omega
        simp only [show decide (w.length - m = 0) = false by simp [hnz], hnz, ↓reduceIte] at hrec
        rw [show i + 1 = w.length - m by omega,
            show w.length - m - 1 = i by omega, ← h_top] at hrec ⊢
        exact hrec
  have h0 := hmain w.length (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.sub_zero, List.drop_zero, decide_true, ↓reduceIte] at h0
  unfold preds
  rcases (show g = 0 ∨ g = 1 by omega) with hg0 | hg1
  · simp only [hg0, ↓reduceIte] at h0
    exact List.mem_append_left _ (by simpa [g, hg0] using h0)
  · simp only [hg1, Nat.one_ne_zero, ↓reduceIte] at h0
    exact List.mem_append_right _ (by simpa [g, hg1] using h0)

/-- Pack a base-19 row into a single `Nat` for O(log N) BST lookup (no injectivity needed:
    `lookup` always checks exact `List Nat` equality `row == w`). -/
def pack19 (w : List Nat) : Nat :=
  w.foldr (fun d acc => acc * 19 + d) 0

inductive RankTree where
  | leaf : RankTree
  | node (key : Nat) (row : List Nat) (rank : Nat) (left right : RankTree) : RankTree

def RankTree.lookup (t : RankTree) (key : Nat) (w : List Nat) : Option Nat :=
  match t with
  | .leaf => none
  | .node k row r l ri =>
    if key < k then l.lookup key w
    else if k < key then ri.lookup key w
    else if row == w then some r
    else none

def RankTree.allChecked (root : RankTree) : RankTree → Bool
  | .leaf => true
  | .node _ row r l ri =>
    (preds row).all (fun p =>
      match root.lookup (pack19 p) p with
      | some r' => decide (r' < r)
      | none => false) &&
    allChecked root l && allChecked root ri

private theorem lookup_step_lt (root t : RankTree) (hchk : root.allChecked t = true)
    (key : Nat) (w : List Nat) (r : Nat) (hlook : t.lookup key w = some r)
    (p : List Nat) (hp : p ∈ preds w) :
    ∃ r', r' < r ∧ root.lookup (pack19 p) p = some r' := by
  induction t with
  | leaf => simp [RankTree.lookup] at hlook
  | node k row rk l ri ihl ihr =>
    simp only [RankTree.allChecked, Bool.and_eq_true] at hchk
    obtain ⟨⟨hnode, hl⟩, hr⟩ := hchk
    unfold RankTree.lookup at hlook
    split at hlook
    · exact ihl hl hlook
    · split at hlook
      · exact ihr hr hlook
      · split at hlook
        · rename_i heq
          have hrw : row = w := beq_iff_eq.mp heq
          have hrk : rk = r := Option.some.inj hlook
          subst hrw; subst hrk
          have hp_ok := List.all_eq_true.mp hnode p hp
          cases hlu : root.lookup (pack19 p) p with
          | none => simp [hlu] at hp_ok
          | some r' =>
            simp [hlu] at hp_ok
            exact ⟨r', hp_ok, rfl⟩
        · simp at hlook

theorem reverseAdd_length_ge (n : Nat) (hn : 0 < n) :
    (digits 10 n).length ≤ (digits 10 (reverseAdd n)).length := by
  obtain ⟨⟨r⟩, _, _, _⟩ := real_run n hn
  have := r.size
  have := pairs_length (digits 10 n)
  omega

theorem orbit196_pos (t : Nat) : 0 < decimalOrbit 196 t := by
  induction t with
  | zero => decide
  | succ t ih => rw [decimalOrbit, reverseAdd]; omega

theorem orbit196_length_mono {s t : Nat} (hst : s ≤ t) :
    (digits 10 (decimalOrbit 196 s)).length ≤ (digits 10 (decimalOrbit 196 t)).length := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ t ih =>
    by_cases h : s = t + 1
    · subst h; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (reverseAdd_length_ge _ (orbit196_pos t))

/-- Core Rank-Descent Lemma on the 196 orbit:
    if `root.allChecked root = true`, `(digits 10 (decimalOrbit 196 t0)).length ≥ k`,
    and `view (pairs (digits 10 (decimalOrbit 196 s))) k` has rank `r` in `root`,
    then `s < t0 + r + 1`. -/
theorem rank_descent_196 (root : RankTree) (hchk : root.allChecked root = true)
    (k t0 : Nat) (hk : 0 < k) (hw0 : k ≤ (digits 10 (decimalOrbit 196 t0)).length) :
    ∀ r s, root.lookup (pack19 (view (pairs (digits 10 (decimalOrbit 196 s))) k))
        (view (pairs (digits 10 (decimalOrbit 196 s))) k) = some r →
      s < t0 + r + 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s hlu
    by_cases hlt : s < t0 + 1
    · omega
    · -- s ≥ t0 + 1, so s - 1 ≥ t0 and width(x_{s-1}) ≥ k!
      have hsm1_ge : t0 ≤ s - 1 := by omega
      have hw_prev : k ≤ (digits 10 (decimalOrbit 196 (s - 1))).length :=
        Nat.le_trans hw0 (orbit196_length_mono hsm1_ge)
      have hstep : decimalOrbit 196 s = reverseAdd (decimalOrbit 196 (s - 1)) := by
        have h1 : s = (s - 1) + 1 := by omega
        conv_lhs => rw [h1]; rfl
      obtain ⟨u, hu, hproj⟩ := project_eq_of_le (decimalOrbit 196 (s - 1)) k
        (orbit196_pos (s - 1)) hk hw_prev
      rw [← hstep] at hproj
      obtain ⟨_, good, sym, _⟩ := real_run (decimalOrbit 196 (s - 1)) (orbit196_pos (s - 1))
      have hplen := pairs_length (digits 10 (decimalOrbit 196 (s - 1)))
      have hw_pos : 0 < (view (pairs (digits 10 (decimalOrbit 196 (s - 1)))) k).length := by
        rw [view_len]; exact hk
      have hw_dig0 : 0 < digit (view (pairs (digits 10 (decimalOrbit 196 (s - 1)))) k) 0 := by
        rw [view_digit _ hk]
        have hsym0 := sym 0 (by omega); rw [Nat.sub_zero] at hsym0
        rw [hsym0]
        exact (good ((pairs (digits 10 (decimalOrbit 196 (s - 1)))).length - 1) (by omega)).2 (by omega)
      have hw_le18 : ∀ i < (view (pairs (digits 10 (decimalOrbit 196 (s - 1)))) k).length,
          digit (view (pairs (digits 10 (decimalOrbit 196 (s - 1)))) k) i ≤ 18 := by
        intro i hi
        rw [view_len] at hi
        rw [view_digit _ hi]
        exact (good i (by omega)).1
      have hmem := mem_preds_of_project _ _ u hw_pos hw_dig0 hw_le18 hu hproj
      obtain ⟨r', hr'_lt, hlu'⟩ := lookup_step_lt root root hchk _ _ r hlu _ hmem
      have hs_prev := ih r' hr'_lt (s - 1) hlu'
      omega

/-! ### 4. Certified RankTrees (`1209`, `1110`, `1212`, `112995418`, `112995419`) -/

@@TREE_DEFS@@

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem tree_1209_checked : tree_1209.allChecked tree_1209 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem tree_1110_checked : tree_1110.allChecked tree_1110 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem tree_1212_checked : tree_1212.allChecked tree_1212 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem tree_112995418_checked : tree_112995418.allChecked tree_112995418 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem tree_112995419_checked : tree_112995419.allChecked tree_112995419 = true := by decide +kernel

/-- Helper: finite prefix non-palindromicity check on `decimalOrbit 196 t` for all `t ≤ 19`. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem orbit196_no_pal_le_19 :
    (List.range 20).all (fun t =>
      let ds := digits 10 (decimalOrbit 196 t)
      !(ds == ds.reverse)) = true := by
  decide +kernel

theorem orbit196_not_pal_of_le_19 (t : Nat) (ht : t ≤ 19) :
    ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  have h := List.all_eq_true.mp orbit196_no_pal_le_19 t (List.mem_range.mpr (by omega))
  intro hpal
  simp [IsPalindrome] at hpal
  simp [hpal] at h

/-- Width milestones along the 196 orbit: width 4 at t=2, width 5 at t=4, width 9 at t=13. -/
theorem orbit196_len_t2 : 4 ≤ (digits 10 (decimalOrbit 196 2)).length := by decide +kernel
theorem orbit196_len_t4 : 5 ≤ (digits 10 (decimalOrbit 196 4)).length := by decide +kernel
theorem orbit196_len_t13 : 9 ≤ (digits 10 (decimalOrbit 196 13)).length := by decide +kernel

/-- Leading digit prefix predicate (`front l 0 = d_0 ∧ ...`). -/
def StartsWith (pref : List Nat) (l : List Nat) : Prop :=
  pref.length ≤ l.length ∧ ∀ i < pref.length, front l i = digit pref i

private theorem map_front_eq_of_starts {pref l : List Nat} (h : StartsWith pref l) :
    (List.range pref.length).map (front l) = pref := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range]
    rw [h.2 i hj, get pref i hj]

/-! ### 5. Main All-Time, All-Width 196 Orbit Prefix Exclusions -/

/-- **Theorem 2.1 (Complete 3-Digit Prefix `120` Exclusion on 196):**
    No palindrome anywhere on the 196 orbit (at any time `t ≥ 0` and any width) begins with `120`.
    This closes the ENTIRE three-digit class `120` (`1200..1209`), the first closed cell in the
    `12*` row of P196's combined prefix table! -/
theorem orbit196_no_120 (t : Nat) (hpal : IsPalindrome 10 (decimalOrbit 196 t)) :
    ¬ StartsWith [1, 2, 0] (digits 10 (decimalOrbit 196 t)) := by
  intro hst
  by_cases hsmall : t ≤ 19
  · exact orbit196_not_pal_of_le_19 t hsmall hpal
  · -- t ≥ 20, so t = s + 2 with s ≥ 18, and length ≥ 9 ≥ 4
    have hlen4 : 4 ≤ (digits 10 (decimalOrbit 196 t)).length :=
      Nat.le_trans (by omega : 4 ≤ 9) (Nat.le_trans orbit196_len_t13 (orbit196_length_mono (by omega)))
    have hf0 : front (digits 10 (decimalOrbit 196 t)) 0 = 1 := hst.2 0 (by omega)
    have hf1 : front (digits 10 (decimalOrbit 196 t)) 1 = 2 := hst.2 1 (by omega)
    have hf2 : front (digits 10 (decimalOrbit 196 t)) 2 = 0 := hst.2 2 (by omega)
    have hd3_lt : front (digits 10 (decimalOrbit 196 t)) 3 < 10 := by
      obtain ⟨⟨rt⟩, _, _, _⟩ := real_run (decimalOrbit 196 (t - 1)) (orbit196_pos (t - 1))
      have hstep : decimalOrbit 196 t = reverseAdd (decimalOrbit 196 (t - 1)) := by
        have h1 : t = (t - 1) + 1 := by omega
        conv_lhs => rw [h1]; rfl
      rw [hstep] at hlen4 ⊢
      unfold front
      exact (rt.valid _ (by omega)).1
    by_cases hd3 : front (digits 10 (decimalOrbit 196 t)) 3 ≤ 8
    · -- 1200..1208: killed universally by `double_step_120_exclusion`!
      have h2 : decimalOrbit 196 t = reverseAdd (reverseAdd (decimalOrbit 196 (t - 2))) := by
        have h1 : t = (t - 2) + 2 := by omega
        conv_lhs => rw [h1]; rfl
      rw [h2] at hpal hlen4 hf0 hf1 hf2 hd3
      exact double_step_120_exclusion (decimalOrbit 196 (t - 2)) (orbit196_pos _) hpal
        ⟨hlen4, hf0, hf1, hf2, hd3⟩
    · -- 1209: killed by 32-node RankTree `tree_1209` (max rank 6 -> t - 1 < 2 + 6 + 1 = 9)!
      have hf3 : front (digits 10 (decimalOrbit 196 t)) 3 = 9 := by omega
      have hstep : decimalOrbit 196 t = reverseAdd (decimalOrbit 196 (t - 1)) := by
        have h1 : t = (t - 1) + 1 := by omega
        conv_lhs => rw [h1]; rfl
      have hnot_ov : ¬ ValidOverflowPrefix4
          (front (digits 10 (decimalOrbit 196 t)) 0)
          (front (digits 10 (decimalOrbit 196 t)) 1)
          (front (digits 10 (decimalOrbit 196 t)) 2)
          (front (digits 10 (decimalOrbit 196 t)) 3) := by
        unfold ValidOverflowPrefix4; omega
      have hfree : Free (pairs (digits 10 (decimalOrbit 196 (t - 1)))) := by
        rw [hstep] at hpal hlen4 hnot_ov
        rcases (decimal_palindrome_criterion _ (orbit196_pos (t - 1))).mp hpal with hf | hsp
        · exact hf
        · exact False.elim (hnot_ov (overflow_palindrome_prefix4 _ (orbit196_pos (t - 1)) hsp hlen4))
      have hview := view_eq_front_of_free (decimalOrbit 196 (t - 1)) 4 (orbit196_pos (t - 1)) hfree
        (hstep ▸ hpal) (hstep ▸ hlen4)
      rw [← hstep] at hview
      have hrow : view (pairs (digits 10 (decimalOrbit 196 (t - 1)))) 4 = [1, 2, 0, 9] := by
        rw [hview]
        change [front (digits 10 (decimalOrbit 196 t)) 0,
                front (digits 10 (decimalOrbit 196 t)) 1,
                front (digits 10 (decimalOrbit 196 t)) 2,
                front (digits 10 (decimalOrbit 196 t)) 3] = [1, 2, 0, 9]
        rw [hf0, hf1, hf2, hf3]
      have hlu : tree_1209.lookup (pack19 [1, 2, 0, 9]) [1, 2, 0, 9] = some 6 := by decide +kernel
      rw [← hrow] at hlu
      have hbound := rank_descent_196 tree_1209 tree_1209_checked 4 2 (by omega) orbit196_len_t2 6 (t - 1) hlu
      omega

/-- **Theorem 2.2 (Exclusion of P196 `leadone` Prefix `1110` on 196):**
    No palindrome anywhere on the 196 orbit begins with `1110`. -/
theorem orbit196_no_1110 (t : Nat) (hpal : IsPalindrome 10 (decimalOrbit 196 t)) :
    ¬ StartsWith [1, 1, 1, 0] (digits 10 (decimalOrbit 196 t)) := by
  intro hst
  by_cases hsmall : t ≤ 19
  · exact orbit196_not_pal_of_le_19 t hsmall hpal
  · have hlen4 : 4 ≤ (digits 10 (decimalOrbit 196 t)).length := hst.1
    have hf0 : front (digits 10 (decimalOrbit 196 t)) 0 = 1 := hst.2 0 (by omega)
    have hf1 : front (digits 10 (decimalOrbit 196 t)) 1 = 1 := hst.2 1 (by omega)
    have hf2 : front (digits 10 (decimalOrbit 196 t)) 2 = 1 := hst.2 2 (by omega)
    have hf3 : front (digits 10 (decimalOrbit 196 t)) 3 = 0 := hst.2 3 (by omega)
    have hstep : decimalOrbit 196 t = reverseAdd (decimalOrbit 196 (t - 1)) := by
      have h1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h1]; rfl
    have hnot_ov : ¬ ValidOverflowPrefix4
        (front (digits 10 (decimalOrbit 196 t)) 0)
        (front (digits 10 (decimalOrbit 196 t)) 1)
        (front (digits 10 (decimalOrbit 196 t)) 2)
        (front (digits 10 (decimalOrbit 196 t)) 3) := by
      unfold ValidOverflowPrefix4; omega
    have hfree : Free (pairs (digits 10 (decimalOrbit 196 (t - 1)))) := by
      rw [hstep] at hpal hlen4 hnot_ov
      rcases (decimal_palindrome_criterion _ (orbit196_pos (t - 1))).mp hpal with hf | hsp
      · exact hf
      · exact False.elim (hnot_ov (overflow_palindrome_prefix4 _ (orbit196_pos (t - 1)) hsp hlen4))
    have hview := view_eq_front_of_free (decimalOrbit 196 (t - 1)) 4 (orbit196_pos (t - 1)) hfree
      (hstep ▸ hpal) (hstep ▸ hlen4)
    rw [← hstep, map_front_eq_of_starts hst] at hview
    have hlu : tree_1110.lookup (pack19 [1, 1, 1, 0]) [1, 1, 1, 0] = some 8 := by decide +kernel
    rw [← hview] at hlu
    have hbound := rank_descent_196 tree_1110 tree_1110_checked 4 2 (by omega) orbit196_len_t2 8 (t - 1) hlu
    omega

/-- **Theorem 2.3 (Exclusion of P196 `leadone` Prefix `1212` on 196):**
    No palindrome anywhere on the 196 orbit begins with `1212`. -/
theorem orbit196_no_1212 (t : Nat) (hpal : IsPalindrome 10 (decimalOrbit 196 t)) :
    ¬ StartsWith [1, 2, 1, 2] (digits 10 (decimalOrbit 196 t)) := by
  intro hst
  by_cases hsmall : t ≤ 19
  · exact orbit196_not_pal_of_le_19 t hsmall hpal
  · have hlen5 : 5 ≤ (digits 10 (decimalOrbit 196 t)).length :=
      Nat.le_trans (by omega : 5 ≤ 9) (Nat.le_trans orbit196_len_t13 (orbit196_length_mono (by omega)))
    have hlen4 : 4 ≤ (digits 10 (decimalOrbit 196 t)).length := by omega
    have hf0 : front (digits 10 (decimalOrbit 196 t)) 0 = 1 := hst.2 0 (by omega)
    have hf1 : front (digits 10 (decimalOrbit 196 t)) 1 = 2 := hst.2 1 (by omega)
    have hf2 : front (digits 10 (decimalOrbit 196 t)) 2 = 1 := hst.2 2 (by omega)
    have hf3 : front (digits 10 (decimalOrbit 196 t)) 3 = 2 := hst.2 3 (by omega)
    have hstep : decimalOrbit 196 t = reverseAdd (decimalOrbit 196 (t - 1)) := by
      have h1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h1]; rfl
    have hnot_ov : ¬ ValidOverflowPrefix4
        (front (digits 10 (decimalOrbit 196 t)) 0)
        (front (digits 10 (decimalOrbit 196 t)) 1)
        (front (digits 10 (decimalOrbit 196 t)) 2)
        (front (digits 10 (decimalOrbit 196 t)) 3) := by
      unfold ValidOverflowPrefix4; omega
    have hfree : Free (pairs (digits 10 (decimalOrbit 196 (t - 1)))) := by
      rw [hstep] at hpal hlen4 hnot_ov
      rcases (decimal_palindrome_criterion _ (orbit196_pos (t - 1))).mp hpal with hf | hsp
      · exact hf
      · exact False.elim (hnot_ov (overflow_palindrome_prefix4 _ (orbit196_pos (t - 1)) hsp hlen4))
    have hview := view_eq_front_of_free (decimalOrbit 196 (t - 1)) 5 (orbit196_pos (t - 1)) hfree
      (hstep ▸ hpal) (hstep ▸ hlen5)
    rw [← hstep] at hview
    have hd4_lt : front (digits 10 (decimalOrbit 196 t)) 4 < 10 := by
      obtain ⟨⟨rt⟩, _, _, _⟩ := real_run (decimalOrbit 196 (t - 1)) (orbit196_pos (t - 1))
      rw [hstep] at hlen5 ⊢
      unfold front
      exact (rt.valid _ (by omega)).1
    set d4 := front (digits 10 (decimalOrbit 196 t)) 4
    have hrow : view (pairs (digits 10 (decimalOrbit 196 (t - 1)))) 5 = [1, 2, 1, 2, d4] := by
      rw [hview]
      change [front (digits 10 (decimalOrbit 196 t)) 0,
              front (digits 10 (decimalOrbit 196 t)) 1,
              front (digits 10 (decimalOrbit 196 t)) 2,
              front (digits 10 (decimalOrbit 196 t)) 3,
              front (digits 10 (decimalOrbit 196 t)) 4] = [1, 2, 1, 2, d4]
      rw [hf0, hf1, hf2, hf3]
    have hroots : (List.range 10).all (fun d =>
        match tree_1212.lookup (pack19 [1, 2, 1, 2, d]) [1, 2, 1, 2, d] with
        | some r => decide (r ≤ 8)
        | none => false) = true := by decide +kernel
    have hroot_d := List.all_eq_true.mp hroots d4 (List.mem_range.mpr hd4_lt)
    cases hlu : tree_1212.lookup (pack19 [1, 2, 1, 2, d4]) [1, 2, 1, 2, d4] with
    | none => simp [hlu] at hroot_d
    | some r =>
      simp [hlu] at hroot_d
      rw [← hrow] at hlu
      have hbound := rank_descent_196 tree_1212 tree_1212_checked 5 4 (by omega) orbit196_len_t4 r (t - 1) hlu
      omega

/-- **Theorem 2.4 (All-Time Exclusion of `112995418` on 196):**
    Removes the Python-completeness trust gap reported in `LYC_001_007.md`. -/
theorem orbit196_no_112995418 (t : Nat) (hpal : IsPalindrome 10 (decimalOrbit 196 t)) :
    ¬ StartsWith [1, 1, 2, 9, 9, 5, 4, 1, 8] (digits 10 (decimalOrbit 196 t)) := by
  intro hst
  by_cases hsmall : t ≤ 19
  · exact orbit196_not_pal_of_le_19 t hsmall hpal
  · have hlen9 : 9 ≤ (digits 10 (decimalOrbit 196 t)).length := hst.1
    have hlen4 : 4 ≤ (digits 10 (decimalOrbit 196 t)).length := by omega
    have hf0 : front (digits 10 (decimalOrbit 196 t)) 0 = 1 := hst.2 0 (by omega)
    have hf1 : front (digits 10 (decimalOrbit 196 t)) 1 = 1 := hst.2 1 (by omega)
    have hf2 : front (digits 10 (decimalOrbit 196 t)) 2 = 2 := hst.2 2 (by omega)
    have hf3 : front (digits 10 (decimalOrbit 196 t)) 3 = 9 := hst.2 3 (by omega)
    have hstep : decimalOrbit 196 t = reverseAdd (decimalOrbit 196 (t - 1)) := by
      have h1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h1]; rfl
    have hnot_ov : ¬ ValidOverflowPrefix4
        (front (digits 10 (decimalOrbit 196 t)) 0)
        (front (digits 10 (decimalOrbit 196 t)) 1)
        (front (digits 10 (decimalOrbit 196 t)) 2)
        (front (digits 10 (decimalOrbit 196 t)) 3) := by
      unfold ValidOverflowPrefix4; omega
    have hfree : Free (pairs (digits 10 (decimalOrbit 196 (t - 1)))) := by
      rw [hstep] at hpal hlen4 hnot_ov
      rcases (decimal_palindrome_criterion _ (orbit196_pos (t - 1))).mp hpal with hf | hsp
      · exact hf
      · exact False.elim (hnot_ov (overflow_palindrome_prefix4 _ (orbit196_pos (t - 1)) hsp hlen4))
    have hview := view_eq_front_of_free (decimalOrbit 196 (t - 1)) 9 (orbit196_pos (t - 1)) hfree
      (hstep ▸ hpal) (hstep ▸ hlen9)
    rw [← hstep, map_front_eq_of_starts hst] at hview
    have hlu : tree_112995418.lookup (pack19 [1, 1, 2, 9, 9, 5, 4, 1, 8])
        [1, 1, 2, 9, 9, 5, 4, 1, 8] = some 4 := by decide +kernel
    rw [← hview] at hlu
    have hbound := rank_descent_196 tree_112995418 tree_112995418_checked 9 13 (by omega)
      orbit196_len_t13 4 (t - 1) hlu
    omega

/-- **Theorem 2.5 (All-Time Exclusion of `112995419` on 196):**
    Removes the Python-completeness trust gap reported in `LYC_001_007.md`. -/
theorem orbit196_no_112995419 (t : Nat) (hpal : IsPalindrome 10 (decimalOrbit 196 t)) :
    ¬ StartsWith [1, 1, 2, 9, 9, 5, 4, 1, 9] (digits 10 (decimalOrbit 196 t)) := by
  intro hst
  by_cases hsmall : t ≤ 19
  · exact orbit196_not_pal_of_le_19 t hsmall hpal
  · have hlen9 : 9 ≤ (digits 10 (decimalOrbit 196 t)).length := hst.1
    have hlen4 : 4 ≤ (digits 10 (decimalOrbit 196 t)).length := by omega
    have hf0 : front (digits 10 (decimalOrbit 196 t)) 0 = 1 := hst.2 0 (by omega)
    have hf1 : front (digits 10 (decimalOrbit 196 t)) 1 = 1 := hst.2 1 (by omega)
    have hf2 : front (digits 10 (decimalOrbit 196 t)) 2 = 2 := hst.2 2 (by omega)
    have hf3 : front (digits 10 (decimalOrbit 196 t)) 3 = 9 := hst.2 3 (by omega)
    have hstep : decimalOrbit 196 t = reverseAdd (decimalOrbit 196 (t - 1)) := by
      have h1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [h1]; rfl
    have hnot_ov : ¬ ValidOverflowPrefix4
        (front (digits 10 (decimalOrbit 196 t)) 0)
        (front (digits 10 (decimalOrbit 196 t)) 1)
        (front (digits 10 (decimalOrbit 196 t)) 2)
        (front (digits 10 (decimalOrbit 196 t)) 3) := by
      unfold ValidOverflowPrefix4; omega
    have hfree : Free (pairs (digits 10 (decimalOrbit 196 (t - 1)))) := by
      rw [hstep] at hpal hlen4 hnot_ov
      rcases (decimal_palindrome_criterion _ (orbit196_pos (t - 1))).mp hpal with hf | hsp
      · exact hf
      · exact False.elim (hnot_ov (overflow_palindrome_prefix4 _ (orbit196_pos (t - 1)) hsp hlen4))
    have hview := view_eq_front_of_free (decimalOrbit 196 (t - 1)) 9 (orbit196_pos (t - 1)) hfree
      (hstep ▸ hpal) (hstep ▸ hlen9)
    rw [← hstep, map_front_eq_of_starts hst] at hview
    have hlu : tree_112995419.lookup (pack19 [1, 1, 2, 9, 9, 5, 4, 1, 9])
        [1, 1, 2, 9, 9, 5, 4, 1, 9] = some 4 := by decide +kernel
    rw [← hview] at hlu
    have hbound := rank_descent_196 tree_112995419 tree_112995419_checked 9 13 (by omega)
      orbit196_len_t13 4 (t - 1) hlu
    omega

/-! ### 6. One-Extra-Column Lifting Obstructions for `1123` Cycles (k = 4, 5, 6) -/

@@CYC_DEFS@@

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cyc1123_k4_excluded : Excluded path1123_k4 := by apply exclude; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cyc1123_k5_excluded : Excluded path1123_k5 := by apply exclude; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cyc1123_k6_excluded : Excluded path1123_k6 := by apply exclude; decide +kernel

#print axioms double_step_120_exclusion
#print axioms mem_preds_of_project
#print axioms orbit196_no_120
#print axioms orbit196_no_1110
#print axioms orbit196_no_1212
#print axioms orbit196_no_112995418
#print axioms orbit196_no_112995419
#print axioms cyc1123_k4_excluded
#print axioms cyc1123_k5_excluded
#print axioms cyc1123_k6_excluded

end Continuum.Research.Line2
""".replace("@@TREE_DEFS@@", "\n".join(tree_defs)).replace("@@CYC_DEFS@@", "\n".join(cyc_defs))

with open(os.path.join(LEAN_DIR, "Line2RankCertificates.lean"), "w", encoding="utf-8") as f:
    f.write(line2_lean)
print("Wrote lean/Line2RankCertificates.lean")
