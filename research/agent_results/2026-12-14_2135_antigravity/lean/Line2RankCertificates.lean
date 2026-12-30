import Continuum.Criterion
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

def tree_1209 : RankTree :=
  (.node 89360 [3,10,0,13] 0 (.node 63119 [1,16,3,9] 0 (.node 39173 [14,9,13,5] 3 (.node 35753 [14,0,4,5] 2 (.node 28165 [7,0,2,4] 1 (.node 14447 [7,0,2,2] 1 .leaf .leaf) .leaf) (.node 39002 [14,0,13,5] 3 .leaf .leaf)) (.node 56260 [1,16,3,8] 0 (.node 48742 [7,0,2,7] 1 .leaf .leaf) (.node 61770 [1,2,0,9] 6 .leaf .leaf))) (.node 75642 [3,10,0,11] 0 (.node 63275 [5,5,4,9] 4 (.node 63189 [14,0,4,9] 2 .leaf .leaf) (.node 65180 [10,10,9,9] 5 .leaf .leaf)) (.node 84481 [7,0,6,12] 2 (.node 82501 [3,10,0,12] 0 .leaf .leaf) (.node 88167 [7,4,16,12] 2 .leaf .leaf)))) (.node 113945 [2,12,11,16] 1 (.node 100733 [14,0,13,14] 2 (.node 97570 [5,5,4,14] 3 (.node 97484 [14,0,4,14] 2 .leaf .leaf) (.node 100227 [2,12,11,14] 1 .leaf .leaf)) (.node 110659 [3,10,2,16] 1 (.node 100904 [14,9,13,14] 3 .leaf .leaf) (.node 112502 [3,12,7,16] 1 .leaf .leaf))) (.node 123748 [1,15,0,18] 0 (.node 118523 [1,6,5,17] 0 (.node 115603 [7,4,16,16] 2 .leaf .leaf) (.node 118776 [7,0,6,17] 1 .leaf .leaf)) (.node 125382 [1,6,5,18] 0 (.node 124377 [3,10,2,18] 0 .leaf .leaf) (.node 126220 [3,12,7,18] 1 .leaf .leaf)))))

def tree_1110 : RankTree :=
  (.node 65522 [10,9,10,9] 5 (.node 30193 [2,12,7,4] 1 (.node 13054 [1,3,17,1] 0 (.node 6697 [9,10,18,0] 3 (.node 3355 [11,5,9,0] 0 (.node 381 [1,1,1,0] 8 .leaf .leaf) (.node 6604 [11,5,18,0] 3 .leaf .leaf)) (.node 7316 [1,5,1,1] 0 (.node 6775 [11,14,18,0] 3 .leaf .leaf) .leaf)) (.node 29033 [1,8,4,4] 0 (.node 16475 [2,12,7,2] 1 (.node 14632 [2,10,2,2] 1 .leaf .leaf) (.node 19913 [1,3,17,2] 0 .leaf .leaf)) (.node 29426 [14,9,5,4] 3 (.node 29246 [5,0,5,4] 2 .leaf .leaf) .leaf))) (.node 56469 [1,8,4,8] 0 (.node 46343 [2,7,14,6] 1 (.node 32932 [5,4,15,4] 2 (.node 32625 [2,7,14,4] 1 .leaf .leaf) (.node 33631 [1,3,17,4] 0 .leaf .leaf)) (.node 49610 [1,8,4,7] 0 (.node 49040 [1,16,2,7] 0 .leaf .leaf) .leaf)) (.node 64925 [2,16,8,9] 1 (.node 64908 [4,15,8,9] 5 (.node 62758 [1,16,2,9] 0 .leaf .leaf) .leaf) (.node 65351 [10,0,10,9] 7 (.node 64947 [5,17,8,9] 2 .leaf .leaf) .leaf)))) (.node 91157 [14,9,5,13] 3 (.node 68506 [11,14,18,9] 3 (.node 68335 [11,5,18,9] 3 (.node 67227 [5,4,15,9] 4 (.node 66920 [2,7,14,9] 4 .leaf .leaf) (.node 67926 [1,3,17,9] 0 .leaf .leaf)) (.node 68462 [5,12,18,9] 2 (.node 68428 [9,10,18,9] 6 .leaf .leaf) .leaf)) (.node 76647 [1,6,3,11] 0 (.node 71806 [5,17,8,10] 2 (.node 71767 [4,15,8,10] 2 .leaf .leaf) .leaf) (.node 83506 [1,6,3,12] 0 (.node 79864 [7,4,12,11] 2 .leaf .leaf) .leaf))) (.node 114159 [7,4,12,16] 2 (.node 101063 [2,18,13,14] 1 (.node 99220 [2,16,8,14] 1 (.node 99203 [4,15,8,14] 2 .leaf .leaf) (.node 99242 [5,17,8,14] 2 .leaf .leaf)) (.node 104921 [3,12,5,15] 1 (.node 102757 [5,12,18,14] 2 .leaf .leaf) .leaf)) (.node 119797 [2,16,8,17] 1 (.node 118941 [1,9,6,17] 0 (.node 114781 [2,18,13,16] 1 .leaf .leaf) .leaf) (.node 125800 [1,9,6,18] 0 (.node 125498 [3,12,5,18] 1 .leaf .leaf) .leaf)))))

def tree_1212 : RankTree :=
  (.node 1090588 [7,0,0,7,8] 0 (.node 572777 [3,12,9,7,4] 1 (.node 274760 [1,2,1,2,2] 8 (.node 144239 [10,10,0,2,1] 5 (.node 68604 [14,0,0,10,0] 1 (.node 24131 [1,16,9,3,0] 0 (.node 13747 [10,1,0,2,0] 3 (.node 6959 [5,5,0,1,0] 4 (.node 6873 [14,0,0,1,0] 1 .leaf .leaf) .leaf) (.node 14118 [1,2,1,2,0] 0 (.node 13918 [10,10,0,2,0] 5 .leaf .leaf) .leaf)) (.node 37910 [5,0,10,5,0] 2 (.node 34302 [7,0,0,5,0] 0 (.node 29185 [1,16,4,4,0] 0 .leaf .leaf) .leaf) (.node 58352 [3,12,9,8,0] 1 (.node 51493 [3,12,9,7,0] 1 .leaf .leaf) .leaf))) (.node 104444 [1,6,4,15,0] 0 (.node 75478 [10,1,0,11,0] 3 (.node 72069 [2,12,9,10,0] 0 (.node 72024 [14,9,9,10,0] 3 .leaf .leaf) .leaf) (.node 78898 [10,10,9,11,0] 3 (.node 75649 [10,10,0,11,0] 5 .leaf .leaf) .leaf)) (.node 137194 [14,0,0,1,1] 1 (.node 113964 [2,13,11,16,0] 1 (.node 106217 [7,4,9,15,0] 2 .leaf .leaf) .leaf) (.node 144068 [10,1,0,2,1] 3 (.node 137280 [5,5,0,1,1] 4 .leaf .leaf) .leaf)))) (.node 205970 [10,10,0,11,1] 5 (.node 181814 [3,12,9,7,1] 1 (.node 159506 [1,16,4,4,1] 0 (.node 154452 [1,16,9,3,1] 0 (.node 144439 [1,2,1,2,1] 8 .leaf .leaf) .leaf) (.node 168231 [5,0,10,5,1] 2 (.node 164623 [7,0,0,5,1] 0 .leaf .leaf) .leaf)) (.node 202345 [14,9,9,10,1] 3 (.node 198925 [14,0,0,10,1] 1 (.node 188673 [3,12,9,8,1] 1 .leaf .leaf) .leaf) (.node 205799 [10,1,0,11,1] 3 (.node 202390 [2,12,9,10,1] 1 .leaf .leaf) .leaf))) (.node 250256 [7,4,9,17,1] 2 (.node 234765 [1,6,4,15,1] 0 (.node 221070 [5,7,4,13,1] 2 (.node 209219 [10,10,9,11,1] 3 .leaf .leaf) .leaf) (.node 241624 [1,6,4,16,1] 0 (.node 236538 [7,4,9,15,1] 2 .leaf .leaf) .leaf)) (.node 274389 [10,1,0,2,2] 3 (.node 267601 [5,5,0,1,2] 4 (.node 267515 [14,0,0,1,2] 1 .leaf .leaf) .leaf) (.node 274560 [10,10,0,2,2] 5 .leaf .leaf))))) (.node 426076 [1,5,2,5,3] 0 (.node 336291 [10,10,0,11,2] 5 (.node 308662 [7,0,0,7,2] 0 (.node 294944 [7,0,0,5,2] 0 (.node 289827 [1,16,4,4,2] 0 (.node 284773 [1,16,9,3,2] 0 .leaf .leaf) .leaf) (.node 298552 [5,0,10,5,2] 2 (.node 295755 [1,5,2,5,2] 0 .leaf .leaf) .leaf)) (.node 332666 [14,9,9,10,2] 3 (.node 329246 [14,0,0,10,2] 1 (.node 312135 [3,12,9,7,2] 1 .leaf .leaf) .leaf) (.node 336120 [10,1,0,11,2] 3 (.node 332711 [2,12,9,10,2] 1 .leaf .leaf) .leaf))) (.node 397922 [5,5,0,1,3] 4 (.node 371945 [1,6,4,16,2] 0 (.node 366859 [7,4,9,15,2] 2 (.node 339540 [10,10,9,11,2] 3 .leaf .leaf) .leaf) (.node 380577 [7,4,9,17,2] 2 (.node 374606 [2,13,11,16,2] 1 .leaf .leaf) .leaf)) (.node 405081 [1,2,1,2,3] 6 (.node 404881 [10,10,0,2,3] 5 (.node 404710 [10,1,0,2,3] 3 .leaf .leaf) .leaf) (.node 425265 [7,0,0,5,3] 0 .leaf .leaf)))) (.node 510898 [7,4,9,17,3] 2 (.node 463032 [2,12,9,10,3] 1 (.node 438983 [7,0,0,7,3] 0 (.node 435642 [10,14,9,6,3] 3 (.node 428873 [5,0,10,5,3] 2 .leaf .leaf) .leaf) (.node 449315 [3,12,9,8,3] 1 (.node 442456 [3,12,9,7,3] 1 .leaf .leaf) .leaf)) (.node 469861 [10,10,9,11,3] 3 (.node 466612 [10,10,0,11,3] 5 (.node 466441 [10,1,0,11,3] 3 .leaf .leaf) .leaf) (.node 502266 [1,6,4,16,3] 0 (.node 497180 [7,4,9,15,3] 2 .leaf .leaf) .leaf))) (.node 555593 [14,0,0,5,4] 1 (.node 535202 [10,10,0,2,4] 5 (.node 535031 [10,1,0,2,4] 3 (.node 528157 [14,0,0,1,4] 1 .leaf .leaf) .leaf) (.node 555586 [7,0,0,5,4] 0 (.node 535402 [1,2,1,2,4] 6 .leaf .leaf) .leaf)) (.node 563256 [1,5,2,6,4] 0 (.node 559194 [5,0,10,5,4] 2 (.node 556397 [1,5,2,5,4] 0 .leaf .leaf) .leaf) (.node 569304 [7,0,0,7,4] 0 .leaf .leaf)))))) (.node 819836 [5,0,10,5,6] 2 (.node 693577 [1,5,2,6,5] 0 (.node 627501 [7,4,9,15,4] 2 (.node 596933 [10,10,0,11,4] 5 (.node 591510 [2,10,4,10,4] 1 (.node 589888 [14,0,0,10,4] 1 (.node 579636 [3,12,9,8,4] 1 .leaf .leaf) .leaf) (.node 596762 [10,1,0,11,4] 3 (.node 593308 [14,9,9,10,4] 3 .leaf .leaf) .leaf)) (.node 617324 [14,0,0,14,4] 1 (.node 607071 [2,12,9,12,4] 1 (.node 600182 [10,10,9,11,4] 3 .leaf .leaf) .leaf) (.node 620744 [14,9,9,14,4] 3 (.node 617976 [1,16,1,14,4] 0 .leaf .leaf) .leaf))) (.node 665352 [10,1,0,2,5] 3 (.node 642088 [2,12,11,17,4] 1 (.node 640284 [3,12,6,17,4] 1 (.node 632587 [1,6,4,16,4] 0 .leaf .leaf) .leaf) (.node 658564 [5,5,0,1,5] 4 (.node 658478 [14,0,0,1,5] 1 .leaf .leaf) .leaf)) (.node 685907 [7,0,0,5,5] 0 (.node 665723 [1,2,1,2,5] 6 (.node 665523 [10,10,0,2,5] 5 .leaf .leaf) .leaf) (.node 689515 [5,0,10,5,5] 2 (.node 685914 [14,0,0,5,5] 1 .leaf .leaf) .leaf)))) (.node 757822 [7,4,9,15,5] 2 (.node 730503 [10,10,9,11,5] 3 (.node 723629 [14,9,9,10,5] 3 (.node 721831 [2,10,4,10,5] 1 (.node 720209 [14,0,0,10,5] 1 .leaf .leaf) .leaf) (.node 727254 [10,10,0,11,5] 5 (.node 727083 [10,1,0,11,5] 3 .leaf .leaf) .leaf)) (.node 747645 [14,0,0,14,5] 1 (.node 742354 [5,7,4,13,5] 2 (.node 737392 [2,12,9,12,5] 1 .leaf .leaf) .leaf) (.node 751065 [14,9,9,14,5] 3 (.node 748297 [1,16,1,14,5] 0 .leaf .leaf) .leaf))) (.node 795673 [10,1,0,2,6] 3 (.node 777464 [3,12,6,18,5] 0 (.node 772409 [2,12,11,17,5] 1 (.node 770605 [3,12,6,17,5] 1 .leaf .leaf) .leaf) (.node 788885 [5,5,0,1,6] 4 (.node 788799 [14,0,0,1,6] 1 .leaf .leaf) .leaf)) (.node 816228 [7,0,0,5,6] 0 (.node 796044 [1,2,1,2,6] 6 (.node 795844 [10,10,0,2,6] 5 .leaf .leaf) .leaf) (.node 816235 [14,0,0,5,6] 1 .leaf .leaf))))) (.node 946549 [7,0,0,5,7] 0 (.node 881386 [14,9,9,14,6] 3 (.node 857404 [10,1,0,11,6] 3 (.node 850530 [14,0,0,10,6] 1 (.node 829946 [7,0,0,7,6] 0 (.node 823898 [1,5,2,6,6] 0 .leaf .leaf) .leaf) (.node 853950 [14,9,9,10,6] 3 (.node 852152 [2,10,4,10,6] 1 .leaf .leaf) .leaf)) (.node 867713 [2,12,9,12,6] 1 (.node 860824 [10,10,9,11,6] 3 (.node 857575 [10,10,0,11,6] 5 .leaf .leaf) .leaf) (.node 878618 [1,16,1,14,6] 0 (.node 877966 [14,0,0,14,6] 1 .leaf .leaf) .leaf))) (.node 919120 [14,0,0,1,7] 1 (.node 901861 [7,4,9,17,6] 2 (.node 900926 [3,12,6,17,6] 1 (.node 888143 [7,4,9,15,6] 2 .leaf .leaf) .leaf) (.node 907785 [3,12,6,18,6] 0 (.node 902730 [2,12,11,17,6] 1 .leaf .leaf) .leaf)) (.node 926165 [10,10,0,2,7] 5 (.node 925994 [10,1,0,2,7] 3 (.node 919206 [5,5,0,1,7] 4 .leaf .leaf) .leaf) (.node 926365 [1,2,1,2,7] 6 .leaf .leaf)))) (.node 1011707 [14,9,9,14,7] 3 (.node 984271 [14,9,9,10,7] 3 (.node 960267 [7,0,0,7,7] 0 (.node 950157 [5,0,10,5,7] 2 (.node 946556 [14,0,0,5,7] 1 .leaf .leaf) .leaf) (.node 982473 [2,10,4,10,7] 1 (.node 980851 [14,0,0,10,7] 1 .leaf .leaf) .leaf)) (.node 991145 [10,10,9,11,7] 3 (.node 987896 [10,10,0,11,7] 5 (.node 987725 [10,1,0,11,7] 3 .leaf .leaf) .leaf) (.node 1008287 [14,0,0,14,7] 1 (.node 998034 [2,12,9,12,7] 1 .leaf .leaf) .leaf))) (.node 1049527 [5,5,0,1,8] 4 (.node 1032182 [7,4,9,17,7] 2 (.node 1031247 [3,12,6,17,7] 1 (.node 1018464 [7,4,9,15,7] 2 .leaf .leaf) .leaf) (.node 1038106 [3,12,6,18,7] 0 (.node 1033051 [2,12,11,17,7] 1 .leaf .leaf) .leaf)) (.node 1076877 [14,0,0,5,8] 1 (.node 1076870 [7,0,0,5,8] 0 (.node 1056686 [1,2,1,2,8] 6 .leaf .leaf) .leaf) (.node 1080478 [5,0,10,5,8] 2 .leaf .leaf))))))) (.node 1708091 [10,10,0,2,13] 5 (.node 1425343 [1,6,15,17,10] 0 (.node 1279106 [7,4,9,15,9] 2 (.node 1207284 [5,5,0,5,9] 6 (.node 1162503 [7,4,9,17,8] 2 (.node 1138608 [14,0,0,14,8] 1 (.node 1128355 [2,12,9,12,8] 1 (.node 1112794 [2,10,4,10,8] 1 .leaf .leaf) .leaf) (.node 1161568 [3,12,6,17,8] 1 (.node 1142028 [14,9,9,14,8] 3 .leaf .leaf) .leaf)) (.node 1186614 [7,0,0,2,9] 0 (.node 1168427 [3,12,6,18,8] 0 (.node 1163372 [2,12,11,17,8] 1 .leaf .leaf) .leaf) (.node 1207198 [14,0,0,5,9] 1 (.node 1187007 [1,2,1,2,9] 6 .leaf .leaf) .leaf))) (.node 1248538 [10,10,0,11,9] 7 (.node 1241493 [14,0,0,10,9] 1 (.node 1222577 [3,12,4,7,9] 1 (.node 1220909 [7,0,0,7,9] 0 .leaf .leaf) .leaf) (.node 1248367 [10,1,0,11,9] 3 (.node 1244913 [14,9,9,10,9] 3 .leaf .leaf) .leaf)) (.node 1258676 [2,12,9,12,9] 5 (.node 1256833 [2,10,4,12,9] 1 (.node 1251787 [10,10,9,11,9] 3 .leaf .leaf) .leaf) (.node 1277318 [5,5,4,15,9] 2 (.node 1274052 [7,4,14,14,9] 2 .leaf .leaf) .leaf)))) (.node 1337605 [5,5,0,5,10] 4 (.node 1306825 [5,0,10,0,10] 2 (.node 1293693 [2,12,11,17,9] 1 (.node 1291889 [3,12,6,17,9] 1 (.node 1284192 [1,6,4,16,9] 4 .leaf .leaf) .leaf) (.node 1303217 [7,0,0,0,10] 0 (.node 1295022 [1,6,15,17,9] 0 .leaf .leaf) .leaf)) (.node 1317128 [10,10,0,2,10] 5 (.node 1316957 [10,1,0,2,10] 3 (.node 1310083 [14,0,0,1,10] 1 .leaf .leaf) .leaf) (.node 1327341 [1,16,9,3,10] 0 (.node 1325536 [1,16,4,3,10] 0 .leaf .leaf) .leaf))) (.node 1378859 [10,10,0,11,10] 3 (.node 1371814 [14,0,0,10,10] 1 (.node 1359757 [3,12,4,8,10] 1 (.node 1352898 [3,12,4,7,10] 1 .leaf .leaf) .leaf) (.node 1378688 [10,1,0,11,10] 3 (.node 1375234 [14,9,9,10,10] 3 .leaf .leaf) .leaf)) (.node 1404373 [7,4,14,14,10] 2 (.node 1387154 [2,10,4,12,10] 1 (.node 1382108 [10,10,9,11,10] 3 .leaf .leaf) .leaf) (.node 1407639 [5,5,4,15,10] 2 .leaf .leaf))))) (.node 1567467 [5,0,10,0,12] 2 (.node 1505555 [14,9,9,10,11] 3 (.node 1455857 [1,16,4,3,11] 0 (.node 1440404 [14,0,0,1,11] 1 (.node 1437146 [5,0,10,0,11] 2 (.node 1433538 [7,0,0,0,11] 0 .leaf .leaf) .leaf) (.node 1447449 [10,10,0,2,11] 5 (.node 1447278 [10,1,0,2,11] 3 .leaf .leaf) .leaf)) (.node 1483219 [3,12,4,7,11] 1 (.node 1467926 [5,5,0,5,11] 4 (.node 1457662 [1,16,9,3,11] 0 .leaf .leaf) .leaf) (.node 1502135 [14,0,0,10,11] 1 (.node 1490078 [3,12,4,8,11] 1 .leaf .leaf) .leaf))) (.node 1537960 [5,5,4,15,11] 2 (.node 1512429 [10,10,9,11,11] 3 (.node 1509180 [10,10,0,11,11] 3 (.node 1509009 [10,1,0,11,11] 3 .leaf .leaf) .leaf) (.node 1534694 [7,4,14,14,11] 2 (.node 1517475 [2,10,4,12,11] 1 .leaf .leaf) .leaf)) (.node 1558913 [1,6,5,18,11] 0 (.node 1558020 [1,16,2,18,11] 0 (.node 1548412 [7,4,14,16,11] 1 .leaf .leaf) .leaf) (.node 1563859 [7,0,0,0,12] 0 .leaf .leaf)))) (.node 1647796 [2,10,4,12,12] 1 (.node 1598247 [5,5,0,5,12] 4 (.node 1577770 [10,10,0,2,12] 5 (.node 1577599 [10,1,0,2,12] 3 (.node 1577577 [7,0,0,2,12] 0 .leaf .leaf) .leaf) (.node 1587983 [1,16,9,3,12] 0 (.node 1586178 [1,16,4,3,12] 0 .leaf .leaf) .leaf)) (.node 1639330 [10,1,0,11,12] 3 (.node 1613540 [3,12,4,7,12] 1 (.node 1608531 [10,14,9,6,12] 3 .leaf .leaf) .leaf) (.node 1642750 [10,10,9,11,12] 3 (.node 1639501 [10,10,0,11,12] 3 .leaf .leaf) .leaf))) (.node 1694180 [7,0,0,0,13] 0 (.node 1678733 [7,4,14,16,12] 1 (.node 1668281 [5,5,4,15,12] 2 (.node 1665015 [7,4,14,14,12] 2 .leaf .leaf) .leaf) (.node 1689234 [1,6,5,18,12] 0 (.node 1688341 [1,16,2,18,12] 0 .leaf .leaf) .leaf)) (.node 1707898 [7,0,0,2,13] 0 (.node 1701046 [14,0,0,1,13] 1 (.node 1697788 [5,0,10,0,13] 2 .leaf .leaf) .leaf) (.node 1707920 [10,1,0,2,13] 3 .leaf .leaf)))))) (.node 2026839 [14,9,9,10,15] 3 (.node 1858889 [5,5,0,5,14] 4 (.node 1793633 [14,9,9,14,13] 3 (.node 1766197 [14,9,9,10,13] 3 (.node 1743861 [3,12,4,7,13] 1 (.node 1728568 [5,5,0,5,13] 4 (.node 1728482 [14,0,0,5,13] 1 .leaf .leaf) .leaf) (.node 1762777 [14,0,0,10,13] 1 (.node 1750720 [3,12,4,8,13] 1 .leaf .leaf) .leaf)) (.node 1773071 [10,10,9,11,13] 3 (.node 1769822 [10,10,0,11,13] 3 (.node 1769651 [10,1,0,11,13] 3 .leaf .leaf) .leaf) (.node 1790213 [14,0,0,14,13] 1 (.node 1778117 [2,10,4,12,13] 1 .leaf .leaf) .leaf))) (.node 1831367 [14,0,0,1,14] 1 (.node 1809054 [7,4,14,16,13] 1 (.node 1798602 [5,5,4,15,13] 2 (.node 1795336 [7,4,14,14,13] 2 .leaf .leaf) .leaf) (.node 1819555 [1,6,5,18,13] 0 (.node 1818662 [1,16,2,18,13] 0 .leaf .leaf) .leaf)) (.node 1838412 [10,10,0,2,14] 5 (.node 1838241 [10,1,0,2,14] 3 (.node 1838219 [7,0,0,2,14] 0 .leaf .leaf) .leaf) (.node 1858803 [14,0,0,5,14] 1 .leaf .leaf)))) (.node 1928923 [5,5,4,15,14] 2 (.node 1900143 [10,10,0,11,14] 3 (.node 1893098 [14,0,0,10,14] 1 (.node 1881041 [3,12,4,8,14] 1 (.node 1874182 [3,12,4,7,14] 1 .leaf .leaf) .leaf) (.node 1899972 [10,1,0,11,14] 3 (.node 1896518 [14,9,9,10,14] 3 .leaf .leaf) .leaf)) (.node 1920534 [14,0,0,14,14] 1 (.node 1914327 [1,16,1,13,14] 0 (.node 1903392 [10,10,9,11,14] 3 .leaf .leaf) .leaf) (.node 1925657 [7,4,14,14,14] 2 (.node 1923954 [14,9,9,14,14] 3 .leaf .leaf) .leaf))) (.node 1968562 [10,1,0,2,15] 3 (.node 1954822 [7,0,0,0,15] 0 (.node 1949876 [1,6,5,18,14] 0 (.node 1948983 [1,16,2,18,14] 0 .leaf .leaf) .leaf) (.node 1961688 [14,0,0,1,15] 1 (.node 1958430 [5,0,10,0,15] 2 .leaf .leaf) .leaf)) (.node 1989210 [5,5,0,5,15] 2 (.node 1989124 [14,0,0,5,15] 1 (.node 1968733 [10,10,0,2,15] 5 .leaf .leaf) .leaf) (.node 2023419 [14,0,0,10,15] 1 .leaf .leaf))))) (.node 2181176 [14,0,0,14,16] 1 (.node 2098861 [7,0,0,2,16] 0 (.node 2054275 [14,9,9,14,15] 3 (.node 2033713 [10,10,9,11,15] 3 (.node 2030464 [10,10,0,11,15] 3 (.node 2030293 [10,1,0,11,15] 3 .leaf .leaf) .leaf) (.node 2050855 [14,0,0,14,15] 1 (.node 2044648 [1,16,1,13,15] 0 .leaf .leaf) .leaf)) (.node 2085143 [7,0,0,0,16] 0 (.node 2059244 [5,5,4,15,15] 2 (.node 2055978 [7,4,14,14,15] 2 .leaf .leaf) .leaf) (.node 2092009 [14,0,0,1,16] 1 (.node 2088751 [5,0,10,0,16] 2 .leaf .leaf) .leaf))) (.node 2157160 [14,9,9,10,16] 3 (.node 2119445 [14,0,0,5,16] 1 (.node 2099054 [10,10,0,2,16] 5 (.node 2098883 [10,1,0,2,16] 3 .leaf .leaf) .leaf) (.node 2153740 [14,0,0,10,16] 1 (.node 2119531 [5,5,0,5,16] 2 .leaf .leaf) .leaf)) (.node 2164034 [10,10,9,11,16] 3 (.node 2160785 [10,10,0,11,16] 3 (.node 2160614 [10,1,0,11,16] 3 .leaf .leaf) .leaf) (.node 2174969 [1,16,1,13,16] 0 .leaf .leaf)))) (.node 2316620 [7,4,14,14,17] 2 (.node 2219072 [5,0,10,0,17] 2 (.node 2189565 [5,5,4,15,16] 2 (.node 2186299 [7,4,14,14,16] 2 (.node 2184596 [14,9,9,14,16] 3 .leaf .leaf) .leaf) (.node 2215464 [7,0,0,0,17] 0 (.node 2200017 [7,4,14,16,16] 1 .leaf .leaf) .leaf)) (.node 2249852 [5,5,0,5,17] 2 (.node 2249766 [14,0,0,5,17] 1 (.node 2229182 [7,0,0,2,17] 0 .leaf .leaf) .leaf) (.node 2314917 [14,9,9,14,17] 3 (.node 2311497 [14,0,0,14,17] 1 .leaf .leaf) .leaf))) (.node 2380087 [14,0,0,5,18] 0 (.node 2345785 [7,0,0,0,18] 0 (.node 2330338 [7,4,14,16,17] 1 (.node 2319886 [5,5,4,15,17] 2 .leaf .leaf) .leaf) (.node 2359503 [7,0,0,2,18] 0 (.node 2349393 [5,0,10,0,18] 2 .leaf .leaf) .leaf)) (.node 2445238 [14,9,9,14,18] 3 (.node 2441818 [14,0,0,14,18] 1 (.node 2380173 [5,5,0,5,18] 2 .leaf .leaf) .leaf) (.node 2460659 [7,4,14,16,18] 1 .leaf .leaf))))))))

def tree_112995418 : RankTree :=
  (.node 151152050958 [1,5,1,3,8,16,1,17,8] 0 (.node 120854503594 [1,5,1,3,8,16,3,2,7] 0 (.node 66473100163 [2,10,0,1,17,17,6,17,3] 1 (.node 34093730418 [2,10,2,9,2,13,2,0,2] 1 (.node 29223929869 [1,6,3,14,7,3,13,13,1] 0 (.node 21561390876 [2,10,2,6,15,5,2,5,1] 1 (.node 11227566147 [1,5,1,3,7,12,10,12,0] 0 (.node 2314007569 [1,5,1,4,10,3,11,2,0] 0 (.node 2311209838 [1,6,3,14,7,2,11,2,0] 0 .leaf .leaf) (.node 8976922477 [1,5,1,3,8,15,0,10,0] 0 .leaf .leaf)) (.node 17046926940 [1,5,1,4,11,6,1,0,1] 0 (.node 17044129209 [1,6,3,14,8,5,1,0,1] 0 .leaf .leaf) .leaf)) (.node 26973286199 [1,6,3,14,8,6,3,11,1] 0 (.node 21566884935 [2,10,2,9,0,8,2,5,1] 1 (.node 21561406437 [2,12,7,8,15,5,2,5,1] 1 .leaf .leaf) (.node 25960485518 [1,5,1,3,8,15,0,10,1] 0 .leaf .leaf)) (.node 28211129188 [1,5,1,3,7,12,10,12,1] 0 (.node 28098785266 [1,5,0,2,0,5,8,12,1] 0 .leaf .leaf) .leaf))) (.node 34027692250 [1,6,3,14,8,5,1,0,2] 0 (.node 33981503460 [2,10,2,6,15,5,0,0,2] 1 (.node 30478049000 [2,10,0,1,17,15,1,15,1] 1 (.node 30355959065 [1,5,1,4,11,4,18,14,1] 0 .leaf .leaf) (.node 30483543059 [2,10,0,4,2,18,1,15,1] 1 .leaf .leaf)) (.node 33986997519 [2,10,2,9,0,8,0,0,2] 0 (.node 33981519021 [2,12,7,8,15,5,0,0,2] 0 .leaf .leaf) .leaf)) (.node 34088236359 [2,10,2,6,17,10,2,0,2] 1 (.node 34087940700 [2,10,0,1,15,10,2,0,2] 1 (.node 34030489981 [1,5,1,4,11,6,1,0,2] 0 .leaf .leaf) .leaf) (.node 34093434759 [2,10,0,4,0,13,2,0,2] 0 (.node 34088251920 [2,12,7,8,17,10,2,0,2] 1 .leaf .leaf) .leaf)))) (.node 59893959526 [5,4,15,17,15,1,0,10,3] 0 (.node 45076237299 [1,5,1,4,10,2,8,12,2] 0 (.node 36281133651 [1,5,1,4,10,3,11,2,2] 0 (.node 35042816650 [1,5,1,3,8,16,3,1,2] 0 (.node 35040018919 [1,6,3,13,5,15,3,1,2] 0 .leaf .leaf) (.node 36278335920 [1,6,3,14,7,2,11,2,2] 0 .leaf .leaf)) (.node 37293460320 [1,5,1,3,7,13,13,3,2] 0 (.node 37290662589 [1,6,3,13,4,12,13,3,2] 0 .leaf .leaf) .leaf)) (.node 59820399028 [2,10,2,9,2,10,17,9,3] 1 (.node 59820103369 [2,10,0,4,0,10,17,9,3] 1 (.node 57549506772 [1,5,0,2,0,5,7,7,3] 0 .leaf .leaf) .leaf) (.node 59893928404 [5,0,5,13,15,1,0,10,3] 0 (.node 59893337086 [5,0,1,3,11,1,0,10,3] 0 .leaf .leaf) .leaf))) (.node 60117302284 [5,4,15,13,0,16,4,10,3] 2 (.node 60106221313 [5,0,5,13,10,11,4,10,3] 2 (.node 59905009375 [5,4,15,13,5,6,0,10,3] 2 (.node 59904448666 [5,0,1,8,1,6,0,10,3] 0 .leaf .leaf) (.node 59905039984 [5,0,5,18,5,6,0,10,3] 0 .leaf .leaf)) (.node 60106802884 [5,0,1,3,15,11,4,10,3] 2 (.node 60106252435 [5,4,15,17,10,11,4,10,3] 2 .leaf .leaf) .leaf)) (.node 64203382620 [1,6,3,13,4,13,15,14,3] 0 (.node 60117914464 [5,0,1,8,5,16,4,10,3] 2 (.node 60117332893 [5,0,5,18,0,16,4,10,3] 2 .leaf .leaf) .leaf) (.node 64450669141 [2,10,0,4,2,18,1,15,3] 1 (.node 64445175082 [2,10,0,1,17,15,1,15,3] 1 .leaf .leaf) .leaf))))) (.node 70083303083 [2,12,7,8,17,12,7,2,4] 1 (.node 68060560841 [2,10,0,4,0,13,2,0,4] 0 (.node 67973964411 [5,4,15,13,0,16,0,0,4] 0 (.node 67962883440 [5,0,5,13,10,11,0,0,4] 2 (.node 67948645103 [2,12,7,8,15,5,0,0,4] 0 (.node 67948629542 [2,10,2,6,15,5,0,0,4] 1 .leaf .leaf) (.node 67954123601 [2,10,2,9,0,8,0,0,4] 0 .leaf .leaf)) (.node 67963465011 [5,0,1,3,15,11,0,0,4] 0 (.node 67962914562 [5,4,15,17,10,11,0,0,4] 1 .leaf .leaf) .leaf)) (.node 68055066782 [2,10,0,1,15,10,2,0,4] 1 (.node 67974576591 [5,0,1,8,5,16,0,0,4] 0 (.node 67973995020 [5,0,5,18,0,16,0,0,4] 1 .leaf .leaf) .leaf) (.node 68055378002 [2,12,7,8,17,10,2,0,4] 1 (.node 68055362441 [2,10,2,6,17,10,2,0,4] 1 .leaf .leaf) .leaf))) (.node 68185115040 [5,0,5,18,5,6,5,0,4] 2 (.node 68174034582 [5,4,15,17,15,1,5,0,4] 2 (.node 68173412142 [5,0,1,3,11,1,5,0,4] 2 (.node 68060856500 [2,10,2,9,2,13,2,0,4] 1 .leaf .leaf) (.node 68174003460 [5,0,5,13,15,1,5,0,4] 2 .leaf .leaf)) (.node 68185084431 [5,4,15,13,5,6,5,0,4] 0 (.node 68184523722 [5,0,1,8,1,6,5,0,4] 1 .leaf .leaf) .leaf)) (.node 70077685562 [2,12,7,6,12,10,7,2,4] 1 (.node 68891487802 [1,5,1,4,11,6,1,1,4] 0 (.node 68888690071 [1,6,3,14,8,5,1,1,4] 0 .leaf .leaf) .leaf) (.node 70083287522 [2,10,2,6,17,12,7,2,4] 1 (.node 70082991863 [2,10,0,1,15,12,7,2,4] 1 .leaf .leaf) .leaf)))) (.node 79043363381 [1,5,1,4,10,2,8,12,4] 0 (.node 72517574058 [2,10,2,9,0,8,2,5,4] 1 (.node 72334603374 [2,10,2,9,2,10,17,4,4] 1 (.node 71142131472 [1,5,1,4,10,3,11,3,4] 0 (.node 71139333741 [1,6,3,14,7,2,11,3,4] 0 .leaf .leaf) (.node 72334307715 [2,10,0,4,0,10,17,4,4] 1 .leaf .leaf)) (.node 72512095560 [2,12,7,8,15,5,2,5,4] 1 (.node 72512079999 [2,10,2,6,15,5,2,5,4] 1 .leaf .leaf) .leaf)) (.node 74540005080 [2,10,2,6,15,7,7,7,4] 1 (.node 74534403120 [2,12,7,6,10,5,7,7,4] 1 (.node 74533069813 [1,5,0,2,0,5,7,7,4] 0 .leaf .leaf) .leaf) (.node 77805046380 [1,5,1,3,8,15,0,11,4] 0 (.node 74540020641 [2,12,7,8,15,7,7,7,4] 1 .leaf .leaf) .leaf))) (.node 112784973143 [1,6,3,14,8,6,3,12,6] 0 (.node 108387023497 [1,6,3,13,5,16,4,7,6] 0 (.node 91403460456 [1,6,3,13,5,16,4,7,5] 0 (.node 80055690050 [1,5,1,3,7,12,10,13,4] 0 .leaf .leaf) (.node 106289088319 [2,10,2,9,0,5,17,4,6] 1 .leaf .leaf)) (.node 111698287314 [1,5,1,4,11,4,18,10,6] 0 (.node 110758447014 [2,10,2,9,0,5,17,9,6] 1 .leaf .leaf) .leaf)) (.node 115099309203 [2,10,2,9,2,10,14,14,6] 1 (.node 115099013544 [2,10,0,4,0,10,14,14,6] 1 (.node 113904361202 [1,5,1,4,10,2,8,13,6] 0 .leaf .leaf) .leaf) (.node 120851705863 [1,6,3,13,5,15,3,2,7] 0 (.node 115205746443 [2,10,0,4,2,15,16,14,6] 1 .leaf .leaf) .leaf)))))) (.node 136368985713 [10,0,2,7,2,12,10,0,8] 0 (.node 135945637764 [10,0,11,16,2,12,1,0,8] 2 (.node 135923349624 [10,0,2,16,2,3,1,0,8] 3 (.node 135897717175 [5,0,1,3,15,11,0,0,8] 0 (.node 134221768268 [1,5,0,0,18,18,2,17,7] 0 (.node 134165690186 [1,6,3,13,5,15,1,17,7] 0 (.node 131956007362 [1,5,0,0,17,15,11,14,7] 0 .leaf .leaf) (.node 134168487917 [1,5,1,3,8,16,1,17,7] 0 .leaf .leaf)) (.node 135897166726 [5,4,15,17,10,11,0,0,8] 1 (.node 135897135604 [5,0,5,13,10,11,0,0,8] 2 .leaf .leaf) .leaf)) (.node 135923287893 [10,0,2,7,2,3,1,0,8] 1 (.node 135908247184 [5,0,5,18,0,16,0,0,8] 1 (.node 135908216575 [5,4,15,13,0,16,0,0,8] 0 .leaf .leaf) (.node 135908828755 [5,0,1,8,5,16,0,0,8] 0 .leaf .leaf)) (.node 135923291313 [10,9,11,7,2,3,1,0,8] 0 (.node 135923291142 [10,0,11,7,2,3,1,0,8] 3 .leaf .leaf) .leaf))) (.node 135924525762 [10,0,11,16,11,3,1,0,8] 3 (.node 135924464031 [10,0,11,7,11,3,1,0,8] 1 (.node 135923353044 [10,9,11,16,2,3,1,0,8] 2 (.node 135923352873 [10,0,11,16,2,3,1,0,8] 0 .leaf .leaf) (.node 135924460782 [10,0,2,7,11,3,1,0,8] 1 .leaf .leaf)) (.node 135924522513 [10,0,2,16,11,3,1,0,8] 0 (.node 135924464202 [10,9,11,7,11,3,1,0,8] 3 .leaf .leaf) .leaf)) (.node 135945576033 [10,0,11,7,2,12,1,0,8] 0 (.node 135945572784 [10,0,2,7,2,12,1,0,8] 3 (.node 135924525933 [10,9,11,16,11,3,1,0,8] 1 .leaf .leaf) .leaf) (.node 135945634515 [10,0,2,16,2,12,1,0,8] 1 (.node 135945576204 [10,9,11,7,2,12,1,0,8] 1 .leaf .leaf) .leaf)))) (.node 136119367204 [5,0,5,18,5,6,5,0,8] 2 (.node 135946810824 [10,9,11,16,11,12,1,0,8] 3 (.node 135946749093 [10,9,11,7,11,12,1,0,8] 3 (.node 135946745673 [10,0,2,7,11,12,1,0,8] 0 (.node 135945637935 [10,9,11,16,2,12,1,0,8] 0 .leaf .leaf) (.node 135946748922 [10,0,11,7,11,12,1,0,8] 3 .leaf .leaf)) (.node 135946810653 [10,0,11,16,11,12,1,0,8] 1 (.node 135946807404 [10,0,2,16,11,12,1,0,8] 1 .leaf .leaf) .leaf)) (.node 136108286746 [5,4,15,17,15,1,5,0,8] 2 (.node 136108255624 [5,0,5,13,15,1,5,0,8] 2 (.node 136107664306 [5,0,1,3,11,1,5,0,8] 2 .leaf .leaf) .leaf) (.node 136119336595 [5,4,15,13,5,6,5,0,8] 0 (.node 136118775886 [5,0,1,8,1,6,5,0,8] 1 .leaf .leaf) .leaf))) (.node 136347873711 [10,0,2,7,11,3,10,0,8] 3 (.node 136346762553 [10,0,2,16,2,3,10,0,8] 0 (.node 136346704071 [10,0,11,7,2,3,10,0,8] 3 (.node 136346700822 [10,0,2,7,2,3,10,0,8] 3 .leaf .leaf) (.node 136346704242 [10,9,11,7,2,3,10,0,8] 3 .leaf .leaf)) (.node 136346765973 [10,9,11,16,2,3,10,0,8] 3 (.node 136346765802 [10,0,11,16,2,3,10,0,8] 3 .leaf .leaf) .leaf)) (.node 136347935442 [10,0,2,16,11,3,10,0,8] 3 (.node 136347877131 [10,9,11,7,11,3,10,0,8] 0 (.node 136347876960 [10,0,11,7,11,3,10,0,8] 3 .leaf .leaf) .leaf) (.node 136347938862 [10,9,11,16,11,3,10,0,8] 3 (.node 136347938691 [10,0,11,16,11,3,10,0,8] 0 .leaf .leaf) .leaf))))) (.node 144633495603 [5,4,15,17,15,5,15,9,8] 2 (.node 140152341157 [5,0,1,8,1,1,15,4,8] 2 (.node 136370161851 [10,0,11,7,11,12,10,0,8] 0 (.node 136369050693 [10,0,11,16,2,12,10,0,8] 3 (.node 136368989133 [10,9,11,7,2,12,10,0,8] 3 (.node 136368988962 [10,0,11,7,2,12,10,0,8] 3 .leaf .leaf) (.node 136369047444 [10,0,2,16,2,12,10,0,8] 2 .leaf .leaf)) (.node 136370158602 [10,0,2,7,11,12,10,0,8] 3 (.node 136369050864 [10,9,11,16,2,12,10,0,8] 3 .leaf .leaf) .leaf)) (.node 136370223582 [10,0,11,16,11,12,10,0,8] 3 (.node 136370220333 [10,0,2,16,11,12,10,0,8] 3 (.node 136370162022 [10,9,11,7,11,12,10,0,8] 1 .leaf .leaf) .leaf) (.node 136964175448 [1,1,2,9,9,5,4,1,8] 4 (.node 136370223753 [10,9,11,16,11,12,10,0,8] 0 .leaf .leaf) .leaf))) (.node 144496580365 [2,12,7,6,10,7,12,9,8] 1 (.node 140164105786 [5,0,5,13,15,5,15,4,8] 2 (.node 140152932475 [5,0,5,18,5,1,15,4,8] 2 (.node 140152901866 [5,4,15,13,5,1,15,4,8] 2 .leaf .leaf) (.node 140163514468 [5,0,1,3,11,5,15,4,8] 2 .leaf .leaf)) (.node 142235694649 [1,6,3,14,8,6,2,7,8] 0 (.node 140164136908 [5,4,15,17,15,5,15,4,8] 2 .leaf .leaf) .leaf)) (.node 144622291170 [5,0,5,18,5,1,15,9,8] 2 (.node 144622260561 [5,4,15,13,5,1,15,9,8] 2 (.node 144621699852 [5,0,1,8,1,1,15,9,8] 2 .leaf .leaf) .leaf) (.node 144633464481 [5,0,5,13,15,5,15,9,8] 2 (.node 144632873163 [5,0,1,3,11,5,15,9,8] 2 .leaf .leaf) .leaf)))) (.node 145035729669 [5,0,1,8,5,16,4,10,8] 2 (.node 144822855189 [5,0,5,18,5,6,0,10,8] 0 (.node 144811774731 [5,4,15,17,15,1,0,10,8] 0 (.node 144811152291 [5,0,1,3,11,1,0,10,8] 0 (.node 144725573096 [2,10,2,9,0,5,17,9,8] 1 .leaf .leaf) (.node 144811743609 [5,0,5,13,15,1,0,10,8] 0 .leaf .leaf)) (.node 144822824580 [5,4,15,13,5,6,0,10,8] 2 (.node 144822263871 [5,0,1,8,1,6,0,10,8] 0 .leaf .leaf) .leaf)) (.node 145024618089 [5,0,1,3,15,11,4,10,8] 2 (.node 145024067640 [5,4,15,17,10,11,4,10,8] 2 (.node 145024036518 [5,0,5,13,10,11,4,10,8] 2 .leaf .leaf) .leaf) (.node 145035148098 [5,0,5,18,0,16,4,10,8] 2 (.node 145035117489 [5,4,15,13,0,16,4,10,8] 2 .leaf .leaf) .leaf))) (.node 149079917802 [5,4,15,17,10,15,14,14,8] 2 (.node 149068713369 [5,0,5,18,0,11,14,14,8] 2 (.node 149066435285 [2,10,2,9,2,10,14,14,8] 1 (.node 149066139626 [2,10,0,4,0,10,14,14,8] 1 .leaf .leaf) (.node 149068682760 [5,4,15,13,0,11,14,14,8] 2 .leaf .leaf)) (.node 149079886680 [5,0,5,13,10,15,14,14,8] 2 (.node 149069294940 [5,0,1,8,5,11,14,14,8] 2 .leaf .leaf) .leaf)) (.node 151086752917 [1,5,0,2,1,9,0,17,8] 0 (.node 149172872525 [2,10,0,4,2,15,16,14,8] 1 (.node 149080468251 [5,0,1,3,15,15,14,14,8] 2 .leaf .leaf) .leaf) (.node 151150733765 [2,10,0,1,17,15,1,17,8] 1 (.node 151149253227 [1,6,3,13,5,15,1,17,8] 0 .leaf .leaf) .leaf))))))) (.node 288797705304 [10,9,11,16,2,12,1,0,17] 0 (.node 236898439861 [1,5,0,2,1,9,0,18,13] 0 (.node 195371378851 [1,5,0,0,17,14,10,9,11] 0 (.node 159219257690 [1,6,3,14,8,6,2,7,9] 0 (.node 154766119524 [2,10,0,4,0,13,2,2,9] 1 (.node 154760625465 [2,10,0,1,15,10,2,2,9] 1 (.node 151205331309 [1,5,0,0,18,18,2,17,8] 0 (.node 151156227824 [2,10,0,4,2,18,1,17,8] 1 .leaf .leaf) (.node 153384442468 [1,5,0,2,0,6,11,0,9] 0 .leaf .leaf)) (.node 154760936685 [2,12,7,8,17,10,2,2,9] 1 (.node 154760921124 [2,10,2,6,17,10,2,2,9] 1 .leaf .leaf) .leaf)) (.node 159153609099 [1,5,0,0,18,17,0,7,9] 0 (.node 157010784711 [2,12,7,6,10,7,12,4,9] 1 (.node 154766415183 [2,10,2,9,2,13,2,2,9] 1 .leaf .leaf) (.node 157239777442 [2,10,2,9,0,5,17,4,9] 1 .leaf .leaf)) (.node 159217654243 [2,12,7,8,15,5,2,7,9] 1 (.node 159217638682 [2,10,2,6,15,5,2,7,9] 1 .leaf .leaf) .leaf))) (.node 178387815810 [1,5,0,0,17,14,10,9,10] 0 (.node 164973505255 [1,5,1,3,7,12,10,13,9] 0 (.node 162722861585 [1,5,1,3,8,15,0,11,9] 0 (.node 159223132741 [2,10,2,9,0,8,2,7,9] 1 .leaf .leaf) (.node 163961178586 [1,5,1,4,10,2,8,12,9] 0 .leaf .leaf)) (.node 178334535459 [1,5,1,3,7,12,9,9,10] 0 (.node 176137172140 [1,5,0,0,18,17,0,7,10] 0 .leaf .leaf) .leaf)) (.node 193120735181 [1,5,0,0,18,17,0,7,11] 0 (.node 190977910793 [2,12,7,6,10,7,12,4,11] 1 (.node 185053878999 [1,5,0,2,1,9,0,17,10] 0 .leaf .leaf) .leaf) (.node 195318098500 [1,5,1,3,7,12,9,9,11] 0 (.node 195252800459 [1,5,0,2,0,5,8,9,11] 0 .leaf .leaf) .leaf)))) (.node 229304876970 [5,0,5,18,5,1,10,9,13] 2 (.node 216699611187 [1,5,1,4,10,2,8,14,12] 0 (.node 202037442040 [1,5,0,2,1,9,0,17,11] 0 (.node 199722159154 [1,5,0,2,0,5,8,14,11] 0 (.node 197509974258 [1,5,1,4,11,4,18,11,11] 0 .leaf .leaf) (.node 199788131677 [2,12,7,6,12,12,9,14,11] 1 .leaf .leaf)) (.node 204453709983 [1,5,0,0,17,15,13,0,12] 0 (.node 203049892171 [1,5,0,0,18,18,2,18,11] 0 .leaf .leaf) .leaf)) (.node 229213815533 [1,5,1,4,10,2,8,9,13] 0 (.node 227013852653 [1,5,0,2,1,7,18,6,13] 0 (.node 226960695764 [1,5,1,4,11,4,17,6,13] 0 .leaf .leaf) .leaf) (.node 229304846361 [5,4,15,13,5,1,10,9,13] 2 (.node 229304285652 [5,0,1,8,1,1,10,9,13] 2 .leaf .leaf) .leaf))) (.node 229528343190 [5,0,5,13,10,15,14,9,13] 2 (.node 229517139270 [5,4,15,13,0,11,14,9,13] 2 (.node 229316050281 [5,0,5,13,15,5,10,9,13] 2 (.node 229315458963 [5,0,1,3,11,5,10,9,13] 2 .leaf .leaf) (.node 229316081403 [5,4,15,17,15,5,10,9,13] 2 .leaf .leaf)) (.node 229517751450 [5,0,1,8,5,11,14,9,13] 2 (.node 229517169879 [5,0,5,18,0,11,14,9,13] 2 .leaf .leaf) .leaf)) (.node 233683174228 [1,5,1,4,10,2,8,14,13] 0 (.node 229528924761 [5,0,1,3,15,15,14,9,13] 2 (.node 229528374312 [5,4,15,17,10,15,14,9,13] 2 .leaf .leaf) .leaf) (.node 235878431208 [2,10,0,4,2,15,16,16,13] 1 (.node 233755257759 [2,12,7,6,12,12,9,14,13] 1 .leaf .leaf) .leaf))))) (.node 280002024105 [2,12,7,8,17,12,4,9,16] 1 (.node 246197378574 [1,5,1,4,10,2,8,9,14] 0 (.node 241706676971 [2,12,7,8,17,12,7,4,14] 1 (.node 241701059450 [2,12,7,6,12,10,7,4,14] 1 (.node 239488322908 [2,10,0,4,0,10,17,1,14] 1 (.node 238302257673 [1,5,0,2,0,6,11,0,14] 0 .leaf .leaf) (.node 239488618567 [2,10,2,9,2,10,17,1,14] 1 .leaf .leaf)) (.node 241706661410 [2,10,2,6,17,12,7,4,14] 1 (.node 241706365751 [2,10,0,1,15,12,7,4,14] 1 .leaf .leaf) .leaf)) (.node 243945336125 [2,10,2,9,0,5,17,6,14] 1 (.node 243944258805 [1,5,1,4,11,4,17,6,14] 0 (.node 241928599916 [2,12,7,6,10,7,12,4,14] 1 .leaf .leaf) .leaf) (.node 244965296043 [1,5,0,0,18,17,0,8,14] 0 (.node 243997415694 [1,5,0,2,1,7,18,6,14] 0 .leaf .leaf) .leaf))) (.node 275661161916 [2,12,7,8,15,7,7,4,16] 1 (.node 265324523895 [1,6,3,13,4,13,15,11,15] 0 (.node 248340960854 [1,6,3,13,4,13,15,11,14] 0 (.node 247215939713 [1,5,0,0,17,14,10,10,14] 0 .leaf .leaf) (.node 260580448532 [1,6,3,13,5,16,9,6,15] 0 .leaf .leaf)) (.node 275661146355 [2,10,2,6,15,7,7,4,16] 1 (.node 275655544395 [2,12,7,6,10,5,7,4,16] 1 .leaf .leaf) .leaf)) (.node 279996406584 [2,12,7,6,12,10,4,9,16] 1 (.node 278858413515 [1,5,0,2,1,7,18,7,16] 0 (.node 277564011573 [1,6,3,13,5,16,9,6,16] 0 .leaf .leaf) .leaf) (.node 280002008544 [2,10,2,6,17,12,4,9,16] 1 (.node 280001712885 [2,10,0,1,15,12,4,9,16] 1 .leaf .leaf) .leaf)))) (.node 288775420242 [10,0,11,16,2,3,1,0,17] 0 (.node 284471382800 [2,12,7,8,17,12,4,14,16] 1 (.node 284465765279 [2,12,7,6,12,10,4,14,16] 1 (.node 281064487403 [1,5,0,2,0,5,8,10,16] 0 (.node 280108445784 [2,10,0,1,17,17,6,9,16] 1 .leaf .leaf) (.node 282308086936 [1,6,3,13,4,13,15,11,16] 0 .leaf .leaf)) (.node 284471367239 [2,10,2,6,17,12,4,14,16] 1 (.node 284471071580 [2,10,0,1,15,12,4,14,16] 1 .leaf .leaf) .leaf)) (.node 288775358511 [10,0,11,7,2,3,1,0,17] 3 (.node 288775355262 [10,0,2,7,2,3,1,0,17] 1 (.node 284577804479 [2,10,0,1,17,17,6,14,16] 1 .leaf .leaf) .leaf) (.node 288775416993 [10,0,2,16,2,3,1,0,17] 3 (.node 288775358682 [10,9,11,7,2,3,1,0,17] 0 .leaf .leaf) .leaf))) (.node 288776593302 [10,9,11,16,11,3,1,0,17] 1 (.node 288776531571 [10,9,11,7,11,3,1,0,17] 3 (.node 288776528151 [10,0,2,7,11,3,1,0,17] 1 (.node 288775420413 [10,9,11,16,2,3,1,0,17] 2 .leaf .leaf) (.node 288776531400 [10,0,11,7,11,3,1,0,17] 1 .leaf .leaf)) (.node 288776593131 [10,0,11,16,11,3,1,0,17] 3 (.node 288776589882 [10,0,2,16,11,3,1,0,17] 0 .leaf .leaf) .leaf)) (.node 288797643573 [10,9,11,7,2,12,1,0,17] 1 (.node 288797643402 [10,0,11,7,2,12,1,0,17] 0 (.node 288797640153 [10,0,2,7,2,12,1,0,17] 3 .leaf .leaf) .leaf) (.node 288797705133 [10,0,11,16,2,12,1,0,17] 2 (.node 288797701884 [10,0,2,16,2,12,1,0,17] 1 .leaf .leaf) .leaf)))))) (.node 297267133353 [10,0,2,16,11,12,10,9,17] 3 (.node 289222229391 [10,9,11,7,11,12,10,0,17] 1 (.node 289199944329 [10,0,11,7,11,3,10,0,17] 3 (.node 289198768191 [10,0,2,7,2,3,10,0,17] 3 (.node 288798874773 [10,0,2,16,11,12,1,0,17] 1 (.node 288798816291 [10,0,11,7,11,12,1,0,17] 3 (.node 288798813042 [10,0,2,7,11,12,1,0,17] 0 .leaf .leaf) (.node 288798816462 [10,9,11,7,11,12,1,0,17] 3 .leaf .leaf)) (.node 288798878193 [10,9,11,16,11,12,1,0,17] 3 (.node 288798878022 [10,0,11,16,11,12,1,0,17] 1 .leaf .leaf) .leaf)) (.node 289198833171 [10,0,11,16,2,3,10,0,17] 3 (.node 289198771611 [10,9,11,7,2,3,10,0,17] 1 (.node 289198771440 [10,0,11,7,2,3,10,0,17] 3 .leaf .leaf) (.node 289198829922 [10,0,2,16,2,3,10,0,17] 0 .leaf .leaf)) (.node 289199941080 [10,0,2,7,11,3,10,0,17] 3 (.node 289198833342 [10,9,11,16,2,3,10,0,17] 3 .leaf .leaf) .leaf))) (.node 289221056502 [10,9,11,7,2,12,10,0,17] 3 (.node 289200006231 [10,9,11,16,11,3,10,0,17] 3 (.node 289200002811 [10,0,2,16,11,3,10,0,17] 3 (.node 289199944500 [10,9,11,7,11,3,10,0,17] 0 .leaf .leaf) (.node 289200006060 [10,0,11,16,11,3,10,0,17] 0 .leaf .leaf)) (.node 289221056331 [10,0,11,7,2,12,10,0,17] 1 (.node 289221053082 [10,0,2,7,2,12,10,0,17] 0 .leaf .leaf) .leaf)) (.node 289221118233 [10,9,11,16,2,12,10,0,17] 1 (.node 289221118062 [10,0,11,16,2,12,10,0,17] 3 (.node 289221114813 [10,0,2,16,2,12,10,0,17] 2 .leaf .leaf) .leaf) (.node 289222229220 [10,0,11,7,11,12,10,0,17] 0 (.node 289222225971 [10,0,2,7,11,12,10,0,17] 3 .leaf .leaf) .leaf)))) (.node 297244790151 [10,9,11,7,11,3,10,9,17] 3 (.node 297243617262 [10,9,11,7,2,3,10,9,17] 3 (.node 290265396927 [1,5,0,0,17,15,13,1,17] 0 (.node 289222290951 [10,0,11,16,11,12,10,0,17] 3 (.node 289222287702 [10,0,2,16,11,12,10,0,17] 3 .leaf .leaf) (.node 289222291122 [10,9,11,16,11,12,10,0,17] 0 .leaf .leaf)) (.node 297243617091 [10,0,11,7,2,3,10,9,17] 3 (.node 297243613842 [10,0,2,7,2,3,10,9,17] 3 .leaf .leaf) .leaf)) (.node 297243678993 [10,9,11,16,2,3,10,9,17] 3 (.node 297243678822 [10,0,11,16,2,3,10,9,17] 3 (.node 297243675573 [10,0,2,16,2,3,10,9,17] 3 .leaf .leaf) .leaf) (.node 297244789980 [10,0,11,7,11,3,10,9,17] 3 (.node 297244786731 [10,0,2,7,11,3,10,9,17] 3 .leaf .leaf) .leaf))) (.node 297265960464 [10,0,2,16,2,12,10,9,17] 3 (.node 297265898733 [10,0,2,7,2,12,10,9,17] 3 (.node 297244851711 [10,0,11,16,11,3,10,9,17] 3 (.node 297244848462 [10,0,2,16,11,3,10,9,17] 3 .leaf .leaf) (.node 297244851882 [10,9,11,16,11,3,10,9,17] 3 .leaf .leaf)) (.node 297265902153 [10,9,11,7,2,12,10,9,17] 3 (.node 297265901982 [10,0,11,7,2,12,10,9,17] 3 .leaf .leaf) .leaf)) (.node 297267071622 [10,0,2,7,11,12,10,9,17] 3 (.node 297265963884 [10,9,11,16,2,12,10,9,17] 3 (.node 297265963713 [10,0,11,16,2,12,10,9,17] 3 .leaf .leaf) .leaf) (.node 297267075042 [10,9,11,7,11,12,10,9,17] 1 (.node 297267074871 [10,0,11,7,11,12,10,9,17] 3 .leaf .leaf) .leaf))))) (.node 314222100857 [5,0,1,8,1,1,10,9,18] 2 (.node 309519404112 [5,4,15,17,15,1,5,4,18] 2 (.node 303579381250 [1,5,0,0,17,15,11,16,17] 0 (.node 301319705379 [1,6,3,13,5,15,1,14,17] 0 (.node 297267136773 [10,9,11,16,11,12,10,9,17] 3 (.node 297267136602 [10,0,11,16,11,12,10,9,17] 3 .leaf .leaf) (.node 299173195047 [1,6,3,14,7,3,13,11,17] 0 .leaf .leaf)) (.node 301375783461 [1,5,0,0,18,18,2,14,17] 0 (.node 301322503110 [1,5,1,3,8,16,1,14,17] 0 .leaf .leaf) .leaf)) (.node 309389709842 [1,6,3,14,8,6,2,4,18] 0 (.node 307242725498 [1,5,1,3,7,13,13,1,18] 0 (.node 307239927767 [1,6,3,13,4,12,13,1,18] 0 .leaf .leaf) .leaf) (.node 309519372990 [5,0,5,13,15,1,5,4,18] 2 (.node 309518781672 [5,0,1,3,11,1,5,4,18] 2 .leaf .leaf) .leaf))) (.node 313965795189 [5,0,5,13,10,11,4,9,18] 0 (.node 313833909725 [1,6,3,13,5,15,1,9,18] 0 (.node 309530453961 [5,4,15,13,5,6,5,4,18] 0 (.node 309529893252 [5,0,1,8,1,6,5,4,18] 2 .leaf .leaf) (.node 309530484570 [5,0,5,18,5,6,5,4,18] 2 .leaf .leaf)) (.node 313889987807 [1,5,0,0,18,18,2,9,18] 0 (.node 313836707456 [1,5,1,3,8,16,1,9,18] 0 .leaf .leaf) .leaf)) (.node 313976876160 [5,4,15,13,0,16,4,9,18] 2 (.node 313966376760 [5,0,1,3,15,11,4,9,18] 2 (.node 313965826311 [5,4,15,17,10,11,4,9,18] 0 .leaf .leaf) .leaf) (.node 313977488340 [5,0,1,8,5,16,4,9,18] 2 (.node 313976906769 [5,0,5,18,0,16,4,9,18] 0 .leaf .leaf) .leaf)))) (.node 318310243017 [2,10,0,4,2,18,1,14,18] 1 (.node 314434985084 [5,0,5,18,0,11,14,9,18] 2 (.node 314233865486 [5,0,5,13,15,5,10,9,18] 2 (.node 314222692175 [5,0,5,18,5,1,10,9,18] 2 (.node 314222661566 [5,4,15,13,5,1,10,9,18] 2 .leaf .leaf) (.node 314233274168 [5,0,1,3,11,5,10,9,18] 2 .leaf .leaf)) (.node 314434954475 [5,4,15,13,0,11,14,9,18] 0 (.node 314233896608 [5,4,15,17,15,5,10,9,18] 2 .leaf .leaf) .leaf)) (.node 314446189517 [5,4,15,17,10,15,14,9,18] 0 (.node 314446158395 [5,0,5,13,10,15,14,9,18] 0 (.node 314435566655 [5,0,1,8,5,11,14,9,18] 2 .leaf .leaf) .leaf) (.node 318304748958 [2,10,0,1,17,15,1,14,18] 1 (.node 314446739966 [5,0,1,3,15,15,14,9,18] 2 .leaf .leaf) .leaf))) (.node 318438508882 [2,12,7,8,17,12,4,14,18] 1 (.node 318435735455 [5,0,1,3,15,11,4,14,18] 2 (.node 318435153884 [5,0,5,13,10,11,4,14,18] 2 (.node 318432891361 [2,12,7,6,12,10,4,14,18] 1 .leaf .leaf) (.node 318435185006 [5,4,15,17,10,11,4,14,18] 2 .leaf .leaf)) (.node 318438493321 [2,10,2,6,17,12,4,14,18] 1 (.node 318438197662 [2,10,0,1,15,12,4,14,18] 1 .leaf .leaf) .leaf)) (.node 318446847035 [5,0,1,8,5,16,4,14,18] 2 (.node 318446265464 [5,0,5,18,0,16,4,14,18] 2 (.node 318446234855 [5,4,15,13,0,16,4,14,18] 0 .leaf .leaf) .leaf) (.node 320562944291 [1,5,0,0,17,15,11,16,18] 0 (.node 318544930561 [2,10,0,1,17,17,6,14,18] 1 .leaf .leaf) .leaf))))))))

def tree_112995419 : RankTree :=
  (.node 157136464907 [5,4,15,13,5,1,15,4,9] 2 (.node 125370586538 [1,6,3,13,5,16,4,7,7] 0 (.node 68060560841 [2,10,0,4,0,13,2,0,4] 0 (.node 36278335920 [1,6,3,14,7,2,11,2,2] 0 (.node 30483543059 [2,10,0,4,2,18,1,15,1] 1 (.node 25960485518 [1,5,1,3,8,15,0,10,1] 0 (.node 17046926940 [1,5,1,4,11,6,1,0,1] 0 (.node 11227566147 [1,5,1,3,7,12,10,12,0] 0 (.node 8976922477 [1,5,1,3,8,15,0,10,0] 0 .leaf .leaf) (.node 17044129209 [1,6,3,14,8,5,1,0,1] 0 .leaf .leaf)) (.node 19297570610 [1,5,1,4,10,3,11,2,1] 0 (.node 19294772879 [1,6,3,14,7,2,11,2,1] 0 .leaf .leaf) .leaf)) (.node 29223929869 [1,6,3,14,7,3,13,13,1] 0 (.node 28098785266 [1,5,0,2,0,5,8,12,1] 0 (.node 26973286199 [1,6,3,14,8,6,3,11,1] 0 .leaf .leaf) (.node 28211129188 [1,5,1,3,7,12,10,12,1] 0 .leaf .leaf)) (.node 30478049000 [2,10,0,1,17,15,1,15,1] 1 (.node 30355959065 [1,5,1,4,11,4,18,14,1] 0 .leaf .leaf) .leaf))) (.node 34088236359 [2,10,2,6,17,10,2,0,2] 1 (.node 34027692250 [1,6,3,14,8,5,1,0,2] 0 (.node 33981519021 [2,12,7,8,15,5,0,0,2] 0 (.node 33981503460 [2,10,2,6,15,5,0,0,2] 1 .leaf .leaf) (.node 33986997519 [2,10,2,9,0,8,0,0,2] 0 .leaf .leaf)) (.node 34087940700 [2,10,0,1,15,10,2,0,2] 1 (.node 34030489981 [1,5,1,4,11,6,1,0,2] 0 .leaf .leaf) .leaf)) (.node 34093730418 [2,10,2,9,2,13,2,0,2] 1 (.node 34093434759 [2,10,0,4,0,13,2,0,2] 0 (.node 34088251920 [2,12,7,8,17,10,2,0,2] 1 .leaf .leaf) .leaf) (.node 35042816650 [1,5,1,3,8,16,3,1,2] 0 (.node 35040018919 [1,6,3,13,5,15,3,1,2] 0 .leaf .leaf) .leaf)))) (.node 66473100163 [2,10,0,1,17,17,6,17,3] 1 (.node 57549506772 [1,5,0,2,0,5,7,7,3] 0 (.node 38544953917 [2,10,2,6,15,5,2,5,2] 1 (.node 37290662589 [1,6,3,13,4,12,13,3,2] 0 (.node 36281133651 [1,5,1,4,10,3,11,2,2] 0 .leaf .leaf) (.node 37293460320 [1,5,1,3,7,13,13,3,2] 0 .leaf .leaf)) (.node 38550447976 [2,10,2,9,0,8,2,5,2] 1 (.node 38544969478 [2,12,7,8,15,5,2,5,2] 1 .leaf .leaf) .leaf)) (.node 62059800340 [1,5,1,4,10,2,8,12,3] 0 (.node 59820399028 [2,10,2,9,2,10,17,9,3] 1 (.node 59820103369 [2,10,0,4,0,10,17,9,3] 1 .leaf .leaf) .leaf) (.node 64450669141 [2,10,0,4,2,18,1,15,3] 1 (.node 64445175082 [2,10,0,1,17,15,1,15,3] 1 .leaf .leaf) .leaf))) (.node 67973964411 [5,4,15,13,0,16,0,0,4] 0 (.node 67962883440 [5,0,5,13,10,11,0,0,4] 2 (.node 67948645103 [2,12,7,8,15,5,0,0,4] 0 (.node 67948629542 [2,10,2,6,15,5,0,0,4] 1 .leaf .leaf) (.node 67954123601 [2,10,2,9,0,8,0,0,4] 0 .leaf .leaf)) (.node 67963465011 [5,0,1,3,15,11,0,0,4] 0 (.node 67962914562 [5,4,15,17,10,11,0,0,4] 1 .leaf .leaf) .leaf)) (.node 68055066782 [2,10,0,1,15,10,2,0,4] 1 (.node 67974576591 [5,0,1,8,5,16,0,0,4] 0 (.node 67973995020 [5,0,5,18,0,16,0,0,4] 1 .leaf .leaf) .leaf) (.node 68055378002 [2,12,7,8,17,10,2,0,4] 1 (.node 68055362441 [2,10,2,6,17,10,2,0,4] 1 .leaf .leaf) .leaf))))) (.node 76888011707 [5,0,1,8,1,6,0,10,4] 0 (.node 71142131472 [1,5,1,4,10,3,11,3,4] 0 (.node 68185115040 [5,0,5,18,5,6,5,0,4] 2 (.node 68174034582 [5,4,15,17,15,1,5,0,4] 2 (.node 68173412142 [5,0,1,3,11,1,5,0,4] 2 (.node 68060856500 [2,10,2,9,2,13,2,0,4] 1 .leaf .leaf) (.node 68174003460 [5,0,5,13,15,1,5,0,4] 2 .leaf .leaf)) (.node 68185084431 [5,4,15,13,5,6,5,0,4] 0 (.node 68184523722 [5,0,1,8,1,6,5,0,4] 1 .leaf .leaf) .leaf)) (.node 70083287522 [2,10,2,6,17,12,7,2,4] 1 (.node 70082991863 [2,10,0,1,15,12,7,2,4] 1 (.node 70077685562 [2,12,7,6,12,10,7,2,4] 1 .leaf .leaf) .leaf) (.node 71139333741 [1,6,3,14,7,2,11,3,4] 0 (.node 70083303083 [2,12,7,8,17,12,7,2,4] 1 .leaf .leaf) .leaf))) (.node 74534403120 [2,12,7,6,10,5,7,7,4] 1 (.node 72512095560 [2,12,7,8,15,5,2,5,4] 1 (.node 72334603374 [2,10,2,9,2,10,17,4,4] 1 (.node 72334307715 [2,10,0,4,0,10,17,4,4] 1 .leaf .leaf) (.node 72512079999 [2,10,2,6,15,5,2,5,4] 1 .leaf .leaf)) (.node 74533069813 [1,5,0,2,0,5,7,7,4] 0 (.node 72517574058 [2,10,2,9,0,8,2,5,4] 1 .leaf .leaf) .leaf)) (.node 76876900127 [5,0,1,3,11,1,0,10,4] 0 (.node 74540020641 [2,12,7,8,15,7,7,7,4] 1 (.node 74540005080 [2,10,2,6,15,7,7,7,4] 1 .leaf .leaf) .leaf) (.node 76877522567 [5,4,15,17,15,1,0,10,4] 0 (.node 76877491445 [5,0,5,13,15,1,0,10,4] 0 .leaf .leaf) .leaf)))) (.node 81434232182 [2,10,0,4,2,18,1,15,4] 1 (.node 77100895934 [5,0,5,18,0,16,4,10,4] 2 (.node 77089815476 [5,4,15,17,10,11,4,10,4] 2 (.node 76888603025 [5,0,5,18,5,6,0,10,4] 0 (.node 76888572416 [5,4,15,13,5,6,0,10,4] 2 .leaf .leaf) (.node 77089784354 [5,0,5,13,10,11,4,10,4] 2 .leaf .leaf)) (.node 77100865325 [5,4,15,13,0,16,4,10,4] 2 (.node 77090365925 [5,0,1,3,15,11,4,10,4] 2 .leaf .leaf) .leaf)) (.node 79043363381 [1,5,1,4,10,2,8,12,4] 0 (.node 77731161232 [1,5,1,4,11,4,18,10,4] 0 (.node 77101477505 [5,0,1,8,5,16,4,10,4] 2 .leaf .leaf) .leaf) (.node 81428738123 [2,10,0,1,17,15,1,15,4] 1 (.node 80055690050 [1,5,1,3,7,12,10,13,4] 0 .leaf .leaf) .leaf))) (.node 115099013544 [2,10,0,4,0,10,14,14,6] 1 (.node 111698287314 [1,5,1,4,11,4,18,10,6] 0 (.node 108387023497 [1,6,3,13,5,16,4,7,6] 0 (.node 91403460456 [1,6,3,13,5,16,4,7,5] 0 .leaf .leaf) (.node 110758447014 [2,10,2,9,0,5,17,9,6] 1 .leaf .leaf)) (.node 113904361202 [1,5,1,4,10,2,8,13,6] 0 (.node 112784973143 [1,6,3,14,8,6,3,12,6] 0 .leaf .leaf) .leaf)) (.node 120851705863 [1,6,3,13,5,15,3,2,7] 0 (.node 115205746443 [2,10,0,4,2,15,16,14,6] 1 (.node 115099309203 [2,10,2,9,2,10,14,14,6] 1 .leaf .leaf) .leaf) (.node 123272651360 [2,10,2,9,0,5,17,4,7] 1 (.node 120854503594 [1,5,1,3,8,16,3,2,7] 0 .leaf .leaf) .leaf)))))) (.node 152908027072 [10,0,11,7,11,3,1,0,9] 1 (.node 149066435285 [2,10,2,9,2,10,14,14,8] 1 (.node 144811743609 [5,0,5,13,15,1,0,10,8] 0 (.node 144622291170 [5,0,5,18,5,1,15,9,8] 2 (.node 142235694649 [1,6,3,14,8,6,2,7,8] 0 (.node 134168487917 [1,5,1,3,8,16,1,17,7] 0 (.node 134165690186 [1,6,3,13,5,15,1,17,7] 0 .leaf .leaf) (.node 134221768268 [1,5,0,0,18,18,2,17,7] 0 .leaf .leaf)) (.node 144622260561 [5,4,15,13,5,1,15,9,8] 2 (.node 144621699852 [5,0,1,8,1,1,15,9,8] 2 .leaf .leaf) .leaf)) (.node 144633495603 [5,4,15,17,15,5,15,9,8] 2 (.node 144633464481 [5,0,5,13,15,5,15,9,8] 2 (.node 144632873163 [5,0,1,3,11,5,15,9,8] 2 .leaf .leaf) .leaf) (.node 144811152291 [5,0,1,3,11,1,0,10,8] 0 (.node 144725573096 [2,10,2,9,0,5,17,9,8] 1 .leaf .leaf) .leaf))) (.node 145024618089 [5,0,1,3,15,11,4,10,8] 2 (.node 144822855189 [5,0,5,18,5,6,0,10,8] 0 (.node 144822263871 [5,0,1,8,1,6,0,10,8] 0 (.node 144811774731 [5,4,15,17,15,1,0,10,8] 0 .leaf .leaf) (.node 144822824580 [5,4,15,13,5,6,0,10,8] 2 .leaf .leaf)) (.node 145024067640 [5,4,15,17,10,11,4,10,8] 2 (.node 145024036518 [5,0,5,13,10,11,4,10,8] 2 .leaf .leaf) .leaf)) (.node 145035729669 [5,0,1,8,5,16,4,10,8] 2 (.node 145035148098 [5,0,5,18,0,16,4,10,8] 2 (.node 145035117489 [5,4,15,13,0,16,4,10,8] 2 .leaf .leaf) .leaf) (.node 149066139626 [2,10,0,4,0,10,14,14,8] 1 (.node 148939570403 [1,5,0,0,17,15,11,14,8] 0 .leaf .leaf) .leaf)))) (.node 152880698645 [5,0,5,13,10,11,0,0,9] 2 (.node 149172872525 [2,10,0,4,2,15,16,14,8] 1 (.node 149079886680 [5,0,5,13,10,15,14,14,8] 2 (.node 149068713369 [5,0,5,18,0,11,14,14,8] 2 (.node 149068682760 [5,4,15,13,0,11,14,14,8] 2 .leaf .leaf) (.node 149069294940 [5,0,1,8,5,11,14,14,8] 2 .leaf .leaf)) (.node 149080468251 [5,0,1,3,15,15,14,14,8] 2 (.node 149079917802 [5,4,15,17,10,15,14,14,8] 2 .leaf .leaf) .leaf)) (.node 151152050958 [1,5,1,3,8,16,1,17,8] 0 (.node 151150733765 [2,10,0,1,17,15,1,17,8] 1 (.node 151149253227 [1,6,3,13,5,15,1,17,8] 0 .leaf .leaf) .leaf) (.node 151205331309 [1,5,0,0,18,18,2,17,8] 0 (.node 151156227824 [2,10,0,4,2,18,1,17,8] 1 .leaf .leaf) .leaf))) (.node 152906854183 [10,0,11,7,2,3,1,0,9] 3 (.node 152891810225 [5,0,5,18,0,16,0,0,9] 1 (.node 152881280216 [5,0,1,3,15,11,0,0,9] 0 (.node 152880729767 [5,4,15,17,10,11,0,0,9] 1 .leaf .leaf) (.node 152891779616 [5,4,15,13,0,16,0,0,9] 0 .leaf .leaf)) (.node 152906850934 [10,0,2,7,2,3,1,0,9] 1 (.node 152892391796 [5,0,1,8,5,16,0,0,9] 0 .leaf .leaf) .leaf)) (.node 152906915914 [10,0,11,16,2,3,1,0,9] 0 (.node 152906912665 [10,0,2,16,2,3,1,0,9] 3 (.node 152906854354 [10,9,11,7,2,3,1,0,9] 0 .leaf .leaf) .leaf) (.node 152908023823 [10,0,2,7,11,3,1,0,9] 1 (.node 152906916085 [10,9,11,16,2,3,1,0,9] 2 .leaf .leaf) .leaf))))) (.node 153330325594 [10,0,2,16,2,3,10,0,9] 0 (.node 152930312134 [10,9,11,7,11,12,1,0,9] 3 (.node 152929139245 [10,9,11,7,2,12,1,0,9] 1 (.node 152908088974 [10,9,11,16,11,3,1,0,9] 1 (.node 152908085554 [10,0,2,16,11,3,1,0,9] 0 (.node 152908027243 [10,9,11,7,11,3,1,0,9] 3 .leaf .leaf) (.node 152908088803 [10,0,11,16,11,3,1,0,9] 3 .leaf .leaf)) (.node 152929139074 [10,0,11,7,2,12,1,0,9] 0 (.node 152929135825 [10,0,2,7,2,12,1,0,9] 3 .leaf .leaf) .leaf)) (.node 152929200976 [10,9,11,16,2,12,1,0,9] 0 (.node 152929200805 [10,0,11,16,2,12,1,0,9] 2 (.node 152929197556 [10,0,2,16,2,12,1,0,9] 1 .leaf .leaf) .leaf) (.node 152930311963 [10,0,11,7,11,12,1,0,9] 3 (.node 152930308714 [10,0,2,7,11,12,1,0,9] 0 .leaf .leaf) .leaf))) (.node 153102338927 [5,0,1,8,1,6,5,0,9] 1 (.node 153091227347 [5,0,1,3,11,1,5,0,9] 2 (.node 152930373694 [10,0,11,16,11,12,1,0,9] 1 (.node 152930370445 [10,0,2,16,11,12,1,0,9] 1 .leaf .leaf) (.node 152930373865 [10,9,11,16,11,12,1,0,9] 3 .leaf .leaf)) (.node 153091849787 [5,4,15,17,15,1,5,0,9] 2 (.node 153091818665 [5,0,5,13,15,1,5,0,9] 2 .leaf .leaf) .leaf)) (.node 153330263863 [10,0,2,7,2,3,10,0,9] 3 (.node 153102930245 [5,0,5,18,5,6,5,0,9] 2 (.node 153102899636 [5,4,15,13,5,6,5,0,9] 0 .leaf .leaf) .leaf) (.node 153330267283 [10,9,11,7,2,3,10,0,9] 3 (.node 153330267112 [10,0,11,7,2,3,10,0,9] 3 .leaf .leaf) .leaf)))) (.node 153352613734 [10,0,11,16,2,12,10,0,9] 3 (.node 153331501732 [10,0,11,16,11,3,10,0,9] 0 (.node 153331440001 [10,0,11,7,11,3,10,0,9] 3 (.node 153330329014 [10,9,11,16,2,3,10,0,9] 3 (.node 153330328843 [10,0,11,16,2,3,10,0,9] 3 .leaf .leaf) (.node 153331436752 [10,0,2,7,11,3,10,0,9] 3 .leaf .leaf)) (.node 153331498483 [10,0,2,16,11,3,10,0,9] 3 (.node 153331440172 [10,9,11,7,11,3,10,0,9] 0 .leaf .leaf) .leaf)) (.node 153352552003 [10,0,11,7,2,12,10,0,9] 3 (.node 153352548754 [10,0,2,7,2,12,10,0,9] 0 (.node 153331501903 [10,9,11,16,11,3,10,0,9] 3 .leaf .leaf) .leaf) (.node 153352610485 [10,0,2,16,2,12,10,0,9] 2 (.node 153352552174 [10,9,11,7,2,12,10,0,9] 3 .leaf .leaf) .leaf))) (.node 153353786794 [10,9,11,16,11,12,10,0,9] 0 (.node 153353725063 [10,9,11,7,11,12,10,0,9] 1 (.node 153353721643 [10,0,2,7,11,12,10,0,9] 3 (.node 153352613905 [10,9,11,16,2,12,10,0,9] 3 .leaf .leaf) (.node 153353724892 [10,0,11,7,11,12,10,0,9] 0 .leaf .leaf)) (.node 153353786623 [10,0,11,16,11,12,10,0,9] 3 (.node 153353783374 [10,0,2,16,11,12,10,0,9] 3 .leaf .leaf) .leaf)) (.node 154570803362 [2,10,2,9,2,10,17,1,9] 1 (.node 154570507703 [2,10,0,4,0,10,17,1,9] 1 (.node 153947738489 [1,1,2,9,9,5,4,1,9] 4 .leaf .leaf) .leaf) (.node 157135904198 [5,0,1,8,1,1,15,4,9] 2 (.node 157010784711 [2,12,7,6,10,7,12,4,9] 1 .leaf .leaf) .leaf))))))) (.node 305758921723 [10,9,11,7,2,3,1,0,18] 0 (.node 239488618567 [2,10,2,9,2,10,17,1,14] 1 (.node 166352047387 [2,10,0,4,2,18,1,15,9] 1 (.node 161805826912 [5,0,1,8,1,6,0,10,9] 0 (.node 159217638682 [2,10,2,6,15,5,2,7,9] 1 (.node 157147699949 [5,4,15,17,15,5,15,4,9] 2 (.node 157147077509 [5,0,1,3,11,5,15,4,9] 2 (.node 157136495516 [5,0,5,18,5,1,15,4,9] 2 .leaf .leaf) (.node 157147668827 [5,0,5,13,15,5,15,4,9] 2 .leaf .leaf)) (.node 159153609099 [1,5,0,0,18,17,0,7,9] 0 (.node 157239777442 [2,10,2,9,0,5,17,4,9] 1 .leaf .leaf) .leaf)) (.node 161794715332 [5,0,1,3,11,1,0,10,9] 0 (.node 159219257690 [1,6,3,14,8,6,2,7,9] 0 (.node 159217654243 [2,12,7,8,15,5,2,7,9] 1 .leaf .leaf) (.node 159223132741 [2,10,2,9,0,8,2,7,9] 1 .leaf .leaf)) (.node 161795337772 [5,4,15,17,15,1,0,10,9] 0 (.node 161795306650 [5,0,5,13,15,1,0,10,9] 0 .leaf .leaf) .leaf))) (.node 162018711139 [5,0,5,18,0,16,4,10,9] 2 (.node 162007630681 [5,4,15,17,10,11,4,10,9] 2 (.node 161806418230 [5,0,5,18,5,6,0,10,9] 0 (.node 161806387621 [5,4,15,13,5,6,0,10,9] 2 .leaf .leaf) (.node 162007599559 [5,0,5,13,10,11,4,10,9] 2 .leaf .leaf)) (.node 162018680530 [5,4,15,13,0,16,4,10,9] 2 (.node 162008181130 [5,0,1,3,15,11,4,10,9] 2 .leaf .leaf) .leaf)) (.node 163961178586 [1,5,1,4,10,2,8,12,9] 0 (.node 162648976437 [1,5,1,4,11,4,18,10,9] 0 (.node 162019292710 [5,0,1,8,5,16,4,10,9] 2 .leaf .leaf) .leaf) (.node 166346553328 [2,10,0,1,17,15,1,15,9] 1 (.node 164973505255 [1,5,1,3,7,12,10,13,9] 0 .leaf .leaf) .leaf)))) (.node 203049892171 [1,5,0,0,18,18,2,18,11] 0 (.node 195318098500 [1,5,1,3,7,12,9,9,11] 0 (.node 185053878999 [1,5,0,2,1,9,0,17,10] 0 (.node 178334535459 [1,5,1,3,7,12,9,9,10] 0 (.node 176137172140 [1,5,0,0,18,17,0,7,10] 0 .leaf .leaf) (.node 178387815810 [1,5,0,0,17,14,10,9,10] 0 .leaf .leaf)) (.node 195252800459 [1,5,0,2,0,5,8,9,11] 0 (.node 193120735181 [1,5,0,0,18,17,0,7,11] 0 .leaf .leaf) .leaf)) (.node 199722159154 [1,5,0,2,0,5,8,14,11] 0 (.node 197509974258 [1,5,1,4,11,4,18,11,11] 0 (.node 195371378851 [1,5,0,0,17,14,10,9,11] 0 .leaf .leaf) .leaf) (.node 202037442040 [1,5,0,2,1,9,0,17,11] 0 (.node 199788131677 [2,12,7,6,12,12,9,14,11] 1 .leaf .leaf) .leaf))) (.node 229213815533 [1,5,1,4,10,2,8,9,13] 0 (.node 216699611187 [1,5,1,4,10,2,8,14,12] 0 (.node 207961473834 [2,12,7,6,10,7,12,4,12] 1 (.node 204453709983 [1,5,0,0,17,15,13,0,12] 0 .leaf .leaf) (.node 210104298222 [1,5,0,0,18,17,0,7,12] 0 .leaf .leaf)) (.node 227013852653 [1,5,0,2,1,7,18,6,13] 0 (.node 226960695764 [1,5,1,4,11,4,17,6,13] 0 .leaf .leaf) .leaf)) (.node 235878431208 [2,10,0,4,2,15,16,16,13] 1 (.node 233755257759 [2,12,7,6,12,12,9,14,13] 1 (.node 233683174228 [1,5,1,4,10,2,8,14,13] 0 .leaf .leaf) .leaf) (.node 239488322908 [2,10,0,4,0,10,17,1,14] 1 (.node 236898439861 [1,5,0,2,1,9,0,18,13] 0 .leaf .leaf) .leaf))))) (.node 250738820800 [2,12,7,6,12,12,9,14,14] 1 (.node 246288409402 [5,4,15,13,5,1,10,9,14] 2 (.node 243945336125 [2,10,2,9,0,5,17,6,14] 1 (.node 241706676971 [2,12,7,8,17,12,7,4,14] 1 (.node 241706365751 [2,10,0,1,15,12,7,4,14] 1 (.node 241701059450 [2,12,7,6,12,10,7,4,14] 1 .leaf .leaf) (.node 241706661410 [2,10,2,6,17,12,7,4,14] 1 .leaf .leaf)) (.node 243944258805 [1,5,1,4,11,4,17,6,14] 0 (.node 241928599916 [2,12,7,6,10,7,12,4,14] 1 .leaf .leaf) .leaf)) (.node 244965296043 [1,5,0,0,18,17,0,8,14] 0 (.node 244071424304 [1,5,0,0,18,17,0,7,14] 0 (.node 243997415694 [1,5,0,2,1,7,18,6,14] 0 .leaf .leaf) .leaf) (.node 246287848693 [5,0,1,8,1,1,10,9,14] 2 (.node 246197378574 [1,5,1,4,10,2,8,9,14] 0 .leaf .leaf) .leaf))) (.node 246501314491 [5,0,1,8,5,11,14,9,14] 2 (.node 246299644444 [5,4,15,17,15,5,10,9,14] 2 (.node 246299022004 [5,0,1,3,11,5,10,9,14] 2 (.node 246288440011 [5,0,5,18,5,1,10,9,14] 2 .leaf .leaf) (.node 246299613322 [5,0,5,13,15,5,10,9,14] 2 .leaf .leaf)) (.node 246500732920 [5,0,5,18,0,11,14,9,14] 2 (.node 246500702311 [5,4,15,13,0,11,14,9,14] 2 .leaf .leaf) .leaf)) (.node 246512487802 [5,0,1,3,15,15,14,9,14] 2 (.node 246511937353 [5,4,15,17,10,15,14,9,14] 2 (.node 246511906231 [5,0,5,13,10,15,14,9,14] 2 .leaf .leaf) .leaf) (.node 248340960854 [1,6,3,13,4,13,15,11,14] 0 (.node 247097361321 [1,5,0,2,0,5,8,10,14] 0 .leaf .leaf) .leaf)))) (.node 290265396927 [1,5,0,0,17,15,13,1,17] 0 (.node 282308086936 [1,6,3,13,4,13,15,11,16] 0 (.node 277564011573 [1,6,3,13,5,16,9,6,16] 0 (.node 260580448532 [1,6,3,13,5,16,9,6,15] 0 (.node 252988131163 [1,5,0,2,1,9,0,17,14] 0 .leaf .leaf) (.node 265324523895 [1,6,3,13,4,13,15,11,15] 0 .leaf .leaf)) (.node 281064487403 [1,5,0,2,0,5,8,10,16] 0 (.node 278858413515 [1,5,0,2,1,7,18,7,16] 0 .leaf .leaf) .leaf)) (.node 284471367239 [2,10,2,6,17,12,4,14,16] 1 (.node 284471071580 [2,10,0,1,15,12,4,14,16] 1 (.node 284465765279 [2,12,7,6,12,10,4,14,16] 1 .leaf .leaf) .leaf) (.node 284577804479 [2,10,0,1,17,17,6,14,16] 1 (.node 284471382800 [2,12,7,8,17,12,4,14,16] 1 .leaf .leaf) .leaf))) (.node 296985571585 [2,10,2,6,17,12,4,9,17] 1 (.node 294547574614 [1,6,3,13,5,16,9,6,17] 0 (.node 292644709396 [2,10,2,6,15,7,7,4,17] 1 (.node 292639107436 [2,12,7,6,10,5,7,4,17] 1 .leaf .leaf) (.node 292644724957 [2,12,7,8,15,7,7,4,17] 1 .leaf .leaf)) (.node 296985275926 [2,10,0,1,15,12,4,9,17] 1 (.node 296979969625 [2,12,7,6,12,10,4,9,17] 1 .leaf .leaf) .leaf)) (.node 303579381250 [1,5,0,0,17,15,11,16,17] 0 (.node 297092008825 [2,10,0,1,17,17,6,9,17] 1 (.node 296985587146 [2,12,7,8,17,12,4,9,17] 1 .leaf .leaf) .leaf) (.node 305758921552 [10,0,11,7,2,3,1,0,18] 3 (.node 305758918303 [10,0,2,7,2,3,1,0,18] 1 .leaf .leaf) .leaf)))))) (.node 314222100857 [5,0,1,8,1,1,10,9,18] 2 (.node 306182396212 [10,0,11,16,2,3,10,0,18] 3 (.node 305781264925 [10,0,2,16,2,12,1,0,18] 1 (.node 305760152923 [10,0,2,16,11,3,1,0,18] 0 (.node 305760091192 [10,0,2,7,11,3,1,0,18] 1 (.node 305758983283 [10,0,11,16,2,3,1,0,18] 0 (.node 305758980034 [10,0,2,16,2,3,1,0,18] 3 .leaf .leaf) (.node 305758983454 [10,9,11,16,2,3,1,0,18] 2 .leaf .leaf)) (.node 305760094612 [10,9,11,7,11,3,1,0,18] 3 (.node 305760094441 [10,0,11,7,11,3,1,0,18] 1 .leaf .leaf) .leaf)) (.node 305781203194 [10,0,2,7,2,12,1,0,18] 3 (.node 305760156343 [10,9,11,16,11,3,1,0,18] 1 (.node 305760156172 [10,0,11,16,11,3,1,0,18] 3 .leaf .leaf) .leaf) (.node 305781206614 [10,9,11,7,2,12,1,0,18] 1 (.node 305781206443 [10,0,11,7,2,12,1,0,18] 0 .leaf .leaf) .leaf))) (.node 305782441063 [10,0,11,16,11,12,1,0,18] 1 (.node 305782379332 [10,0,11,7,11,12,1,0,18] 3 (.node 305781268345 [10,9,11,16,2,12,1,0,18] 0 (.node 305781268174 [10,0,11,16,2,12,1,0,18] 2 .leaf .leaf) (.node 305782376083 [10,0,2,7,11,12,1,0,18] 0 .leaf .leaf)) (.node 305782437814 [10,0,2,16,11,12,1,0,18] 1 (.node 305782379503 [10,9,11,7,11,12,1,0,18] 3 .leaf .leaf) .leaf)) (.node 306182334481 [10,0,11,7,2,3,10,0,18] 3 (.node 306182331232 [10,0,2,7,2,3,10,0,18] 3 (.node 305782441234 [10,9,11,16,11,12,1,0,18] 3 .leaf .leaf) .leaf) (.node 306182392963 [10,0,2,16,2,3,10,0,18] 0 (.node 306182334652 [10,9,11,7,2,3,10,0,18] 1 .leaf .leaf) .leaf)))) (.node 306204681274 [10,9,11,16,2,12,10,0,18] 1 (.node 306183569272 [10,9,11,16,11,3,10,0,18] 3 (.node 306183507541 [10,9,11,7,11,3,10,0,18] 0 (.node 306183504121 [10,0,2,7,11,3,10,0,18] 3 (.node 306182396383 [10,9,11,16,2,3,10,0,18] 3 .leaf .leaf) (.node 306183507370 [10,0,11,7,11,3,10,0,18] 3 .leaf .leaf)) (.node 306183569101 [10,0,11,16,11,3,10,0,18] 0 (.node 306183565852 [10,0,2,16,11,3,10,0,18] 3 .leaf .leaf) .leaf)) (.node 306204619543 [10,9,11,7,2,12,10,0,18] 3 (.node 306204619372 [10,0,11,7,2,12,10,0,18] 1 (.node 306204616123 [10,0,2,7,2,12,10,0,18] 0 .leaf .leaf) .leaf) (.node 306204681103 [10,0,11,16,2,12,10,0,18] 3 (.node 306204677854 [10,0,2,16,2,12,10,0,18] 2 .leaf .leaf) .leaf))) (.node 307239927767 [1,6,3,13,4,12,13,1,18] 0 (.node 306205850743 [10,0,2,16,11,12,10,0,18] 3 (.node 306205792261 [10,0,11,7,11,12,10,0,18] 0 (.node 306205789012 [10,0,2,7,11,12,10,0,18] 3 .leaf .leaf) (.node 306205792432 [10,9,11,7,11,12,10,0,18] 1 .leaf .leaf)) (.node 306205854163 [10,9,11,16,11,12,10,0,18] 0 (.node 306205853992 [10,0,11,16,11,12,10,0,18] 3 .leaf .leaf) .leaf)) (.node 313833909725 [1,6,3,13,5,15,1,9,18] 0 (.node 309389709842 [1,6,3,14,8,6,2,4,18] 0 (.node 307242725498 [1,5,1,3,7,13,13,1,18] 0 .leaf .leaf) .leaf) (.node 313889987807 [1,5,0,0,18,18,2,9,18] 0 (.node 313836707456 [1,5,1,3,8,16,1,9,18] 0 .leaf .leaf) .leaf))))) (.node 314250638083 [10,9,11,7,11,12,10,9,18] 0 (.node 314228414752 [10,0,11,16,11,3,10,9,18] 3 (.node 314227241863 [10,0,11,16,2,3,10,9,18] 3 (.node 314227180132 [10,0,11,7,2,3,10,9,18] 3 (.node 314222692175 [5,0,5,18,5,1,10,9,18] 2 (.node 314222661566 [5,4,15,13,5,1,10,9,18] 2 .leaf .leaf) (.node 314227176883 [10,0,2,7,2,3,10,9,18] 0 .leaf .leaf)) (.node 314227238614 [10,0,2,16,2,3,10,9,18] 3 (.node 314227180303 [10,9,11,7,2,3,10,9,18] 3 .leaf .leaf) .leaf)) (.node 314228353021 [10,0,11,7,11,3,10,9,18] 0 (.node 314228349772 [10,0,2,7,11,3,10,9,18] 3 (.node 314227242034 [10,9,11,16,2,3,10,9,18] 3 .leaf .leaf) .leaf) (.node 314228411503 [10,0,2,16,11,3,10,9,18] 3 (.node 314228353192 [10,9,11,7,11,3,10,9,18] 3 .leaf .leaf) .leaf))) (.node 314249465194 [10,9,11,7,2,12,10,9,18] 1 (.node 314233896608 [5,4,15,17,15,5,10,9,18] 2 (.node 314233274168 [5,0,1,3,11,5,10,9,18] 2 (.node 314228414923 [10,9,11,16,11,3,10,9,18] 0 .leaf .leaf) (.node 314233865486 [5,0,5,13,15,5,10,9,18] 2 .leaf .leaf)) (.node 314249465023 [10,0,11,7,2,12,10,9,18] 3 (.node 314249461774 [10,0,2,7,2,12,10,9,18] 3 .leaf .leaf) .leaf)) (.node 314249526925 [10,9,11,16,2,12,10,9,18] 3 (.node 314249526754 [10,0,11,16,2,12,10,9,18] 3 (.node 314249523505 [10,0,2,16,2,12,10,9,18] 0 .leaf .leaf) .leaf) (.node 314250637912 [10,0,11,7,11,12,10,9,18] 3 (.node 314250634663 [10,0,2,7,11,12,10,9,18] 3 .leaf .leaf) .leaf)))) (.node 318359346502 [1,5,0,0,18,18,2,14,18] 0 (.node 314446158395 [5,0,5,13,10,15,14,9,18] 0 (.node 314434954475 [5,4,15,13,0,11,14,9,18] 0 (.node 314250699643 [10,0,11,16,11,12,10,9,18] 0 (.node 314250696394 [10,0,2,16,11,12,10,9,18] 3 .leaf .leaf) (.node 314250699814 [10,9,11,16,11,12,10,9,18] 3 .leaf .leaf)) (.node 314435566655 [5,0,1,8,5,11,14,9,18] 2 (.node 314434985084 [5,0,5,18,0,11,14,9,18] 2 .leaf .leaf) .leaf)) (.node 316156758088 [1,6,3,14,7,3,13,11,18] 0 (.node 314446739966 [5,0,1,3,15,15,14,9,18] 2 (.node 314446189517 [5,4,15,17,10,15,14,9,18] 0 .leaf .leaf) .leaf) (.node 318306066151 [1,5,1,3,8,16,1,14,18] 0 (.node 318303268420 [1,6,3,13,5,15,1,14,18] 0 .leaf .leaf) .leaf))) (.node 318438508882 [2,12,7,8,17,12,4,14,18] 1 (.node 318435735455 [5,0,1,3,15,11,4,14,18] 2 (.node 318435153884 [5,0,5,13,10,11,4,14,18] 2 (.node 318432891361 [2,12,7,6,12,10,4,14,18] 1 .leaf .leaf) (.node 318435185006 [5,4,15,17,10,11,4,14,18] 2 .leaf .leaf)) (.node 318438493321 [2,10,2,6,17,12,4,14,18] 1 (.node 318438197662 [2,10,0,1,15,12,4,14,18] 1 .leaf .leaf) .leaf)) (.node 318446847035 [5,0,1,8,5,16,4,14,18] 2 (.node 318446265464 [5,0,5,18,0,16,4,14,18] 2 (.node 318446234855 [5,4,15,13,0,16,4,14,18] 0 .leaf .leaf) .leaf) (.node 320562944291 [1,5,0,0,17,15,11,16,18] 0 (.node 318544930561 [2,10,0,1,17,17,6,14,18] 1 .leaf .leaf) .leaf))))))))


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

def path1123_k4 : Rows :=
  [[10,4,6,4],
   [1,5,10,10],
   [2,11,1,1],
   [5,2,3,2],
   [10,4,6,4]]

def path1123_k5 : Rows :=
  [[10,5,2,10,9],
   [1,6,7,3,0],
   [2,12,14,6,0],
   [5,5,9,13,0]]

def path1123_k6 : Rows :=
  [[10,3,9,5,2,8],
   [1,4,12,14,7,10],
   [2,9,5,9,16,0],
   [4,18,11,9,12,1],
   [9,17,4,0,5,3]]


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
