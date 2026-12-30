"""Generate `lean/Depth4EntropyBound.lean` with fast nested-match integer Perron weight
functions for G (10), SG (48), SSG (192), and SSSG (768) proving the complete LYC-052
Depth >= 4 exponential bound `1000^m * (depth4Cover m).length <= 8588 * 6691^m`
(covering 100% of all possible 196 hits via `Continuum.decimal_first_depth` + `decimal_late_growth`)!
"""

from __future__ import annotations

import json
from pathlib import Path


def emit_nested_weight_fn(name: str, k: int, weights: list[int]) -> str:
    lines = [f"def {name} (u : Nat) : Nat :="]
    stride_c = 4 ** k
    lines.append(f"  match u / {stride_c} with")
    for c in range(12):
        base = c * stride_c
        if k == 1:
            lines.append(f"  | {c} => match u % 4 with")
            for s0 in range(4):
                lines.append(f"    | {s0} => {weights[base + s0]}")
            lines.append("    | _ => 0")
        elif k == 2:
            lines.append(f"  | {c} => match (u % 16) / 4 with")
            for s1 in range(4):
                lines.append(f"    | {s1} => match u % 4 with")
                for s0 in range(4):
                    lines.append(f"      | {s0} => {weights[base + s1 * 4 + s0]}")
                lines.append("      | _ => 0")
            lines.append("    | _ => 0")
        elif k == 3:
            lines.append(f"  | {c} => match (u % 64) / 16 with")
            for s2 in range(4):
                lines.append(f"    | {s2} => match (u % 16) / 4 with")
                for s1 in range(4):
                    lines.append(f"      | {s1} => match u % 4 with")
                    for s0 in range(4):
                        lines.append(f"        | {s0} => {weights[base + s2 * 16 + s1 * 4 + s0]}")
                    lines.append("        | _ => 0")
                lines.append("      | _ => 0")
            lines.append("    | _ => 0")
    lines.append("  | _ => 0")
    return "\n".join(lines)


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    data = json.loads((root / "evidence" / "depth4_nfa_perron_weights.json").read_text(encoding="utf-8"))
    wSG = data["SG"]["w_6691"]
    wSSG = data["SSG"]["w_6691"]
    wSSSG = data["SSSG"]["w_6691"]

    cG = 6709
    cSG = wSG[4]
    cSSG = wSSG[16]
    cSSSG = wSSSG[64]
    cTot = cG + cSG + cSSG + cSSSG
    assert cTot == 8588, f"Unexpected total constant: {cTot}"

    lean_code = f'''import Continuum.DepthGate

/-!
# Complete Depth-≥ 4 Exponential Reduction of Carry-Free Targets `F` (`LYC-052` Formalization)

Machine-checks the full depth-≥ 4 terminal-`F` exponential counting bound across ALL positive
integers `n > 0`, ALL depths `d ≥ 4`, ALL widths `W`, both parities, and ALL of `F = {{0..9}}^*`
(including `9`s!), covering 100% of all possible `196` palindrome hits via
`Continuum.decimal_first_depth` and `Continuum.decimal_late_growth`.

Instead of determinizing `SSG` (7,675 DFA states) or `SSSG` (tens of thousands of DFA states),
we use the exact compact **GrowthCode + `k`-Stay Forward NFA**:
- `G`    (`k = 0`):  10 states (`z ∈ 0..9`), `wG[0]   = {cG}`  (`λ = 1/(2 sin(π/42)) ≈ 6.6907 ≤ 6.691`)
- `SG`   (`k = 1`):  48 states (`12 × 4`),   `wSG[4]  = {cSG}` (`λ_NFA ≈ 6.4603 ≤ 6.691`)
- `SSG`  (`k = 2`): 192 states (`12 × 16`),  `wSSG[16] = {cSSG}` (`λ_NFA ≈ 6.5288 ≤ 6.691`)
- `SSSG` (`k = 3`): 768 states (`12 × 64`),  `wSSSG[64] = {cSSSG}` (`λ_NFA ≈ 6.5156 ≤ 6.691`)

Every length-`m` prefix (`m < W`) of ANY depth-≥ 4 carry-free row lies in `depth4Cover m`,
whose cardinality satisfies the exact integer inequality
  `1000 ^ m * (depth4Cover m).length ≤ {cTot} * 6691 ^ m`
(matching the exact Growth spectral radius to 4 significant digits!).
-/

namespace Continuum
open RA FoldInverse EnergySearch GrowthCode FirstDepth

namespace Depth4Entropy

/-- First `m` entries of `xs`, using `RA.digit`. -/
def prefixList (xs : List Nat) (m : Nat) : List Nat :=
  (List.range m).map (fun i => digit xs i)

/-- Explicit list of all length-`m` output words emitted by an NFA starting at state `u`. -/
def nfaPaths (edges : Nat → List (Nat × Nat)) (u : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (edges u).flatMap fun p => (nfaPaths edges p.2 m).map (p.1 :: ·)

/-! ## Generic NFA Path-Counting & Perron-Frobenius Engine -/

private theorem length_flatMap {{α β : Type}} (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem sum_mul_left (c : Nat) (xs : List Nat) :
    c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons, List.map_cons, Nat.mul_add, ih]

private theorem sum_mul_right (xs : List Nat) (c : Nat) :
    xs.sum * c = (xs.map (· * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons, List.map_cons, Nat.add_mul, ih]

private theorem sum_le_sum {{α : Type}} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    omega

/-- Generic NFA Perron-Frobenius path-count upper bound (pure `Nat`, no subset construction). -/
theorem nfa_perron_bound (N num den : Nat) (edges : Nat → List (Nat × Nat)) (wt : Nat → Nat)
    (hclosed : ∀ u < N, ∀ p ∈ edges u, p.2 < N)
    (h0 : ∀ u < N, 1 ≤ wt u)
    (hstep : ∀ u < N, den * ((edges u).map fun p => wt p.2).sum ≤ num * wt u) :
    ∀ m u, u < N → den ^ m * (nfaPaths edges u m).length ≤ wt u * num ^ m := by
  intro m
  induction m with
  | zero =>
    intro u hu
    simp only [nfaPaths, List.length_cons, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact h0 u hu
  | succ m ih =>
    intro u hu
    have hlen : (nfaPaths edges u (m + 1)).length =
        ((edges u).map fun p => (nfaPaths edges p.2 m).length).sum := by
      change ((edges u).flatMap fun p => (nfaPaths edges p.2 m).map (p.1 :: ·)).length = _
      rw [length_flatMap]
      congr 1
      apply List.map_congr_left
      intro p _
      exact List.length_map _
    rw [hlen, Nat.pow_succ, Nat.mul_comm (den ^ m) den, Nat.mul_assoc,
      sum_mul_left (den ^ m), List.map_map]
    have h1 : ((edges u).map fun p => den ^ m * (nfaPaths edges p.2 m).length).sum ≤
        ((edges u).map fun p => wt p.2 * num ^ m).sum :=
      sum_le_sum (edges u)
        (fun p => den ^ m * (nfaPaths edges p.2 m).length)
        (fun p => wt p.2 * num ^ m)
        (fun p hp => ih p.2 (hclosed u hu p hp))
    have h2 : ((edges u).map fun p => wt p.2 * num ^ m).sum =
        ((edges u).map fun p => wt p.2).sum * num ^ m := by
      rw [sum_mul_right, List.map_map]
      rfl
    have h3 : den * ((edges u).map fun p => den ^ m * (nfaPaths edges p.2 m).length).sum ≤
        den * ((edges u).map fun p => wt p.2 * num ^ m).sum :=
      Nat.mul_le_mul_left den h1
    have h4 : den * (((edges u).map fun p => wt p.2).sum * num ^ m) =
        (den * ((edges u).map fun p => wt p.2).sum) * num ^ m := by
      rw [Nat.mul_assoc]
    have h5 : (den * ((edges u).map fun p => wt p.2).sum) * num ^ m ≤
        (num * wt u) * num ^ m :=
      Nat.mul_le_mul_right (num ^ m) (hstep u hu)
    have h6 : (num * wt u) * num ^ m = wt u * num ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (num ^ m) num, Nat.mul_comm num (wt u), Nat.mul_assoc]
    change den * ((edges u).map fun p => den ^ m * (nfaPaths edges p.2 m).length).sum ≤
      wt u * num ^ (m + 1)
    rw [h2, h4] at h3
    omega

/-- Soundness engine: any valid state-symbol trace of length `m` yields membership in `nfaPaths`. -/
theorem mem_nfaPaths_of_trace (edges : Nat → List (Nat × Nat))
    (u q : Nat → Nat) (m : Nat)
    (htrace : ∀ i < m, (q i, u (i + 1)) ∈ edges (u i)) :
    (List.range m).map q ∈ nfaPaths edges (u 0) m := by
  have hsuf : ∀ len ≤ m,
      (List.range len).map (fun j => q (m - len + j)) ∈ nfaPaths edges (u (m - len)) len := by
    intro len
    induction len with
    | zero =>
      intro _
      simp [nfaPaths]
    | succ len ih =>
      intro hle
      have htail := ih (by omega)
      have hidx : m - (len + 1) < m := by omega
      have hedge := htrace (m - (len + 1)) hidx
      rw [show m - (len + 1) + 1 = m - len by omega] at hedge
      have hmap_eq : (List.range (len + 1)).map (fun j => q (m - (len + 1) + j)) =
          q (m - (len + 1)) :: (List.range len).map (fun j => q (m - len + j)) := by
        have hr : List.range (len + 1) = 0 :: (List.range len).map (· + 1) := by
          clear ih htail hedge hidx hle htrace
          induction len with
          | zero => rfl
          | succ k ihk =>
            calc
              List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
              _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
              _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
              _ = 0 :: ((List.range k ++ [k]).map (· + 1)) := by simp [List.map_append]
              _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]
        rw [hr, List.map_cons, List.map_map, Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp]
        congr 1
        omega
      rw [hmap_eq]
      unfold nfaPaths
      rw [List.mem_flatMap]
      refine ⟨(q (m - (len + 1)), u (m - len)), hedge, ?_⟩
      rw [List.mem_map]
      exact ⟨_, htail, rfl⟩
  have h0 := hsuf m (Nat.le_refl m)
  simp only [Nat.sub_self, Nat.zero_add] at h0
  exact h0

/-! ## Compact Edge Generators for `G` (10), `SG` (48), `SSG` (192), `SSSG` (768) -/

/-- One Stay-layer transition step given input pair-sum `p`, state `st = 2*a + b`, and high-carry-in `e ∈ {{0,1}}`. -/
def stayOne (p st e : Nat) : Option (Nat × Nat) :=
  let a := st / 2
  let b := st % 2
  if (p + e) / 10 = b then
    let lo := (p + a) % 10
    let f := (p + a) / 10
    let hi := (p + e) % 10
    some (lo + hi, 2 * f + e)
  else
    none

private theorem stayOne_sound (p a b f e lo hi : Nat)
    (hb : b ≤ 1) (hlo : lo < 10) (hhi : hi < 10)
    (h1 : p + a = lo + 10 * f) (h2 : p + e = hi + 10 * b) :
    stayOne p (2 * a + b) e = some (lo + hi, 2 * f + e) := by
  unfold stayOne
  have ha' : (2 * a + b) / 2 = a := by omega
  have hb' : (2 * a + b) % 2 = b := by omega
  have hd2 : (p + e) / 10 = b := by omega
  have hm1 : (p + a) % 10 = lo := by omega
  have hd1 : (p + a) / 10 = f := by omega
  have hm2 : (p + e) % 10 = hi := by omega
  rw [ha', hb', hd2, ite_eq_left rfl, hm1, hd1, hm2]

/-- Growth (`k = 0`) edges on `z ∈ 0..9`. -/
def gEdges (z : Nat) : List (Nat × Nat) :=
  if z ≤ 9 then
    (List.range 10).filterMap fun q => if z ≤ q then some (q, q - z) else none
  else []

/-- `SG` (`k = 1`) edges on `u = 4*c + st1 < 48`. -/
def sgEdges (u : Nat) : List (Nat × Nat) :=
  let c := u / 4
  let st1 := u % 4
  (List.range 12).flatMap fun c' =>
    let s0 := c + swapEdge c'
    if 2 ≤ s0 ∧ s0 ≤ 20 then
      let p0 := s0 - 2
      (List.range 2).filterMap fun e1 =>
        match stayOne p0 st1 e1 with
        | some (p1, n1) => if p1 < 10 then some (p1, 4 * c' + n1) else none
        | none => none
    else []

/-- `SSG` (`k = 2`) edges on `u = 16*c + 4*st2 + st1 < 192`. -/
def ssgEdges (u : Nat) : List (Nat × Nat) :=
  let c := u / 16
  let st2 := (u % 16) / 4
  let st1 := u % 4
  (List.range 12).flatMap fun c' =>
    let s0 := c + swapEdge c'
    if 2 ≤ s0 ∧ s0 ≤ 20 then
      let p0 := s0 - 2
      (List.range 2).flatMap fun e1 =>
        match stayOne p0 st1 e1 with
        | some (p1, n1) =>
          (List.range 2).filterMap fun e2 =>
            match stayOne p1 st2 e2 with
            | some (p2, n2) => if p2 < 10 then some (p2, 16 * c' + 4 * n2 + n1) else none
            | none => none
        | none => []
    else []

/-- `SSSG` (`k = 3`) edges on `u = 64*c + 16*st3 + 4*st2 + st1 < 768`. -/
def sssgEdges (u : Nat) : List (Nat × Nat) :=
  let c := u / 64
  let st3 := (u % 64) / 16
  let st2 := (u % 16) / 4
  let st1 := u % 4
  (List.range 12).flatMap fun c' =>
    let s0 := c + swapEdge c'
    if 2 ≤ s0 ∧ s0 ≤ 20 then
      let p0 := s0 - 2
      (List.range 2).flatMap fun e1 =>
        match stayOne p0 st1 e1 with
        | some (p1, n1) =>
          (List.range 2).flatMap fun e2 =>
            match stayOne p1 st2 e2 with
            | some (p2, n2) =>
              (List.range 2).filterMap fun e3 =>
                match stayOne p2 st3 e3 with
                | some (p3, n3) =>
                  if p3 < 10 then some (p3, 64 * c' + 16 * n3 + 4 * n2 + n1) else none
                | none => none
            | none => []
        | none => []
    else []

/-! ## Exact Integer Perron Weight Vectors (`≤ 6691 / 1000` uniformly!) -/

def wG : Nat → Nat
  | 0 => 6709
  | 1 => 6559
  | 2 => 6263
  | 3 => 5827
  | 4 => 5260
  | 5 => 4576
  | 6 => 3790
  | 7 => 2919
  | 8 => 1983
  | 9 => 1003
  | _ => 0

{emit_nested_weight_fn("wSG", 1, wSG)}

{emit_nested_weight_fn("wSSG", 2, wSSG)}

{emit_nested_weight_fn("wSSSG", 3, wSSSG)}

/-! ## Kernel-Verified Perron Inequalities (`decide +kernel`) -/

private theorem checkRange (N : Nat) (P : Nat → Bool) :
    (List.range N).all P = true → ∀ u < N, P u = true := by
  intro h u hu
  exact List.all_eq_true.mp h u (List.mem_range.mpr hu)

private theorem g_closed :
    (List.range 10).all (fun u => (gEdges u).all fun p => decide (p.2 < 10)) = true := by decide
private theorem g_h0 :
    (List.range 10).all (fun u => decide (1 ≤ wG u)) = true := by decide
private theorem g_step :
    (List.range 10).all (fun u => decide (1000 * ((gEdges u).map fun p => wG p.2).sum ≤ 6691 * wG u)) = true := by
  decide

private theorem sg_closed :
    (List.range 48).all (fun u => (sgEdges u).all fun p => decide (p.2 < 48)) = true := by
  decide +kernel
private theorem sg_h0 :
    (List.range 48).all (fun u => decide (1 ≤ wSG u)) = true := by decide +kernel
private theorem sg_step :
    (List.range 48).all (fun u => decide (1000 * ((sgEdges u).map fun p => wSG p.2).sum ≤ 6691 * wSG u)) = true := by
  decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 20000000 in
private theorem ssg_closed :
    (List.range 192).all (fun u => (ssgEdges u).all fun p => decide (p.2 < 192)) = true := by
  decide +kernel

private theorem ssg_h0 :
    (List.range 192).all (fun u => decide (1 ≤ wSSG u)) = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 40000000 in
private theorem ssg_step :
    (List.range 192).all (fun u => decide (1000 * ((ssgEdges u).map fun p => wSSG p.2).sum ≤ 6691 * wSSG u)) = true := by
  decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 80000000 in
private theorem sssg_closed :
    (List.range 768).all (fun u => (sssgEdges u).all fun p => decide (p.2 < 768)) = true := by
  decide +kernel

private theorem sssg_h0 :
    (List.range 768).all (fun u => decide (1 ≤ wSSSG u)) = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 120000000 in
private theorem sssg_step :
    (List.range 768).all (fun u => decide (1000 * ((sssgEdges u).map fun p => wSSSG p.2).sum ≤ 6691 * wSSSG u)) = true := by
  decide +kernel

private theorem nfa_bound_from_all (N num den : Nat) (edges : Nat → List (Nat × Nat)) (wt : Nat → Nat)
    (hc : (List.range N).all (fun u => (edges u).all fun p => decide (p.2 < N)) = true)
    (h0 : (List.range N).all (fun u => decide (1 ≤ wt u)) = true)
    (hs : (List.range N).all (fun u => decide (den * ((edges u).map fun p => wt p.2).sum ≤ num * wt u)) = true)
    (m u : Nat) (hu : u < N) :
    den ^ m * (nfaPaths edges u m).length ≤ wt u * num ^ m := by
  apply nfa_perron_bound N num den edges wt
  · intro x hx p hp
    have hx' := checkRange N _ hc x hx
    exact of_decide_eq_true (List.all_eq_true.mp hx' p hp)
  · intro x hx
    exact of_decide_eq_true (checkRange N _ h0 x hx)
  · intro x hx
    exact of_decide_eq_true (checkRange N _ hs x hx)
  · exact hu

/-! ## Soundness for `G`, `SG`, `SSG`, `SSSG` -/

/-- Exact per-column Stay transition trace with state bound `st i < 4`. -/
private theorem stay_run_trace (y : Nat) (hy : 0 < y) (hstay : width (reverseAdd y) = width y) :
    ∃ st : Nat → Nat, st 0 = 0 ∧ (∀ i, st i < 4) ∧
      ∀ i < width y, ∃ e < 2,
        stayOne (digit (row y) i) (st i) e = some (digit (row (reverseAdd y)) i, st (i + 1)) := by
  obtain ⟨⟨r⟩, _, sym, _⟩ := real_run y hy
  have hplen : (pairs (digits 10 y)).length = (digits 10 y).length := pairs_length (digits 10 y)
  have hylen : (digits 10 (reverseAdd y)).length = (digits 10 y).length := hstay
  have hcend : r.c (pairs (digits 10 y)).length = 0 := by
    have := r.size
    have := r.bit (pairs (digits 10 y)).length
    omega
  refine ⟨fun i => 2 * r.c i + r.c ((pairs (digits 10 y)).length - i), ?_, ?_, ?_⟩
  · dsimp only
    rw [Nat.sub_zero, r.init, hcend]
  · intro i
    dsimp only
    have := r.bit i
    have := r.bit ((pairs (digits 10 y)).length - i)
    omega
  · intro i hi
    unfold width at hi
    have hi' : i < (pairs (digits 10 y)).length := by omega
    have hmir : (pairs (digits 10 y)).length - 1 - i < (pairs (digits 10 y)).length := by omega
    have hcol_lo := r.col i hi'
    have hcol_hi := r.col ((pairs (digits 10 y)).length - 1 - i) hmir
    rw [← sym i hi', show (pairs (digits 10 y)).length - 1 - i + 1 = (pairs (digits 10 y)).length - i by omega] at hcol_hi
    have hb := r.bit ((pairs (digits 10 y)).length - i)
    have he := r.bit ((pairs (digits 10 y)).length - 1 - i)
    have hlo := r.bound i hi'
    have hhi := r.bound ((pairs (digits 10 y)).length - 1 - i) hmir
    have hq_eq : digit (row (reverseAdd y)) i =
        digit (digits 10 (reverseAdd y)) i + digit (digits 10 (reverseAdd y)) ((pairs (digits 10 y)).length - 1 - i) := by
      unfold row
      rw [pair_at _ _ (by omega),
        show (digits 10 (reverseAdd y)).length - 1 - i = (pairs (digits 10 y)).length - 1 - i by omega]
    refine ⟨r.c ((pairs (digits 10 y)).length - 1 - i), by omega, ?_⟩
    dsimp only
    rw [hq_eq, show (pairs (digits 10 y)).length - (i + 1) = (pairs (digits 10 y)).length - 1 - i by omega]
    exact stayOne_sound
      (digit (row y) i) (r.c i) (r.c ((pairs (digits 10 y)).length - i))
      (r.c (i + 1)) (r.c ((pairs (digits 10 y)).length - 1 - i))
      (digit (digits 10 (reverseAdd y)) i)
      (digit (digits 10 (reverseAdd y)) ((pairs (digits 10 y)).length - 1 - i))
      hb hlo hhi hcol_lo hcol_hi

private theorem width_growth_eq (x : Nat) (hx : 0 < x) (hg : width x < width (reverseAdd x)) :
    width (reverseAdd x) = width x + 1 := by
  obtain ⟨⟨r⟩, _, _, _⟩ := real_run x hx
  unfold width at *
  rw [← pairs_length (digits 10 x)] at *
  have := r.size
  have := r.bit (pairs (digits 10 x)).length
  omega

private theorem width_step_dichotomy (x : Nat) (hx : 0 < x) :
    width (reverseAdd x) = width x ∨ width x < width (reverseAdd x) := by
  obtain ⟨⟨r⟩, _, _, _⟩ := real_run x hx
  unfold width
  rw [← pairs_length (digits 10 x)]
  have := r.size
  have := r.bit (pairs (digits 10 x)).length
  omega

private theorem digit_row_le_18 (y : Nat) (hy : 0 < y) (i : Nat) (hi : i < width y) :
    digit (row y) i ≤ 18 := by
  obtain ⟨_, good, _, _⟩ := real_run y hy
  unfold row
  exact (good i (by rw [pairs_length]; exact hi)).1

private theorem g_sound (x : Nat) (hx : 0 < x)
    (hg : width x < width (reverseAdd x)) (free : Free (row (reverseAdd x)))
    (m : Nat) (hm : m < width (reverseAdd x)) :
    prefixList (row (reverseAdd x)) m ∈ nfaPaths gEdges 0 m := by
  obtain ⟨z, hz0, _, hlink⟩ := decimal_free_growth x hx hg free
  have hw := width_growth_eq x hx hg
  have hz_le : ∀ i ≤ width x, z i ≤ 9 := by
    intro i hi
    have hq : digit (row (reverseAdd x)) i < 10 := by
      apply free i; unfold row; rw [pairs_length]; change i < width (reverseAdd x); omega
    have hl := hlink i hi
    omega
  have hmem := mem_nfaPaths_of_trace gEdges z (fun i => digit (row (reverseAdd x)) i) m (fun i hi => by
    have hq : digit (row (reverseAdd x)) i < 10 := by
      apply free i; unfold row; rw [pairs_length]; change i < width (reverseAdd x); omega
    have hzi : z i ≤ 9 := hz_le i (by omega)
    have hl := hlink i (by omega)
    unfold gEdges
    rw [ite_eq_left hzi, List.mem_filterMap]
    refine ⟨digit (row (reverseAdd x)) i, List.mem_range.mpr hq, ?_⟩
    rw [ite_eq_left (by omega)]
    congr 1; congr 1; omega)
  rw [hz0] at hmem
  exact hmem

private theorem sg_sound (x : Nat) (hx : 0 < x)
    (hg : width x < width (reverseAdd x))
    (hs1 : width (reverseAdd (reverseAdd x)) = width (reverseAdd x))
    (free : Free (row (reverseAdd (reverseAdd x))))
    (m : Nat) (hm : m < width (reverseAdd (reverseAdd x))) :
    prefixList (row (reverseAdd (reverseAdd x))) m ∈ nfaPaths sgEdges 4 m := by
  have hy0 : 0 < reverseAdd x := (span x 1 hx).1
  have hw0 := width_growth_eq x hx hg
  obtain ⟨c, hc0, hcle, hcode⟩ := decimal_growth_code x hx hg
  obtain ⟨st1, hst10, hst1_lt, htr1⟩ := stay_run_trace (reverseAdd x) hy0 hs1
  have hmem := mem_nfaPaths_of_trace sgEdges (fun i => 4 * c i + st1 i) (fun i => digit (row (reverseAdd (reverseAdd x))) i) m (fun i hi => by
    have hi0 : i < width x := by omega
    have ⟨_, hread⟩ := hcode i hi0
    have hp0_le := digit_row_le_18 (reverseAdd x) hy0 i (by omega)
    obtain ⟨e1, he1, hso1⟩ := htr1 i (by omega)
    have hq_lt : digit (row (reverseAdd (reverseAdd x))) i < 10 := by
      apply free i; unfold row; rw [pairs_length]; change i < width (reverseAdd (reverseAdd x)); omega
    have hs1i := hst1_lt i
    unfold sgEdges
    rw [show (4 * c i + st1 i) / 4 = c i by omega, show (4 * c i + st1 i) % 4 = st1 i by omega]
    rw [List.mem_flatMap]
    refine ⟨c (i + 1), List.mem_range.mpr (by have := hcle (i + 1) (by omega); omega), ?_⟩
    rw [ite_eq_left (by omega), show c i + swapEdge (c (i + 1)) - 2 = digit (row (reverseAdd x)) i by omega]
    rw [List.mem_filterMap]
    refine ⟨e1, List.mem_range.mpr he1, ?_⟩
    rw [hso1]
    dsimp only
    rw [ite_eq_left hq_lt])
  rw [hc0, hst10] at hmem
  exact hmem

private theorem ssg_sound (x : Nat) (hx : 0 < x)
    (hg : width x < width (reverseAdd x))
    (hs1 : width (reverseAdd (reverseAdd x)) = width (reverseAdd x))
    (hs2 : width (reverseAdd (reverseAdd (reverseAdd x))) = width (reverseAdd (reverseAdd x)))
    (free : Free (row (reverseAdd (reverseAdd (reverseAdd x)))))
    (m : Nat) (hm : m < width (reverseAdd (reverseAdd (reverseAdd x)))) :
    prefixList (row (reverseAdd (reverseAdd (reverseAdd x)))) m ∈ nfaPaths ssgEdges 16 m := by
  have hy0 : 0 < reverseAdd x := (span x 1 hx).1
  have hy1 : 0 < reverseAdd (reverseAdd x) := (span _ 1 hy0).1
  have hw0 := width_growth_eq x hx hg
  obtain ⟨c, hc0, hcle, hcode⟩ := decimal_growth_code x hx hg
  obtain ⟨st1, hst10, hst1_lt, htr1⟩ := stay_run_trace (reverseAdd x) hy0 hs1
  obtain ⟨st2, hst20, hst2_lt, htr2⟩ := stay_run_trace (reverseAdd (reverseAdd x)) hy1 hs2
  have hmem := mem_nfaPaths_of_trace ssgEdges (fun i => 16 * c i + 4 * st2 i + st1 i) (fun i => digit (row (reverseAdd (reverseAdd (reverseAdd x)))) i) m (fun i hi => by
    have hi0 : i < width x := by omega
    have ⟨_, hread⟩ := hcode i hi0
    have hp0_le := digit_row_le_18 (reverseAdd x) hy0 i (by omega)
    obtain ⟨e1, he1, hso1⟩ := htr1 i (by omega)
    obtain ⟨e2, he2, hso2⟩ := htr2 i (by omega)
    have hq_lt : digit (row (reverseAdd (reverseAdd (reverseAdd x)))) i < 10 := by
      apply free i; unfold row; rw [pairs_length]; change i < width (reverseAdd (reverseAdd (reverseAdd x))); omega
    have hs1i := hst1_lt i
    have hs2i := hst2_lt i
    unfold ssgEdges
    rw [show (16 * c i + 4 * st2 i + st1 i) / 16 = c i by omega,
        show (16 * c i + 4 * st2 i + st1 i) % 16 / 4 = st2 i by omega,
        show (16 * c i + 4 * st2 i + st1 i) % 4 = st1 i by omega]
    rw [List.mem_flatMap]
    refine ⟨c (i + 1), List.mem_range.mpr (by have := hcle (i + 1) (by omega); omega), ?_⟩
    rw [ite_eq_left (by omega), show c i + swapEdge (c (i + 1)) - 2 = digit (row (reverseAdd x)) i by omega]
    rw [List.mem_flatMap]
    refine ⟨e1, List.mem_range.mpr he1, ?_⟩
    rw [hso1]
    dsimp only
    rw [List.mem_filterMap]
    refine ⟨e2, List.mem_range.mpr he2, ?_⟩
    rw [hso2]
    dsimp only
    rw [ite_eq_left hq_lt])
  rw [hc0, hst10, hst20] at hmem
  exact hmem

private theorem sssg_sound (x : Nat) (hx : 0 < x)
    (hg : width x < width (reverseAdd x))
    (hs1 : width (reverseAdd (reverseAdd x)) = width (reverseAdd x))
    (hs2 : width (reverseAdd (reverseAdd (reverseAdd x))) = width (reverseAdd (reverseAdd x)))
    (hs3 : width (reverseAdd (reverseAdd (reverseAdd (reverseAdd x)))) = width (reverseAdd (reverseAdd (reverseAdd x))))
    (free : Free (row (reverseAdd (reverseAdd (reverseAdd (reverseAdd x))))))
    (m : Nat) (hm : m < width (reverseAdd (reverseAdd (reverseAdd (reverseAdd x))))) :
    prefixList (row (reverseAdd (reverseAdd (reverseAdd (reverseAdd x))))) m ∈ nfaPaths sssgEdges 64 m := by
  have hy0 : 0 < reverseAdd x := (span x 1 hx).1
  have hy1 : 0 < reverseAdd (reverseAdd x) := (span _ 1 hy0).1
  have hy2 : 0 < reverseAdd (reverseAdd (reverseAdd x)) := (span _ 1 hy1).1
  have hw0 := width_growth_eq x hx hg
  obtain ⟨c, hc0, hcle, hcode⟩ := decimal_growth_code x hx hg
  obtain ⟨st1, hst10, hst1_lt, htr1⟩ := stay_run_trace (reverseAdd x) hy0 hs1
  obtain ⟨st2, hst20, hst2_lt, htr2⟩ := stay_run_trace (reverseAdd (reverseAdd x)) hy1 hs2
  obtain ⟨st3, hst30, hst3_lt, htr3⟩ := stay_run_trace (reverseAdd (reverseAdd (reverseAdd x))) hy2 hs3
  have hmem := mem_nfaPaths_of_trace sssgEdges (fun i => 64 * c i + 16 * st3 i + 4 * st2 i + st1 i) (fun i => digit (row (reverseAdd (reverseAdd (reverseAdd (reverseAdd x))))) i) m (fun i hi => by
    have hi0 : i < width x := by omega
    have ⟨_, hread⟩ := hcode i hi0
    have hp0_le := digit_row_le_18 (reverseAdd x) hy0 i (by omega)
    obtain ⟨e1, he1, hso1⟩ := htr1 i (by omega)
    obtain ⟨e2, he2, hso2⟩ := htr2 i (by omega)
    obtain ⟨e3, he3, hso3⟩ := htr3 i (by omega)
    have hq_lt : digit (row (reverseAdd (reverseAdd (reverseAdd (reverseAdd x))))) i < 10 := by
      apply free i; unfold row; rw [pairs_length]; change i < width (reverseAdd (reverseAdd (reverseAdd (reverseAdd x)))); omega
    have hs1i := hst1_lt i
    have hs2i := hst2_lt i
    have hs3i := hst3_lt i
    unfold sssgEdges
    rw [show (64 * c i + 16 * st3 i + 4 * st2 i + st1 i) / 64 = c i by omega,
        show (64 * c i + 16 * st3 i + 4 * st2 i + st1 i) % 64 / 16 = st3 i by omega,
        show (64 * c i + 16 * st3 i + 4 * st2 i + st1 i) % 16 / 4 = st2 i by omega,
        show (64 * c i + 16 * st3 i + 4 * st2 i + st1 i) % 4 = st1 i by omega]
    rw [List.mem_flatMap]
    refine ⟨c (i + 1), List.mem_range.mpr (by have := hcle (i + 1) (by omega); omega), ?_⟩
    rw [ite_eq_left (by omega), show c i + swapEdge (c (i + 1)) - 2 = digit (row (reverseAdd x)) i by omega]
    rw [List.mem_flatMap]
    refine ⟨e1, List.mem_range.mpr he1, ?_⟩
    rw [hso1]
    dsimp only
    rw [List.mem_flatMap]
    refine ⟨e2, List.mem_range.mpr he2, ?_⟩
    rw [hso2]
    dsimp only
    rw [List.mem_filterMap]
    refine ⟨e3, List.mem_range.mpr he3, ?_⟩
    rw [hso3]
    dsimp only
    rw [ite_eq_left hq_lt])
  rw [hc0, hst10, hst20, hst30] at hmem
  exact hmem

/-! ## Complete Depth-≥ 4 Cover & `196` Specialization -/

/-- Explicit finite covering list for ALL length-`m` prefixes of ALL depth-≥ 4 carry-free rows. -/
def depth4Cover (m : Nat) : List (List Nat) :=
  nfaPaths gEdges 0 m ++ nfaPaths sgEdges 4 m ++ nfaPaths ssgEdges 16 m ++ nfaPaths sssgEdges 64 m

/-- **Universal Depth-≥ 4 Soundness**:
    For EVERY `n > 0` and EVERY depth `d ≥ 4`, if `decimalOrbit n d` is carry-free (`Free`),
    then EVERY prefix of length `m < width (decimalOrbit n d)` (in particular the entire
    half-row `m = width / 2`) belongs to `depth4Cover m`. -/
theorem decimal_depth4_F_in_cover (n d : Nat) (hn : 0 < n) (hd : 4 ≤ d)
    (free : Free (row (decimalOrbit n d))) (m : Nat) (hm : m < width (decimalOrbit n d)) :
    prefixList (row (decimalOrbit n d)) m ∈ depth4Cover m := by
  have hlate := decimal_late_growth n d hn hd free
  have hd4 : d - 4 + 4 = d := by omega
  let x0 := decimalOrbit n (d - 4)
  have hx0 : 0 < x0 := (span n (d - 4) hn).1
  have hx1 : 0 < reverseAdd x0 := (span x0 1 hx0).1
  have hx2 : 0 < reverseAdd (reverseAdd x0) := (span _ 1 hx1).1
  have hx3 : 0 < reverseAdd (reverseAdd (reverseAdd x0)) := (span _ 1 hx2).1
  have e1 : decimalOrbit n (d - 4 + 1) = reverseAdd x0 := rfl
  have e2 : decimalOrbit n (d - 4 + 2) = reverseAdd (reverseAdd x0) := rfl
  have e3 : decimalOrbit n (d - 4 + 3) = reverseAdd (reverseAdd (reverseAdd x0)) := rfl
  have e4 : decimalOrbit n d = reverseAdd (reverseAdd (reverseAdd (reverseAdd x0))) := by
    rw [← hd4]; rfl
  rw [e4] at free hm ⊢
  unfold depth4Cover
  rcases width_step_dichotomy _ hx3 with hs3 | hg3
  · rcases width_step_dichotomy _ hx2 with hs2 | hg2
    · rcases width_step_dichotomy _ hx1 with hs1 | hg1
      · rcases width_step_dichotomy _ hx0 with hs0 | hg0
        · exfalso
          obtain ⟨i, hi1, hi2, hgi⟩ := hlate
          have hcases : i = d - 4 ∨ i = d - 4 + 1 ∨ i = d - 4 + 2 ∨ i = d - 4 + 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · rw [e1] at hgi; change width x0 < width (reverseAdd x0) at hgi; omega
          · rw [e1, show d - 4 + 1 + 1 = d - 4 + 2 by omega, e2] at hgi; omega
          · rw [e2, show d - 4 + 2 + 1 = d - 4 + 3 by omega, e3] at hgi; omega
          · rw [e3, show d - 4 + 3 + 1 = d by omega, e4] at hgi; omega
        · have h := sssg_sound x0 hx0 hg0 hs1 hs2 hs3 free m hm
          simp [h]
      · have h := ssg_sound (reverseAdd x0) hx1 hg1 hs2 hs3 free m hm
        simp [h]
    · have h := sg_sound (reverseAdd (reverseAdd x0)) hx2 hg2 hs3 free m hm
      simp [h]
  · have h := g_sound (reverseAdd (reverseAdd (reverseAdd x0))) hx3 hg3 free m hm
    simp [h]

/-- **Exact Depth-≥ 4 Exponential Cardinality Bound (`6691 / 1000 ≈ 6.691` vs `10`)**:
    `1000 ^ m * (depth4Cover m).length ≤ {cTot} * 6691 ^ m` for ALL `m : Nat`. -/
theorem decimal_depth4_F_cover_card (m : Nat) :
    1000 ^ m * (depth4Cover m).length ≤ {cTot} * 6691 ^ m := by
  have hG := nfa_bound_from_all 10 6691 1000 gEdges wG g_closed g_h0 g_step m 0 (by decide)
  have hSG := nfa_bound_from_all 48 6691 1000 sgEdges wSG sg_closed sg_h0 sg_step m 4 (by decide)
  have hSSG := nfa_bound_from_all 192 6691 1000 ssgEdges wSSG ssg_closed ssg_h0 ssg_step m 16 (by decide)
  have hSSSG := nfa_bound_from_all 768 6691 1000 sssgEdges wSSSG sssg_closed sssg_h0 sssg_step m 64 (by decide)
  change 1000 ^ m * (nfaPaths gEdges 0 m).length ≤ {cG} * 6691 ^ m at hG
  change 1000 ^ m * (nfaPaths sgEdges 4 m).length ≤ {cSG} * 6691 ^ m at hSG
  change 1000 ^ m * (nfaPaths ssgEdges 16 m).length ≤ {cSSG} * 6691 ^ m at hSSG
  change 1000 ^ m * (nfaPaths sssgEdges 64 m).length ≤ {cSSSG} * 6691 ^ m at hSSSG
  unfold depth4Cover
  simp only [List.length_append, Nat.mul_add]
  omega

/-- **196 Specialization**:
    Any palindrome hit of `196` (`0 < k`, `IsPalindrome 10 (decimalOrbit 196 k)`) produces a
    first carry-free time `t ≥ 2115` with `width ≥ 882` whose every prefix of length `m < width`
    (in particular its full half-row `m = width / 2 ≥ 441`) lies in `depth4Cover m`, which has
    at most `{cTot} * (6691 / 1000)^m` entries out of `10^m`. -/
theorem decimal_196_hit_in_depth4Cover (k : Nat) (hk : 0 < k)
    (pal : IsPalindrome 10 (decimalOrbit 196 k)) :
    ∃ t, First 196 t ∧ 2115 ≤ t ∧ 882 ≤ width (decimalOrbit 196 t) ∧
      ∀ m < width (decimalOrbit 196 t),
        prefixList (row (decimalOrbit 196 t)) m ∈ depth4Cover m := by
  obtain ⟨t, ht⟩ := first_of_hit k hk pal
  obtain ⟨hage, hlo, hhi, _⟩ := decimal_first_depth t ht
  have hw : 882 ≤ width (decimalOrbit 196 t) := by omega
  refine ⟨t, ht, hage, hw, fun m hm => ?_⟩
  exact decimal_depth4_F_in_cover 196 t (by decide) (by omega) ht.1 m hm

end Depth4Entropy
end Continuum

#print axioms Continuum.Depth4Entropy.nfa_perron_bound
#print axioms Continuum.Depth4Entropy.decimal_depth4_F_in_cover
#print axioms Continuum.Depth4Entropy.decimal_depth4_F_cover_card
#print axioms Continuum.Depth4Entropy.decimal_196_hit_in_depth4Cover
'''
    out_path = root / "lean" / "Depth4EntropyBound.lean"
    out_path.write_text(lean_code, encoding="utf-8")
    print(f"Wrote {out_path} ({len(lean_code)} bytes).")


if __name__ == "__main__":
    main()
