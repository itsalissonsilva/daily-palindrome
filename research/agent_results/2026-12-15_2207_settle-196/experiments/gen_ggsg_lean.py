"""Generate `lean/GGSGExclusion.lean` from `evidence/ggsg_universal_cert.json`."""

from __future__ import annotations

import json
from pathlib import Path


def main() -> None:
    run_dir = Path(__file__).resolve().parent.parent
    cert = json.loads((run_dir / "evidence" / "ggsg_universal_cert.json").read_text(encoding="utf-8"))
    pool = cert["pool"]
    assert len(pool) == 52

    # Format pool nicely as Lean List (Frame × Frame × Frame × Frame)
    pool_lines = []
    for st in pool:
        f0, f1, f2, f3 = [tuple(x) for x in st]
        pool_lines.append(f"  ({f0}, {f1}, {f2}, {f3})")
    pool_str = "[\n" + ",\n".join(pool_lines) + "\n]"

    lean_code = f'''import Continuum.SharedHistory

/-!
# Universal Exact-Center Exclusion of the `GGSG` Schedule for ALL Carry-Free Rows `F`

We prove unconditionally (without requiring `First`, for EVERY positive integer `n` of ANY width
and ANY parity) that if the four consecutive reverse-add steps
  `n = x_0 -G-> x_1 -S-> x_2 -G-> x_3 -G-> x_4 = decimalOrbit n 4`
have growth schedule `(G, S, G, G)` (oldest to newest; `"GGSG"` newest-first), then
`¬ Free (row (decimalOrbit n 4))`.

Proof structure:
  1. A closed 52-state invariant pool `pool` of 4-frame stacks `(f0, f1, f2, f3)` covers all
     columns `1 ≤ k ≤ width n` whenever `Free (row x_4)` holds (checked by `decide +kernel`).
  2. Every state in `pool` has Layer 1 frozen at `(0, 1, 0)` (in particular `f1.1 ≠ f1.2.1`),
     which immediately rules out even-width `x_4 = 2*m` at column `k = m - 1` (since `x_2` has
     even width `2*(m - 1)`).
  3. For odd-width `x_4 = 2*m + 1`, at column `k = m - 1` (`x_0` has even width `2*(m - 1)`),
     the exact center equations across all four layers fail for all 52 states in `pool`
     (checked by `decide +kernel`).
-/

namespace Continuum
open RA EnergySearch FoldInverse Strip

namespace GGSGExclusion

abbrev Stack4 := Frame × Frame × Frame × Frame

def initStack : Stack4 := (start 1, start 1, start 0, start 1)

def advance4 (i q : Nat) (s : Stack4) : List Stack4 :=
  (Strip.next i q s.1).flatMap fun a =>
    (Strip.next i a.1 s.2.1).flatMap fun b =>
      (Strip.next i b.1 s.2.2.1).flatMap fun c =>
        (Strip.next i c.1 s.2.2.2).map fun d => (a.2, b.2, c.2, d.2)

def pool : List Stack4 := {pool_str}

def oddCanClose (s : Stack4) : Bool :=
  let (f0, f1, f2, f3) := s
  let (a0, b0, h0) := f0
  let (a1, b1, h1) := f1
  let (a2, b2, _) := f2
  let (a3, b3, h3) := f3
  if a3 != b3 then false
  else
    let p1 := 2 * h3
    if (p1 + a2) / 10 != b2 then false
    else
      let d2 := (p1 + a2) % 10
      let p2 := 2 * d2
      if (p2 + a1) / 10 != b1 then false
      else
        let d1 := (p2 + a1) % 10
        let u0 := d1 + h1
        let f0' := (u0 + a0) / 10
        let l0 := (u0 + a0) % 10
        [0, 1].any fun e0 =>
          decide ((u0 + e0) / 10 = b0 ∧ l0 + h0 < 10 ∧ f0' = e0 ∧ 2 * ((u0 + e0) % 10) < 10)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
theorem pool_start :
    (List.range 10).all (fun q => (advance4 0 q initStack).all (fun t => pool.contains t)) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem pool_closed :
    pool.all (fun s =>
      (List.range 10).all (fun q =>
        (advance4 1 q s).all (fun t => pool.contains t))) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem pool_even_blocked :
    pool.all (fun s => decide (s.2.1.1 ≠ s.2.1.2.1)) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem pool_odd_blocked :
    pool.all (fun s => !oddCanClose s) = true := by
  decide +kernel

private theorem relax_advance4 (i q : Nat) (s t : Stack4) (hi : 0 < i)
    (h : t ∈ advance4 i q s) : t ∈ advance4 1 q s := by
  simp only [advance4, List.mem_flatMap, List.mem_map] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
  have eq1 : Strip.next i q s.1 = Strip.next 1 q s.1 := by
    unfold Strip.next
    have hi0 : (i = 0) = False := by simp; omega
    simp [hi0]
  have eq2 : Strip.next i a.1 s.2.1 = Strip.next 1 a.1 s.2.1 := by
    unfold Strip.next
    have hi0 : (i = 0) = False := by simp; omega
    simp [hi0]
  have eq3 : Strip.next i b.1 s.2.2.1 = Strip.next 1 b.1 s.2.2.1 := by
    unfold Strip.next
    have hi0 : (i = 0) = False := by simp; omega
    simp [hi0]
  have eq4 : Strip.next i c.1 s.2.2.2 = Strip.next 1 c.1 s.2.2.2 := by
    unfold Strip.next
    have hi0 : (i = 0) = False := by simp; omega
    simp [hi0]
  rw [eq1] at ha; rw [eq2] at hb; rw [eq3] at hc; rw [eq4] at hd
  exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩

/-- Universal exact-center exclusion of the `GGSG` schedule (newest-first) for ALL of `F`,
    across ALL positive integers `n` of ANY width and ANY parity! -/
theorem decimal_ggsg_empty_F (n : Nat) (pos : 0 < n)
    (g3 : width (decimalOrbit n 1) = width n + 1)
    (g2 : width (decimalOrbit n 2) = width (decimalOrbit n 1))
    (g1 : width (decimalOrbit n 3) = width (decimalOrbit n 2) + 1)
    (g0 : width (decimalOrbit n 4) = width (decimalOrbit n 3) + 1)
    (free : Free (row (decimalOrbit n 4))) : False := by
  have p1 : 0 < decimalOrbit n 1 := (span n 1 pos).1
  have p2 : 0 < decimalOrbit n 2 := (span n 2 pos).1
  have p3 : 0 < decimalOrbit n 3 := (span n 3 pos).1
  obtain ⟨⟨r3⟩, gr3, sr3, h3⟩ := real_run n pos
  obtain ⟨⟨r2⟩, gr2, sr2, h2⟩ := real_run (decimalOrbit n 1) p1
  obtain ⟨⟨r1⟩, gr1, sr1, h1⟩ := real_run (decimalOrbit n 2) p2
  obtain ⟨⟨r0⟩, gr0, sr0, h0⟩ := real_run (decimalOrbit n 3) p3
  have w0 : width n = (pairs (digits 10 n)).length := (pairs_length _).symm
  have w1 : width (decimalOrbit n 1) = (pairs (digits 10 (decimalOrbit n 1))).length := (pairs_length _).symm
  have w2 : width (decimalOrbit n 2) = (pairs (digits 10 (decimalOrbit n 2))).length := (pairs_length _).symm
  have w3 : width (decimalOrbit n 3) = (pairs (digits 10 (decimalOrbit n 3))).length := (pairs_length _).symm
  have w4 : width (decimalOrbit n 4) = (pairs (digits 10 (decimalOrbit n 4))).length := (pairs_length _).symm
  have sz3 := r3.size; have sz2 := r2.size; have sz1 := r1.size; have sz0 := r0.size
  have c3 : r3.c (pairs (digits 10 n)).length = 1 := by
    change width (reverseAdd n) = _ at g3; unfold width at g3; omega
  have c2 : r2.c (pairs (digits 10 (decimalOrbit n 1))).length = 0 := by
    change width (reverseAdd (decimalOrbit n 1)) = _ at g2; unfold width at g2; omega
  have c1 : r1.c (pairs (digits 10 (decimalOrbit n 2))).length = 1 := by
    change width (reverseAdd (decimalOrbit n 2)) = _ at g1; unfold width at g1; omega
  have c0 : r0.c (pairs (digits 10 (decimalOrbit n 3))).length = 1 := by
    change width (reverseAdd (decimalOrbit n 3)) = _ at g0; unfold width at g0; omega
  -- Column invariant: for every 1 ≤ k ≤ width n, the 4-frame stack lies in `pool`.
  have stack_in_pool : ∀ k, 1 ≤ k → k ≤ width n →
      (frame r0 k, frame r1 k, frame r2 k, frame r3 k) ∈ pool := by
    intro k hk hle
    induction k with
    | zero => omega
    | succ i ih =>
      have lt0 : i < (pairs (digits 10 n)).length := by omega
      have lt1 : i < (pairs (digits 10 (decimalOrbit n 1))).length := by omega
      have lt2 : i < (pairs (digits 10 (decimalOrbit n 2))).length := by omega
      have lt3 : i < (pairs (digits 10 (decimalOrbit n 3))).length := by omega
      have lt4 : i < (row (decimalOrbit n 4)).length := by unfold row; omega
      have qlt : digit (row (decimalOrbit n 4)) i < 10 := free i lt4
      have step_mem : (frame r0 (i+1), frame r1 (i+1), frame r2 (i+1), frame r3 (i+1)) ∈
          advance4 i (digit (row (decimalOrbit n 4)) i) (frame r0 i, frame r1 i, frame r2 i, frame r3 i) := by
        simp only [advance4, List.mem_flatMap, List.mem_map]
        refine ⟨(digit (pairs (digits 10 (decimalOrbit n 3))) i, frame r0 (i+1)),
          live r0 gr0 sr0 i lt3,
          (digit (pairs (digits 10 (decimalOrbit n 2))) i, frame r1 (i+1)),
          live r1 gr1 sr1 i lt2,
          (digit (pairs (digits 10 (decimalOrbit n 1))) i, frame r2 (i+1)),
          live r2 gr2 sr2 i lt1,
          (digit (pairs (digits 10 n)) i, frame r3 (i+1)),
          live r3 gr3 sr3 i lt0, rfl⟩
      by_cases iz : i = 0
      · subst iz
        rw [entry r0, entry r1, entry r2, entry r3, c0, c1, c2, c3] at step_mem
        have hok := List.all_eq_true.mp pool_start (digit (row (decimalOrbit n 4)) 0)
          (List.mem_range.mpr qlt)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hok _ step_mem)
      · have prev := ih (by omega) (by omega)
        have step1 := relax_advance4 i _ _ _ (by omega) step_mem
        have hok1 := List.all_eq_true.mp pool_closed _ prev
        have hok2 := List.all_eq_true.mp hok1 (digit (row (decimalOrbit n 4)) i) (List.mem_range.mpr qlt)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hok2 _ step1)
  -- Split by parity of width (decimalOrbit n 4)!
  have w0_pos : 1 ≤ width n := by omega
  by_cases par : width (decimalOrbit n 4) % 2 = 0
  · -- EVEN width x_4 = 2*m, m ≥ 2 => width x_2 = 2*(m - 1), k = m - 1 satisfies 1 ≤ k ≤ width n!
    let m := width (decimalOrbit n 4) / 2
    have hm : 2 ≤ m := by omega
    have mem := stack_in_pool (m - 1) (by omega) (by omega)
    have blk := of_decide_eq_true (List.all_eq_true.mp pool_even_blocked _ mem)
    dsimp only [frame] at blk
    have eq_idx : (pairs (digits 10 (decimalOrbit n 2))).length - (m - 1) = m - 1 := by omega
    rw [eq_idx] at blk
    exact blk rfl
  · -- ODD width x_4 = 2*m + 1, width n = 2*m - 2 (even, ≥ 2) => m ≥ 2, k = m - 1 satisfies 1 ≤ k ≤ width n!
    let m := width (decimalOrbit n 4) / 2
    have hm : 2 ≤ m := by omega
    have mem := stack_in_pool (m - 1) (by omega) (by omega)
    have blk := Bool.not_eq_true'.mp (List.all_eq_true.mp pool_odd_blocked _ mem)
    -- Show oddCanClose (frame r0 (m-1), frame r1 (m-1), frame r2 (m-1), frame r3 (m-1)) = true!
    have close_true : oddCanClose (frame r0 (m - 1), frame r1 (m - 1), frame r2 (m - 1), frame r3 (m - 1)) = true := by
      -- Layer 3: x_0 has even width 2*(m-1), so r3.c (m-1) = r3.c (2*(m-1)-(m-1)) and center of x_1 is 2*h3!
      have len3 : (pairs (digits 10 n)).length = 2 * (m - 1) := by omega
      have len2 : (pairs (digits 10 (decimalOrbit n 1))).length = 2 * m - 1 := by omega
      have len1 : (pairs (digits 10 (decimalOrbit n 2))).length = 2 * m - 1 := by omega
      have len0 : (pairs (digits 10 (decimalOrbit n 3))).length = 2 * m := by omega
      have len4 : (digits 10 (decimalOrbit n 4)).length = 2 * m + 1 := by unfold width at *; omega
      have f3_eq : (frame r3 (m - 1)).1 = (frame r3 (m - 1)).2.1 := by
        simp only [frame]; rw [show (pairs (digits 10 n)).length - (m - 1) = m - 1 by omega]
      have h3_def : (frame r3 (m - 1)).2.2 = digit (digits 10 (decimalOrbit n 1)) (m - 1) := by
        simp only [frame, c3, ite_false, show (pairs (digits 10 n)).length - (m - 1) = m - 1 by omega]
        rfl
      have p1_eq : digit (pairs (digits 10 (decimalOrbit n 1))) (m - 1) = 2 * (frame r3 (m - 1)).2.2 := by
        rw [pair_at _ (m - 1) (by omega), h3_def,
            show (digits 10 (decimalOrbit n 1)).length - 1 - (m - 1) = m - 1 by omega]
        omega
      -- Layer 2: x_1 -> x_2 (stay, width 2m-1) at center m-1
      have col2 := r2.col (m - 1) (by omega)
      have val2 := (r2.valid (m - 1) (by omega)).1
      have b2_eq : (frame r2 (m - 1)).2.1 = r2.c m := by
        simp only [frame, show (pairs (digits 10 (decimalOrbit n 1))).length - (m - 1) = m by omega]
      have a2_eq : (frame r2 (m - 1)).1 = r2.c (m - 1) := rfl
      have div2 : (2 * (frame r3 (m - 1)).2.2 + (frame r2 (m - 1)).1) / 10 = (frame r2 (m - 1)).2.1 := by
        rw [← p1_eq, a2_eq, b2_eq, show (m - 1) + 1 = m by omega] at col2 ⊢
        omega
      have mod2 : (2 * (frame r3 (m - 1)).2.2 + (frame r2 (m - 1)).1) % 10 =
          digit (digits 10 (decimalOrbit n 2)) (m - 1) := by
        rw [← p1_eq, a2_eq, show (m - 1) + 1 = m by omega] at col2 ⊢
        omega
      have p2_eq : digit (pairs (digits 10 (decimalOrbit n 2))) (m - 1) =
          2 * ((2 * (frame r3 (m - 1)).2.2 + (frame r2 (m - 1)).1) % 10) := by
        rw [mod2, pair_at _ (m - 1) (by omega),
            show (digits 10 (decimalOrbit n 2)).length - 1 - (m - 1) = m - 1 by omega]
        omega
      -- Layer 1: x_2 -> x_3 (growth, width 2m-1 -> 2m) at center m-1
      have col1 := r1.col (m - 1) (by omega)
      have val1 := (r1.valid (m - 1) (by omega)).1
      have b1_eq : (frame r1 (m - 1)).2.1 = r1.c m := by
        simp only [frame, show (pairs (digits 10 (decimalOrbit n 2))).length - (m - 1) = m by omega]
      have a1_eq : (frame r1 (m - 1)).1 = r1.c (m - 1) := rfl
      have h1_def : (frame r1 (m - 1)).2.2 = digit (digits 10 (decimalOrbit n 3)) m := by
        simp only [frame, c1, ite_false, show (pairs (digits 10 (decimalOrbit n 2))).length - (m - 1) = m by omega]
        rfl
      have div1 : (digit (pairs (digits 10 (decimalOrbit n 2))) (m - 1) + (frame r1 (m - 1)).1) / 10 =
          (frame r1 (m - 1)).2.1 := by
        rw [a1_eq, b1_eq, show (m - 1) + 1 = m by omega] at col1 ⊢
        omega
      have mod1 : (digit (pairs (digits 10 (decimalOrbit n 2))) (m - 1) + (frame r1 (m - 1)).1) % 10 =
          digit (digits 10 (decimalOrbit n 3)) (m - 1) := by
        rw [a1_eq, show (m - 1) + 1 = m by omega] at col1 ⊢
        omega
      have u0_eq : digit (pairs (digits 10 (decimalOrbit n 3))) (m - 1) =
          ((digit (pairs (digits 10 (decimalOrbit n 2))) (m - 1) + (frame r1 (m - 1)).1) % 10) + (frame r1 (m - 1)).2.2 := by
        rw [mod1, h1_def, pair_at _ (m - 1) (by omega),
            show (digits 10 (decimalOrbit n 3)).length - 1 - (m - 1) = m by omega]
      -- Layer 0: x_3 -> x_4 (growth, width 2m -> 2m+1) at pair m-1 and center m!
      have col0_lo := r0.col (m - 1) (by omega)
      have col0_hi := r0.col m (by omega)
      have sym0 := sr0 (m - 1) (by omega)
      rw [show (pairs (digits 10 (decimalOrbit n 3))).length - 1 - (m - 1) = m by omega] at sym0
      have val0_lo := (r0.valid (m - 1) (by omega)).1
      have val0_hi := (r0.valid m (by omega)).1
      have a0_eq : (frame r0 (m - 1)).1 = r0.c (m - 1) := rfl
      have b0_eq : (frame r0 (m - 1)).2.1 = r0.c (m + 1) := by
        simp only [frame, show (pairs (digits 10 (decimalOrbit n 3))).length - (m - 1) = m + 1 by omega]
      have h0_def : (frame r0 (m - 1)).2.2 = digit (digits 10 (decimalOrbit n 4)) (m + 1) := by
        simp only [frame, c0, ite_false, show (pairs (digits 10 (decimalOrbit n 3))).length - (m - 1) = m + 1 by omega]
        rfl
      have q4_pair : digit (row (decimalOrbit n 4)) (m - 1) =
          digit (digits 10 (decimalOrbit n 4)) (m - 1) + digit (digits 10 (decimalOrbit n 4)) (m + 1) := by
        unfold row
        rw [pair_at _ (m - 1) (by omega), show (digits 10 (decimalOrbit n 4)).length - 1 - (m - 1) = m + 1 by omega]
      have q4_ctr : digit (row (decimalOrbit n 4)) m = 2 * digit (digits 10 (decimalOrbit n 4)) m := by
        unfold row
        rw [pair_at _ m (by omega), show (digits 10 (decimalOrbit n 4)).length - 1 - m = m by omega]
        omega
      have fq_pair : digit (row (decimalOrbit n 4)) (m - 1) < 10 := free (m - 1) (by unfold row; omega)
      have fq_ctr : digit (row (decimalOrbit n 4)) m < 10 := free m (by unfold row; omega)
      have bit_m : r0.c m ∈ [0, 1] := by have := r0.bit m; simp; omega
      -- Now evaluate oddCanClose directly!
      unfold oddCanClose
      simp only [bne_iff_ne, ne_eq, f3_eq, not_true_eq_false, ↓reduceIte, div2]
      rw [← p2_eq]
      simp only [div1, not_true_eq_false, ↓reduceIte]
      rw [← u0_eq]
      refine List.any_eq_true.mpr ⟨r0.c m, bit_m, decide_eq_true ?_⟩
      rw [a0_eq, b0_eq, h0_def, show (m - 1) + 1 = m by omega] at col0_lo ⊢
      rw [← sym0] at col0_hi
      refine ⟨by omega, by omega, by omega, by omega⟩
    rw [close_true] at blk
    contradiction

end GGSGExclusion
end Continuum

#print axioms Continuum.GGSGExclusion.decimal_ggsg_empty_F
'''
    out_path = run_dir / "lean" / "GGSGExclusion.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_code, encoding="utf-8")
    print(f"Wrote {out_path} ({len(lean_code.splitlines())} lines).", flush=True)


if __name__ == "__main__":
    main()
