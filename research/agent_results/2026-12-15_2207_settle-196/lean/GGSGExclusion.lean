import Continuum.SharedHistory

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

def pool : List Stack4 := [
  ((1, 0, 0), (0, 1, 0), (0, 1, 10), (1, 0, 3)),
  ((1, 0, 0), (0, 1, 0), (0, 1, 10), (1, 1, 4)),
  ((1, 0, 9), (0, 1, 0), (0, 0, 10), (0, 0, 0)),
  ((1, 0, 9), (0, 1, 0), (0, 0, 10), (0, 1, 1)),
  ((1, 0, 9), (0, 1, 0), (0, 0, 10), (1, 0, 9)),
  ((1, 0, 9), (0, 1, 0), (0, 0, 10), (1, 1, 0)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (0, 0, 4)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (0, 0, 5)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (0, 1, 5)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (0, 1, 6)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (1, 0, 3)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (1, 0, 4)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (1, 1, 4)),
  ((1, 0, 9), (0, 1, 0), (0, 1, 10), (1, 1, 5)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (0, 0, 4)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (0, 0, 5)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (0, 1, 5)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (0, 1, 6)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (1, 0, 3)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (1, 0, 4)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (1, 1, 4)),
  ((1, 0, 9), (0, 1, 0), (1, 0, 10), (1, 1, 5)),
  ((1, 0, 9), (0, 1, 0), (1, 1, 10), (0, 0, 9)),
  ((1, 0, 9), (0, 1, 0), (1, 1, 10), (0, 1, 0)),
  ((1, 0, 9), (0, 1, 0), (1, 1, 10), (1, 0, 8)),
  ((1, 0, 9), (0, 1, 0), (1, 1, 10), (1, 1, 9)),
  ((1, 1, 0), (0, 1, 0), (0, 0, 10), (0, 0, 0)),
  ((1, 1, 0), (0, 1, 0), (0, 0, 10), (0, 1, 1)),
  ((1, 1, 0), (0, 1, 0), (0, 0, 10), (1, 0, 9)),
  ((1, 1, 0), (0, 1, 0), (0, 0, 10), (1, 1, 0)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (0, 0, 4)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (0, 0, 5)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (0, 1, 5)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (0, 1, 6)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (1, 0, 3)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (1, 0, 4)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (1, 1, 4)),
  ((1, 1, 0), (0, 1, 0), (0, 1, 10), (1, 1, 5)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (0, 0, 4)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (0, 0, 5)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (0, 1, 5)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (0, 1, 6)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (1, 0, 3)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (1, 0, 4)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (1, 1, 4)),
  ((1, 1, 0), (0, 1, 0), (1, 0, 10), (1, 1, 5)),
  ((1, 1, 0), (0, 1, 0), (1, 1, 10), (0, 0, 9)),
  ((1, 1, 0), (0, 1, 0), (1, 1, 10), (0, 1, 0)),
  ((1, 1, 0), (0, 1, 0), (1, 1, 10), (1, 0, 8)),
  ((1, 1, 0), (0, 1, 0), (1, 1, 10), (1, 1, 9)),
  ((1, 1, 1), (0, 1, 0), (0, 1, 10), (1, 0, 3)),
  ((1, 1, 1), (0, 1, 0), (0, 1, 10), (1, 1, 4))
]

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

set_option maxHeartbeats 800000 in
private theorem decimal_ggsg_empty_F_aux (x0 x1 x2 x3 x4 : Nat)
    (pos0 : 0 < x0) (pos1 : 0 < x1) (pos2 : 0 < x2) (pos3 : 0 < x3)
    (e1 : x1 = reverseAdd x0) (e2 : x2 = reverseAdd x1)
    (e3 : x3 = reverseAdd x2) (e4 : x4 = reverseAdd x3)
    (g3 : width x1 = width x0 + 1)
    (g2 : width x2 = width x1)
    (g1 : width x3 = width x2 + 1)
    (g0 : width x4 = width x3 + 1)
    (free : Free (row x4)) : False := by
  obtain ⟨⟨r3⟩, gr3, sr3, h3⟩ := real_run x0 pos0
  obtain ⟨⟨r2⟩, gr2, sr2, h2⟩ := real_run x1 pos1
  obtain ⟨⟨r1⟩, gr1, sr1, h1⟩ := real_run x2 pos2
  obtain ⟨⟨r0⟩, gr0, sr0, h0⟩ := real_run x3 pos3
  have w0 : width x0 = (pairs (digits 10 x0)).length := (pairs_length _).symm
  have w1 : width x1 = (pairs (digits 10 x1)).length := (pairs_length _).symm
  have w2 : width x2 = (pairs (digits 10 x2)).length := (pairs_length _).symm
  have w3 : width x3 = (pairs (digits 10 x3)).length := (pairs_length _).symm
  have w4 : width x4 = (pairs (digits 10 x4)).length := (pairs_length _).symm
  have sz3 : width x1 = (pairs (digits 10 x0)).length + r3.c (pairs (digits 10 x0)).length := by
    rw [e1]; exact r3.size
  have sz2 : width x2 = (pairs (digits 10 x1)).length + r2.c (pairs (digits 10 x1)).length := by
    rw [e2]; exact r2.size
  have sz1 : width x3 = (pairs (digits 10 x2)).length + r1.c (pairs (digits 10 x2)).length := by
    rw [e3]; exact r1.size
  have sz0 : width x4 = (pairs (digits 10 x3)).length + r0.c (pairs (digits 10 x3)).length := by
    rw [e4]; exact r0.size
  have c3 : r3.c (pairs (digits 10 x0)).length = 1 := by omega
  have c2 : r2.c (pairs (digits 10 x1)).length = 0 := by omega
  have c1 : r1.c (pairs (digits 10 x2)).length = 1 := by omega
  have c0 : r0.c (pairs (digits 10 x3)).length = 1 := by omega
  -- Column invariant: for every 1 ≤ k ≤ width x0, the 4-frame stack lies in `pool`.
  have stack_in_pool : ∀ k, 1 ≤ k → k ≤ width x0 →
      (frame r0 k, frame r1 k, frame r2 k, frame r3 k) ∈ pool := by
    intro k hk hle
    induction k with
    | zero => omega
    | succ i ih =>
      have lt0 : i < (pairs (digits 10 x0)).length := by omega
      have lt1 : i < (pairs (digits 10 x1)).length := by omega
      have lt2 : i < (pairs (digits 10 x2)).length := by omega
      have lt3 : i < (pairs (digits 10 x3)).length := by omega
      have lt4 : i < (row x4).length := by unfold row; omega
      have qlt : digit (row x4) i < 10 := free i lt4
      have step_mem : (frame r0 (i+1), frame r1 (i+1), frame r2 (i+1), frame r3 (i+1)) ∈
          advance4 i (digit (row x4) i) (frame r0 i, frame r1 i, frame r2 i, frame r3 i) := by
        simp only [advance4, List.mem_flatMap, List.mem_map]
        have l0 := live r0 gr0 sr0 i lt3
        have l1 := live r1 gr1 sr1 i lt2
        have l2 := live r2 gr2 sr2 i lt1
        have l3 := live r3 gr3 sr3 i lt0
        have eq_q4 : digit (pairs (digits 10 (reverseAdd x3))) i = digit (row x4) i := by rw [← e4]; rfl
        have eq_q3 : digit (pairs (digits 10 (reverseAdd x2))) i = digit (pairs (digits 10 x3)) i := by rw [← e3]
        have eq_q2 : digit (pairs (digits 10 (reverseAdd x1))) i = digit (pairs (digits 10 x2)) i := by rw [← e2]
        have eq_q1 : digit (pairs (digits 10 (reverseAdd x0))) i = digit (pairs (digits 10 x1)) i := by rw [← e1]
        rw [eq_q4] at l0; rw [eq_q3] at l1; rw [eq_q2] at l2; rw [eq_q1] at l3
        exact ⟨_, l0, _, l1, _, l2, _, l3, rfl⟩
      by_cases iz : i = 0
      · subst iz
        rw [entry r0, entry r1, entry r2, entry r3, c0, c1, c2, c3] at step_mem
        have hok := List.all_eq_true.mp pool_start (digit (row x4) 0) (List.mem_range.mpr qlt)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hok _ step_mem)
      · have prev := ih (by omega) (by omega)
        have step1 := relax_advance4 i _ _ _ (by omega) step_mem
        have hok1 := List.all_eq_true.mp pool_closed _ prev
        have hok2 := List.all_eq_true.mp hok1 (digit (row x4) i) (List.mem_range.mpr qlt)
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hok2 _ step1)
  -- Split by parity of width x4!
  have w0_pos : 1 ≤ width x0 := by omega
  by_cases par : width x4 % 2 = 0
  · let m := width x4 / 2
    have hm : 2 ≤ m := by omega
    have mem := stack_in_pool (m - 1) (by omega) (by omega)
    have blk := of_decide_eq_true (List.all_eq_true.mp pool_even_blocked _ mem)
    dsimp only [frame] at blk
    have eq_idx : (pairs (digits 10 x2)).length - (m - 1) = m - 1 := by omega
    rw [eq_idx] at blk
    exact blk rfl
  · let m := width x4 / 2
    have hm : 2 ≤ m := by omega
    have mem := stack_in_pool (m - 1) (by omega) (by omega)
    have blk : oddCanClose (frame r0 (m - 1), frame r1 (m - 1), frame r2 (m - 1), frame r3 (m - 1)) = false := by
      have hblk := List.all_eq_true.mp pool_odd_blocked _ mem
      simpa using hblk
    have close_true : oddCanClose (frame r0 (m - 1), frame r1 (m - 1), frame r2 (m - 1), frame r3 (m - 1)) = true := by
      have len3 : (pairs (digits 10 x0)).length = 2 * (m - 1) := by omega
      have len2 : (pairs (digits 10 x1)).length = 2 * m - 1 := by omega
      have len1 : (pairs (digits 10 x2)).length = 2 * m - 1 := by omega
      have len0 : (pairs (digits 10 x3)).length = 2 * m := by omega
      have len4 : (digits 10 x4).length = 2 * m + 1 := by unfold width at *; omega
      have d1_len : (digits 10 x1).length = 2 * m - 1 := by unfold width at *; omega
      have d2_len : (digits 10 x2).length = 2 * m - 1 := by unfold width at *; omega
      have d3_len : (digits 10 x3).length = 2 * m := by unfold width at *; omega
      have d2_rlen : (digits 10 (reverseAdd x1)).length = 2 * m - 1 := by rw [← e2]; exact d2_len
      have d3_rlen : (digits 10 (reverseAdd x2)).length = 2 * m := by rw [← e3]; exact d3_len
      have d4_rlen : (digits 10 (reverseAdd x3)).length = 2 * m + 1 := by rw [← e4]; exact len4
      have f3_eq : (frame r3 (m - 1)).1 = (frame r3 (m - 1)).2.1 := by
        simp only [frame]; rw [show (pairs (digits 10 x0)).length - (m - 1) = m - 1 by omega]
      have h3_def : (frame r3 (m - 1)).2.2 = digit (digits 10 x1) (m - 1) := by
        simp only [frame, c3, show (pairs (digits 10 x0)).length - (m - 1) = m - 1 by omega]
        rw [← e1]; rfl
      have p1_eq : digit (pairs (digits 10 x1)) (m - 1) = 2 * (frame r3 (m - 1)).2.2 := by
        rw [pair_at _ (m - 1) (by omega), h3_def, show (digits 10 x1).length - 1 - (m - 1) = m - 1 by omega]
        omega
      -- Layer 2: x1 -> x2 (stay, width 2m-1) at center m-1
      have col2 := r2.col (m - 1) (by omega)
      have val2 := (r2.valid (m - 1) (by omega)).1
      have dig2_eq : digit (digits 10 (reverseAdd x1)) (m - 1) = digit (digits 10 x2) (m - 1) := by rw [← e2]
      have b2_eq : (frame r2 (m - 1)).2.1 = r2.c m := by
        simp only [frame, show (pairs (digits 10 x1)).length - (m - 1) = m by omega]
      have a2_eq : (frame r2 (m - 1)).1 = r2.c (m - 1) := rfl
      have div2 : (2 * (frame r3 (m - 1)).2.2 + (frame r2 (m - 1)).1) / 10 = (frame r2 (m - 1)).2.1 := by
        rw [show (m - 1) + 1 = m by omega] at col2
        rw [← p1_eq, a2_eq, b2_eq]; omega
      have mod2 : (2 * (frame r3 (m - 1)).2.2 + (frame r2 (m - 1)).1) % 10 = digit (digits 10 x2) (m - 1) := by
        rw [show (m - 1) + 1 = m by omega] at col2
        rw [← p1_eq, a2_eq]; omega
      have p2_eq : digit (pairs (digits 10 x2)) (m - 1) =
          2 * ((2 * (frame r3 (m - 1)).2.2 + (frame r2 (m - 1)).1) % 10) := by
        rw [mod2, pair_at _ (m - 1) (by omega), show (digits 10 x2).length - 1 - (m - 1) = m - 1 by omega]; omega
      -- Layer 1: x2 -> x3 (growth, width 2m-1 -> 2m) at center m-1
      have col1 := r1.col (m - 1) (by omega)
      have val1 := (r1.valid (m - 1) (by omega)).1
      have dig1_eq : digit (digits 10 (reverseAdd x2)) (m - 1) = digit (digits 10 x3) (m - 1) := by rw [← e3]
      have b1_eq : (frame r1 (m - 1)).2.1 = r1.c m := by
        simp only [frame, show (pairs (digits 10 x2)).length - (m - 1) = m by omega]
      have a1_eq : (frame r1 (m - 1)).1 = r1.c (m - 1) := rfl
      have h1_def : (frame r1 (m - 1)).2.2 = digit (digits 10 x3) m := by
        simp only [frame, c1, show (pairs (digits 10 x2)).length - (m - 1) = m by omega]
        rw [← e3]; rfl
      have div1 : (digit (pairs (digits 10 x2)) (m - 1) + (frame r1 (m - 1)).1) / 10 = (frame r1 (m - 1)).2.1 := by
        rw [show (m - 1) + 1 = m by omega] at col1
        rw [a1_eq, b1_eq]; omega
      have mod1 : (digit (pairs (digits 10 x2)) (m - 1) + (frame r1 (m - 1)).1) % 10 = digit (digits 10 x3) (m - 1) := by
        rw [show (m - 1) + 1 = m by omega] at col1
        rw [a1_eq]; omega
      have u0_eq : digit (pairs (digits 10 x3)) (m - 1) =
          ((digit (pairs (digits 10 x2)) (m - 1) + (frame r1 (m - 1)).1) % 10) + (frame r1 (m - 1)).2.2 := by
        rw [mod1, h1_def, pair_at _ (m - 1) (by omega), show (digits 10 x3).length - 1 - (m - 1) = m by omega]
      -- Layer 0: x3 -> x4 (growth, width 2m -> 2m+1) at pair m-1 and center m!
      have col0_lo := r0.col (m - 1) (by omega)
      have col0_hi := r0.col m (by omega)
      have val0_lo := (r0.valid (m - 1) (by omega)).1
      have val0_hi := (r0.valid m (by omega)).1
      have dig0_lo : digit (digits 10 (reverseAdd x3)) (m - 1) = digit (digits 10 x4) (m - 1) := by rw [← e4]
      have dig0_hi : digit (digits 10 (reverseAdd x3)) m = digit (digits 10 x4) m := by rw [← e4]
      have sym0 := sr0 (m - 1) (by omega)
      rw [show (pairs (digits 10 x3)).length - 1 - (m - 1) = m by omega] at sym0
      have a0_eq : (frame r0 (m - 1)).1 = r0.c (m - 1) := rfl
      have b0_eq : (frame r0 (m - 1)).2.1 = r0.c (m + 1) := by
        simp only [frame, show (pairs (digits 10 x3)).length - (m - 1) = m + 1 by omega]
      have h0_def : (frame r0 (m - 1)).2.2 = digit (digits 10 x4) (m + 1) := by
        simp only [frame, c0, show (pairs (digits 10 x3)).length - (m - 1) = m + 1 by omega]
        rw [← e4]; rfl
      have q4_pair : digit (row x4) (m - 1) = digit (digits 10 x4) (m - 1) + digit (digits 10 x4) (m + 1) := by
        unfold row; rw [pair_at _ (m - 1) (by omega), show (digits 10 x4).length - 1 - (m - 1) = m + 1 by omega]
      have q4_ctr : digit (row x4) m = 2 * digit (digits 10 x4) m := by
        unfold row; rw [pair_at _ m (by omega), show (digits 10 x4).length - 1 - m = m by omega]; omega
      have fq_pair : digit (row x4) (m - 1) < 10 := free (m - 1) (by unfold row; omega)
      have fq_ctr : digit (row x4) m < 10 := free m (by unfold row; omega)
      have bit_m : r0.c m ∈ [0, 1] := by have := r0.bit m; simp; omega
      unfold oddCanClose
      simp only [bne_iff_ne, ne_eq, f3_eq, not_true_eq_false, ↓reduceIte, div2]
      rw [← p2_eq]
      simp only [div1, not_true_eq_false, ↓reduceIte]
      rw [← u0_eq]
      refine List.any_eq_true.mpr ⟨r0.c m, bit_m, decide_eq_true ?_⟩
      rw [show (m - 1) + 1 = m by omega] at col0_lo
      rw [← sym0] at col0_hi
      rw [a0_eq, b0_eq, h0_def]
      refine ⟨by omega, by omega, by omega, by omega⟩
    rw [close_true] at blk
    contradiction

/-- Universal exact-center exclusion of the `GGSG` schedule (newest-first) for ALL of `F`,
    across ALL positive integers `n` of ANY width and ANY parity! -/
theorem decimal_ggsg_empty_F (n : Nat) (pos : 0 < n)
    (g3 : width (decimalOrbit n 1) = width n + 1)
    (g2 : width (decimalOrbit n 2) = width (decimalOrbit n 1))
    (g1 : width (decimalOrbit n 3) = width (decimalOrbit n 2) + 1)
    (g0 : width (decimalOrbit n 4) = width (decimalOrbit n 3) + 1)
    (free : Free (row (decimalOrbit n 4))) : False :=
  decimal_ggsg_empty_F_aux n (decimalOrbit n 1) (decimalOrbit n 2) (decimalOrbit n 3) (decimalOrbit n 4)
    pos (span n 1 pos).1 (span n 2 pos).1 (span n 3 pos).1 rfl rfl rfl rfl g3 g2 g1 g0 free

end GGSGExclusion
end Continuum

#print axioms Continuum.GGSGExclusion.decimal_ggsg_empty_F
