import Continuum.DepthGate

/-!
# Complete Depth-≥ 4 Exponential Reduction of Carry-Free Targets `F` (`LYC-052` Formalization)

Machine-checks the full depth-≥ 4 terminal-`F` exponential counting bound across ALL positive
integers `n > 0`, ALL depths `d ≥ 4`, ALL widths `W`, both parities, and ALL of `F = {0..9}^*`
(including `9`s!), covering 100% of all possible `196` palindrome hits via
`Continuum.decimal_first_depth` and `Continuum.decimal_late_growth`.

Instead of determinizing `SSG` (7,675 DFA states) or `SSSG` (tens of thousands of DFA states),
we use the exact compact **GrowthCode + `k`-Stay Forward NFA**:
- `G`    (`k = 0`):  10 states (`z ∈ 0..9`), `wG[0]   = 6709`  (`λ = 1/(2 sin(π/42)) ≈ 6.6907 ≤ 6.691`)
- `SG`   (`k = 1`):  48 states (`12 × 4`),   `wSG[4]  = 520` (`λ_NFA ≈ 6.4603 ≤ 6.691`)
- `SSG`  (`k = 2`): 192 states (`12 × 16`),  `wSSG[16] = 673` (`λ_NFA ≈ 6.5288 ≤ 6.691`)
- `SSSG` (`k = 3`): 768 states (`12 × 64`),  `wSSSG[64] = 686` (`λ_NFA ≈ 6.5156 ≤ 6.691`)

Every length-`m` prefix (`m < W`) of ANY depth-≥ 4 carry-free row lies in `depth4Cover m`,
whose cardinality satisfies the exact integer inequality
  `1000 ^ m * (depth4Cover m).length ≤ 8588 * 6691 ^ m`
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

private theorem length_flatMap {α β : Type} (f : α → List β) (xs : List α) :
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

private theorem sum_le_sum {α : Type} (xs : List α) (f g : α → Nat)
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

/-- One Stay-layer transition step given input pair-sum `p`, state `st = 2*a + b`, and high-carry-in `e ∈ {0,1}`. -/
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

def wSG (u : Nat) : Nat :=
  match u / 4 with
  | 0 => match u % 4 with
    | 0 => 492
    | 1 => 12
    | 2 => 509
    | 3 => 12
    | _ => 0
  | 1 => match u % 4 with
    | 0 => 520
    | 1 => 159
    | 2 => 470
    | 3 => 151
    | _ => 0
  | 2 => match u % 4 with
    | 0 => 516
    | 1 => 229
    | 2 => 475
    | 3 => 221
    | _ => 0
  | 3 => match u % 4 with
    | 0 => 416
    | 1 => 295
    | 2 => 382
    | 3 => 287
    | _ => 0
  | 4 => match u % 4 with
    | 0 => 310
    | 1 => 356
    | 2 => 284
    | 3 => 347
    | _ => 0
  | 5 => match u % 4 with
    | 0 => 199
    | 1 => 414
    | 2 => 181
    | 3 => 402
    | _ => 0
  | 6 => match u % 4 with
    | 0 => 97
    | 1 => 394
    | 2 => 39
    | 3 => 329
    | _ => 0
  | 7 => match u % 4 with
    | 0 => 10
    | 1 => 397
    | 2 => 52
    | 3 => 338
    | _ => 0
  | 8 => match u % 4 with
    | 0 => 10
    | 1 => 412
    | 2 => 67
    | 3 => 357
    | _ => 0
  | 9 => match u % 4 with
    | 0 => 10
    | 1 => 439
    | 2 => 81
    | 3 => 387
    | _ => 0
  | 10 => match u % 4 with
    | 0 => 10
    | 1 => 474
    | 2 => 80
    | 3 => 424
    | _ => 0
  | 11 => match u % 4 with
    | 0 => 10
    | 1 => 574
    | 2 => 12
    | 3 => 503
    | _ => 0
  | _ => 0

def wSSG (u : Nat) : Nat :=
  match u / 16 with
  | 0 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 621
      | 1 => 10
      | 2 => 541
      | 3 => 14
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 590
      | 1 => 12
      | 2 => 963
      | 3 => 10
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 661
      | 1 => 12
      | 2 => 638
      | 3 => 14
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 586
      | 1 => 12
      | 2 => 844
      | 3 => 10
      | _ => 0
    | _ => 0
  | 1 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 673
      | 1 => 238
      | 2 => 531
      | 3 => 440
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 652
      | 1 => 98
      | 2 => 806
      | 3 => 10
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 691
      | 1 => 335
      | 2 => 540
      | 3 => 440
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 601
      | 1 => 96
      | 2 => 711
      | 3 => 10
      | _ => 0
    | _ => 0
  | 2 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 667
      | 1 => 461
      | 2 => 476
      | 3 => 640
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 607
      | 1 => 91
      | 2 => 692
      | 3 => 10
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 658
      | 1 => 551
      | 2 => 488
      | 3 => 639
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 517
      | 1 => 88
      | 2 => 626
      | 3 => 10
      | _ => 0
    | _ => 0
  | 3 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 426
      | 1 => 655
      | 2 => 228
      | 3 => 607
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 525
      | 1 => 123
      | 2 => 615
      | 3 => 10
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 419
      | 1 => 606
      | 2 => 182
      | 3 => 491
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 416
      | 1 => 101
      | 2 => 572
      | 3 => 10
      | _ => 0
    | _ => 0
  | 4 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 13
      | 1 => 457
      | 2 => 10
      | 3 => 632
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 519
      | 1 => 95
      | 2 => 692
      | 3 => 10
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 94
      | 1 => 548
      | 2 => 112
      | 3 => 531
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 438
      | 1 => 93
      | 2 => 662
      | 3 => 10
      | _ => 0
    | _ => 0
  | 5 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 544
      | 2 => 10
      | 3 => 702
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 606
      | 1 => 65
      | 2 => 806
      | 3 => 157
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 60
      | 1 => 647
      | 2 => 118
      | 3 => 703
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 540
      | 1 => 64
      | 2 => 781
      | 3 => 140
      | _ => 0
    | _ => 0
  | 6 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 659
      | 2 => 10
      | 3 => 736
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 777
      | 1 => 361
      | 2 => 889
      | 3 => 444
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 131
      | 1 => 791
      | 2 => 29
      | 3 => 654
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 709
      | 1 => 349
      | 2 => 872
      | 3 => 442
      | _ => 0
    | _ => 0
  | 7 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 663
      | 2 => 10
      | 3 => 667
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 675
      | 1 => 571
      | 2 => 603
      | 3 => 639
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 10
      | 1 => 734
      | 2 => 27
      | 3 => 613
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 597
      | 1 => 557
      | 2 => 584
      | 3 => 636
      | _ => 0
    | _ => 0
  | 8 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 596
      | 2 => 10
      | 3 => 553
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 435
      | 1 => 759
      | 2 => 333
      | 3 => 631
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 10
      | 1 => 633
      | 2 => 37
      | 3 => 536
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 345
      | 1 => 612
      | 2 => 219
      | 3 => 509
      | _ => 0
    | _ => 0
  | 9 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 551
      | 2 => 10
      | 3 => 526
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 13
      | 1 => 539
      | 2 => 113
      | 3 => 676
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 10
      | 1 => 605
      | 2 => 83
      | 3 => 529
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 11
      | 1 => 521
      | 2 => 104
      | 3 => 585
      | _ => 0
    | _ => 0
  | 10 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 605
      | 2 => 10
      | 3 => 567
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 10
      | 1 => 591
      | 2 => 130
      | 3 => 779
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 10
      | 1 => 649
      | 2 => 91
      | 3 => 570
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 10
      | 1 => 575
      | 2 => 116
      | 3 => 701
      | _ => 0
    | _ => 0
  | 11 => match (u % 16) / 4 with
    | 0 => match u % 4 with
      | 0 => 10
      | 1 => 675
      | 2 => 10
      | 3 => 792
      | _ => 0
    | 1 => match u % 4 with
      | 0 => 10
      | 1 => 762
      | 2 => 12
      | 3 => 833
      | _ => 0
    | 2 => match u % 4 with
      | 0 => 10
      | 1 => 809
      | 2 => 12
      | 3 => 808
      | _ => 0
    | 3 => match u % 4 with
      | 0 => 10
      | 1 => 721
      | 2 => 12
      | 3 => 734
      | _ => 0
    | _ => 0
  | _ => 0

def wSSSG (u : Nat) : Nat :=
  match u / 64 with
  | 0 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 532
        | 1 => 10
        | 2 => 423
        | 3 => 17
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 430
        | 1 => 10
        | 2 => 640
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 443
        | 1 => 10
        | 2 => 349
        | 3 => 17
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 525
        | 1 => 14
        | 2 => 955
        | 3 => 10
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 640
        | 1 => 10
        | 2 => 553
        | 3 => 10
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 712
        | 1 => 12
        | 2 => 823
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 819
        | 1 => 12
        | 2 => 703
        | 3 => 10
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 518
        | 1 => 10
        | 2 => 785
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 530
        | 1 => 10
        | 2 => 438
        | 3 => 17
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 513
        | 1 => 12
        | 2 => 871
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 527
        | 1 => 12
        | 2 => 422
        | 3 => 17
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 525
        | 1 => 14
        | 2 => 948
        | 3 => 10
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 543
        | 1 => 10
        | 2 => 537
        | 3 => 10
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 606
        | 1 => 12
        | 2 => 798
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 726
        | 1 => 12
        | 2 => 695
        | 3 => 10
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 515
        | 1 => 10
        | 2 => 671
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 1 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 686
        | 1 => 382
        | 2 => 484
        | 3 => 688
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 556
        | 1 => 10
        | 2 => 616
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 499
        | 1 => 382
        | 2 => 425
        | 3 => 684
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 571
        | 1 => 146
        | 2 => 609
        | 3 => 10
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 757
        | 1 => 10
        | 2 => 587
        | 3 => 10
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 779
        | 1 => 94
        | 2 => 581
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 824
        | 1 => 124
        | 2 => 492
        | 3 => 10
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 582
        | 1 => 10
        | 2 => 643
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 692
        | 1 => 382
        | 2 => 499
        | 3 => 686
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 583
        | 1 => 83
        | 2 => 659
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 567
        | 1 => 456
        | 2 => 391
        | 3 => 561
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 571
        | 1 => 146
        | 2 => 572
        | 3 => 10
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 630
        | 1 => 10
        | 2 => 458
        | 3 => 10
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 664
        | 1 => 81
        | 2 => 564
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 723
        | 1 => 105
        | 2 => 485
        | 3 => 10
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 471
        | 1 => 10
        | 2 => 568
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 2 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 641
        | 1 => 485
        | 2 => 208
        | 3 => 518
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 369
        | 1 => 10
        | 2 => 547
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 426
        | 1 => 339
        | 2 => 16
        | 3 => 382
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 358
        | 1 => 229
        | 2 => 666
        | 3 => 10
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 608
        | 1 => 10
        | 2 => 535
        | 3 => 11
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 648
        | 1 => 128
        | 2 => 614
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 761
        | 1 => 127
        | 2 => 585
        | 3 => 14
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 491
        | 1 => 10
        | 2 => 605
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 591
        | 1 => 402
        | 2 => 113
        | 3 => 456
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 421
        | 1 => 112
        | 2 => 656
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 453
        | 1 => 340
        | 2 => 84
        | 3 => 370
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 358
        | 1 => 229
        | 2 => 670
        | 3 => 10
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 568
        | 1 => 10
        | 2 => 448
        | 3 => 11
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 519
        | 1 => 127
        | 2 => 578
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 639
        | 1 => 113
        | 2 => 551
        | 3 => 14
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 402
        | 1 => 10
        | 2 => 588
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 3 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 13
        | 1 => 482
        | 2 => 10
        | 3 => 656
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 529
        | 1 => 10
        | 2 => 675
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 479
        | 2 => 10
        | 3 => 500
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 548
        | 1 => 164
        | 2 => 813
        | 3 => 10
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 585
        | 1 => 140
        | 2 => 785
        | 3 => 505
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 737
        | 1 => 46
        | 2 => 801
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 777
        | 1 => 473
        | 2 => 951
        | 3 => 670
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 694
        | 1 => 10
        | 2 => 667
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 99
        | 1 => 611
        | 2 => 117
        | 3 => 697
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 650
        | 1 => 115
        | 2 => 694
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 192
        | 1 => 524
        | 2 => 131
        | 3 => 460
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 563
        | 1 => 164
        | 2 => 794
        | 3 => 10
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 566
        | 1 => 136
        | 2 => 686
        | 3 => 501
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 640
        | 1 => 43
        | 2 => 769
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 678
        | 1 => 459
        | 2 => 911
        | 3 => 669
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 611
        | 1 => 10
        | 2 => 661
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 4 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 518
        | 2 => 10
        | 3 => 546
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 607
        | 1 => 10
        | 2 => 561
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 515
        | 2 => 10
        | 3 => 367
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 517
        | 1 => 97
        | 2 => 638
        | 3 => 10
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 865
        | 1 => 754
        | 2 => 625
        | 3 => 630
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 748
        | 1 => 29
        | 2 => 574
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 829
        | 1 => 871
        | 2 => 555
        | 3 => 614
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 581
        | 1 => 10
        | 2 => 493
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 11
        | 1 => 533
        | 2 => 10
        | 3 => 545
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 567
        | 1 => 91
        | 2 => 597
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 62
        | 1 => 492
        | 2 => 81
        | 3 => 319
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 527
        | 1 => 97
        | 2 => 608
        | 3 => 10
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 864
        | 1 => 752
        | 2 => 531
        | 3 => 529
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 628
        | 1 => 26
        | 2 => 516
        | 3 => 10
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 727
        | 1 => 731
        | 2 => 413
        | 3 => 525
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 482
        | 1 => 10
        | 2 => 470
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 5 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 368
        | 2 => 10
        | 3 => 563
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 537
        | 1 => 10
        | 2 => 483
        | 3 => 17
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 365
        | 2 => 10
        | 3 => 432
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 443
        | 1 => 112
        | 2 => 822
        | 3 => 277
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 199
        | 1 => 611
        | 2 => 13
        | 3 => 545
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 628
        | 1 => 28
        | 2 => 719
        | 3 => 133
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 35
        | 1 => 597
        | 2 => 138
        | 3 => 832
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 650
        | 1 => 10
        | 2 => 574
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 383
        | 2 => 10
        | 3 => 616
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 512
        | 1 => 94
        | 2 => 729
        | 3 => 147
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 78
        | 1 => 451
        | 2 => 99
        | 3 => 487
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 451
        | 1 => 112
        | 2 => 827
        | 3 => 277
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 104
        | 1 => 530
        | 2 => 11
        | 3 => 540
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 526
        | 1 => 27
        | 2 => 680
        | 3 => 129
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 30
        | 1 => 568
        | 2 => 123
        | 3 => 740
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 552
        | 1 => 10
        | 2 => 571
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 6 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 550
        | 2 => 10
        | 3 => 617
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 656
        | 1 => 434
        | 2 => 903
        | 3 => 766
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 547
        | 2 => 10
        | 3 => 443
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 701
        | 1 => 652
        | 2 => 1039
        | 3 => 793
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 762
        | 2 => 10
        | 3 => 546
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 873
        | 1 => 107
        | 2 => 717
        | 3 => 25
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 168
        | 1 => 802
        | 2 => 32
        | 3 => 670
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 743
        | 1 => 10
        | 2 => 543
        | 3 => 10
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 584
        | 2 => 10
        | 3 => 602
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 734
        | 1 => 555
        | 2 => 1029
        | 3 => 781
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 106
        | 1 => 675
        | 2 => 26
        | 3 => 432
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 728
        | 1 => 651
        | 2 => 1003
        | 3 => 676
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 680
        | 2 => 10
        | 3 => 542
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 737
        | 1 => 103
        | 2 => 602
        | 3 => 24
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 149
        | 1 => 702
        | 2 => 30
        | 3 => 576
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 657
        | 1 => 10
        | 2 => 539
        | 3 => 10
        | _ => 0
      | _ => 0
    | _ => 0
  | 7 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 384
        | 2 => 10
        | 3 => 537
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 661
        | 1 => 547
        | 2 => 242
        | 3 => 502
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 381
        | 2 => 10
        | 3 => 372
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 464
        | 1 => 571
        | 2 => 185
        | 3 => 466
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 636
        | 2 => 10
        | 3 => 342
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 639
        | 1 => 125
        | 2 => 607
        | 3 => 123
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 695
        | 2 => 93
        | 3 => 552
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 646
        | 1 => 10
        | 2 => 432
        | 3 => 14
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 412
        | 2 => 10
        | 3 => 573
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 592
        | 1 => 540
        | 2 => 195
        | 3 => 445
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 496
        | 2 => 22
        | 3 => 358
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 430
        | 1 => 468
        | 2 => 252
        | 3 => 468
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 535
        | 2 => 10
        | 3 => 340
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 557
        | 1 => 104
        | 2 => 497
        | 3 => 107
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 558
        | 2 => 72
        | 3 => 535
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 537
        | 1 => 10
        | 2 => 428
        | 3 => 14
        | _ => 0
      | _ => 0
    | _ => 0
  | 8 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 457
        | 2 => 10
        | 3 => 627
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 13
        | 1 => 452
        | 2 => 10
        | 3 => 644
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 453
        | 2 => 10
        | 3 => 451
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 665
        | 2 => 231
        | 3 => 658
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 651
        | 2 => 10
        | 3 => 571
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 549
        | 1 => 239
        | 2 => 850
        | 3 => 657
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 827
        | 2 => 152
        | 3 => 694
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 673
        | 1 => 364
        | 2 => 837
        | 3 => 690
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 608
        | 2 => 10
        | 3 => 555
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 97
        | 1 => 702
        | 2 => 234
        | 3 => 694
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 600
        | 2 => 30
        | 3 => 462
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 95
        | 1 => 636
        | 2 => 327
        | 3 => 651
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 583
        | 2 => 10
        | 3 => 569
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 515
        | 1 => 218
        | 2 => 741
        | 3 => 629
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 750
        | 2 => 146
        | 3 => 688
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 598
        | 1 => 363
        | 2 => 817
        | 3 => 688
        | _ => 0
      | _ => 0
    | _ => 0
  | 9 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 621
        | 2 => 10
        | 3 => 605
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 582
        | 2 => 10
        | 3 => 575
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 526
        | 2 => 10
        | 3 => 431
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 674
        | 2 => 200
        | 3 => 496
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 749
        | 2 => 10
        | 3 => 442
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 893
        | 1 => 788
        | 2 => 749
        | 3 => 739
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 785
        | 2 => 98
        | 3 => 549
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 812
        | 1 => 788
        | 2 => 465
        | 3 => 613
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 636
        | 2 => 10
        | 3 => 531
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 11
        | 1 => 680
        | 2 => 108
        | 3 => 565
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 630
        | 2 => 23
        | 3 => 396
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 11
        | 1 => 581
        | 2 => 200
        | 3 => 430
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 662
        | 2 => 10
        | 3 => 441
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 877
        | 1 => 784
        | 2 => 636
        | 3 => 604
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 690
        | 2 => 92
        | 3 => 511
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 741
        | 1 => 688
        | 2 => 372
        | 3 => 515
        | _ => 0
      | _ => 0
    | _ => 0
  | 10 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 495
        | 2 => 10
        | 3 => 481
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 352
        | 2 => 10
        | 3 => 542
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 377
        | 2 => 10
        | 3 => 402
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 471
        | 2 => 197
        | 3 => 641
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 646
        | 2 => 10
        | 3 => 425
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 251
        | 1 => 565
        | 2 => 100
        | 3 => 622
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 766
        | 2 => 84
        | 3 => 504
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 16
        | 1 => 440
        | 2 => 10
        | 3 => 693
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 467
        | 2 => 10
        | 3 => 481
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 488
        | 2 => 108
        | 3 => 711
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 509
        | 2 => 68
        | 3 => 418
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 472
        | 2 => 197
        | 3 => 645
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 556
        | 2 => 10
        | 3 => 424
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 112
        | 1 => 474
        | 2 => 96
        | 3 => 593
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 633
        | 2 => 82
        | 3 => 501
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 14
        | 1 => 438
        | 2 => 10
        | 3 => 615
        | _ => 0
      | _ => 0
    | _ => 0
  | 11 => match (u % 64) / 16 with
    | 0 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 567
        | 2 => 10
        | 3 => 879
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 555
        | 2 => 10
        | 3 => 651
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 456
        | 2 => 10
        | 3 => 775
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 804
        | 2 => 14
        | 3 => 693
        | _ => 0
      | _ => 0
    | 1 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 719
        | 2 => 10
        | 3 => 613
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 900
        | 2 => 12
        | 3 => 706
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 1057
        | 2 => 12
        | 3 => 556
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 678
        | 2 => 10
        | 3 => 734
        | _ => 0
      | _ => 0
    | 2 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 591
        | 2 => 10
        | 3 => 879
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 719
        | 2 => 12
        | 3 => 730
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 641
        | 2 => 12
        | 3 => 771
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 807
        | 2 => 14
        | 3 => 666
        | _ => 0
      | _ => 0
    | 3 => match (u % 16) / 4 with
      | 0 => match u % 4 with
        | 0 => 10
        | 1 => 635
        | 2 => 10
        | 3 => 534
        | _ => 0
      | 1 => match u % 4 with
        | 0 => 10
        | 1 => 806
        | 2 => 12
        | 3 => 686
        | _ => 0
      | 2 => match u % 4 with
        | 0 => 10
        | 1 => 933
        | 2 => 12
        | 3 => 552
        | _ => 0
      | 3 => match u % 4 with
        | 0 => 10
        | 1 => 622
        | 2 => 10
        | 3 => 628
        | _ => 0
      | _ => 0
    | _ => 0
  | _ => 0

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
    `1000 ^ m * (depth4Cover m).length ≤ 8588 * 6691 ^ m` for ALL `m : Nat`. -/
theorem decimal_depth4_F_cover_card (m : Nat) :
    1000 ^ m * (depth4Cover m).length ≤ 8588 * 6691 ^ m := by
  have hG := nfa_bound_from_all 10 6691 1000 gEdges wG g_closed g_h0 g_step m 0 (by decide)
  have hSG := nfa_bound_from_all 48 6691 1000 sgEdges wSG sg_closed sg_h0 sg_step m 4 (by decide)
  have hSSG := nfa_bound_from_all 192 6691 1000 ssgEdges wSSG ssg_closed ssg_h0 ssg_step m 16 (by decide)
  have hSSSG := nfa_bound_from_all 768 6691 1000 sssgEdges wSSSG sssg_closed sssg_h0 sssg_step m 64 (by decide)
  change 1000 ^ m * (nfaPaths gEdges 0 m).length ≤ 6709 * 6691 ^ m at hG
  change 1000 ^ m * (nfaPaths sgEdges 4 m).length ≤ 520 * 6691 ^ m at hSG
  change 1000 ^ m * (nfaPaths ssgEdges 16 m).length ≤ 673 * 6691 ^ m at hSSG
  change 1000 ^ m * (nfaPaths sssgEdges 64 m).length ≤ 686 * 6691 ^ m at hSSSG
  unfold depth4Cover
  simp only [List.length_append, Nat.mul_add]
  omega

/-- **196 Specialization**:
    Any palindrome hit of `196` (`0 < k`, `IsPalindrome 10 (decimalOrbit 196 k)`) produces a
    first carry-free time `t ≥ 2115` with `width ≥ 882` whose every prefix of length `m < width`
    (in particular its full half-row `m = width / 2 ≥ 441`) lies in `depth4Cover m`, which has
    at most `8588 * (6691 / 1000)^m` entries out of `10^m`. -/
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
