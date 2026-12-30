import Continuum.WidthReturn
import Continuum.GrowthCode
import Continuum.OrderedInverse

namespace Continuum
open RA EnergySearch FoldInverse GrowthCode WidthReturn OrderedInverse

namespace CarryPalindromicity

/-- Theorem A (Exact Carry-Palindromicity of Bad_0):
    If a genuine positive growth input x produces a carry-free row y = T(x),
    then the outgoing growth carry vector of x is 100% palindromic:
      r.c (i + 1) = r.c (width x - i) for every 0 ≤ i < width x.
    Equivalently, no 9 sits between opposite carries (no exceptional growth code -1 or 10). -/
theorem free_growth_palindromic_carries {x : Nat} (hx : 0 < x) (hg : Grows x)
    (r : Run (row x) (digits 10 (reverseAdd x)) 0)
    (hf : Free (row (reverseAdd x))) :
    ∀ i < width x, r.c (i + 1) = r.c (width x - i) := by
  obtain ⟨_, good, sym, _⟩ := real_run x hx
  have lp : (row x).length = width x := pairs_length (digits 10 x)
  have hrc : r.c (row x).length = 1 := by
    have hs := r.size
    have hb := r.bit (row x).length
    unfold Grows width at hg
    unfold width at lp
    omega
  have hreg := GrowthCode.regular r good sym hrc hf
  intro i hi
  have hi' : i < (row x).length := by omega
  have hcell := (GrowthCode.cell r good sym i hi').2.1
  have hb1 := hreg (i + 1) (by omega)
  have hswap : swapEdge (code r (i + 1)) = code r (i + 1) := by
    unfold swapEdge
    split
    · omega
    · split <;> omega
  rw [hswap] at hcell
  have hc1 : code r (i + 1) = digit (row x) i + 1 + r.c (i + 1) - 10 * r.c ((row x).length - i) := rfl
  have hidx : (row x).length - i = (row x).length - 1 - i + 1 := by omega
  have hc2 : code r ((row x).length - i) =
      digit (row x) i + 1 + r.c ((row x).length - i) - 10 * r.c (i + 1) := by
    rw [hidx]
    simp only [code]
    have hsym := sym i hi'
    change digit (row x) i = digit (row x) ((row x).length - 1 - i) at hsym
    rw [← hsym, show (row x).length - 1 - i + 1 = (row x).length - i by omega,
        show (row x).length - ((row x).length - 1 - i) = i + 1 by omega]
  have hbit1 := r.bit (i + 1)
  have hbit2 := r.bit ((row x).length - i)
  have hlo := r.col i hi'
  have hhi := r.col ((row x).length - 1 - i) (by omega)
  have hsym := sym i hi'
  change digit (row x) i = digit (row x) ((row x).length - 1 - i) at hsym
  rw [← hsym, show (row x).length - 1 - i + 1 = (row x).length - i by omega] at hhi
  have := r.bound i hi'
  have := r.bound ((row x).length - 1 - i) (by omega)
  have := r.bit i
  have := r.bit ((row x).length - 1 - i)
  rw [lp] at hc1 hc2 hcell hbit2
  omega

/-- Contrapositive safety criterion: a single asymmetric carry position (equivalently
    a 9 flanked by opposite carries) guarantees that the first stay input is NOT carry-free. -/
theorem asymmetric_carry_implies_stay0_safe {x : Nat} (hx : 0 < x) (hg : Grows x)
    (r : Run (row x) (digits 10 (reverseAdd x)) 0)
    (i : Nat) (hi : i < width x) (hneq : r.c (i + 1) ≠ r.c (width x - i)) :
    ¬ Free (row (reverseAdd x)) :=
  fun hf => hneq (free_growth_palindromic_carries hx hg r hf i hi)

/-- Alternating sum of a function f : Nat → Nat on indices 0, ..., n - 1 in Int. -/
def altSum (f : Nat → Nat) : Nat → Int
  | 0 => 0
  | n + 1 => altSum f n + (if n % 2 = 0 then (f n : Int) else -(f n : Int))

/-- Telescoping lemma: for any sequence u with u 0 = 0 and u n = 0,
    the alternating sum of i ↦ u i + u (i + 1) over 0 ≤ i < n vanishes identically! -/
theorem altSum_adj_eq (u : Nat → Nat) (n : Nat) :
    altSum (fun i => u i + u (i + 1)) n =
      (u 0 : Int) + (if n % 2 = 0 then -(u n : Int) else (u n : Int)) := by
  induction n with
  | zero =>
    simp [altSum]
    omega
  | succ k ih =>
    simp only [altSum, ih]
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
      omega
    · have he' : (k + 1) % 2 = 0 := by omega
      simp [he, he']
      omega

/-- Palindromic alternating-sum cancellation: if f (n - 1 - i) = f i on 0 ≤ i < n
    and n is even, then altSum f n = 0 identically in Int. -/
theorem altSum_even_palindromic (f : Nat → Nat) (m : Nat)
    (hpal : ∀ i < 2 * m, f (2 * m - 1 - i) = f i) :
    altSum f (2 * m) = 0 := by
  have hrev : ∀ k ≤ 2 * m, altSum (fun i => f (2 * m - 1 - i)) k = altSum f k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [altSum]
      rw [ih (by omega), hpal j (by omega)]
  have hpair : ∀ k ≤ 2 * m,
      altSum f k + altSum (fun i => f (2 * m - 1 - i)) (2 * m) =
        altSum (fun i => f (2 * m - 1 - i)) (2 * m - k) := by
    intro k hk
    induction k with
    | zero => simp [altSum]
    | succ j ih =>
      have h1 := ih (by omega)
      have hsplit : 2 * m - j = (2 * m - (j + 1)) + 1 := by omega
      rw [hsplit, altSum] at h1
      simp only [altSum]
      have hidx : 2 * m - 1 - (2 * m - (j + 1)) = j := by omega
      rw [hidx] at h1
      by_cases he : j % 2 = 0
      · have ho : (2 * m - (j + 1)) % 2 ≠ 0 := by omega
        simp [he, ho] at h1 ⊢
        omega
      · have he' : (2 * m - (j + 1)) % 2 = 0 := by omega
        simp [he, he'] at h1 ⊢
        omega
  have htot := hpair (2 * m) (Nat.le_refl _)
  rw [Nat.sub_self, altSum, hrev (2 * m) (Nat.le_refl _)] at htot
  omega

/-- Helper: altSum of mirror-sum row equals twice altSum of decimal digits at ODD width! -/
theorem altSum_row_odd (l : List Nat) (m : Nat) (hlen : l.length = 2 * m + 1) :
    altSum (fun i => digit (pairs l) i) (2 * m + 1) =
      2 * altSum (fun i => digit l i) (2 * m + 1) := by
  have hadd : ∀ k ≤ 2 * m + 1,
      altSum (fun i => digit (pairs l) i) k =
        altSum (fun i => digit l i) k + altSum (fun i => digit l (2 * m - i)) k := by
    intro k hk
    induction k with
    | zero => simp [altSum]
    | succ j ih =>
      simp only [altSum, ih (by omega)]
      have hp := pair_at l j (by omega)
      rw [hlen, show 2 * m + 1 - 1 - j = 2 * m - j by omega] at hp
      rw [hp]
      by_cases he : j % 2 = 0 <;> simp [he] <;> omega
  have hrev_eq : ∀ k ≤ 2 * m + 1,
      altSum (fun i => digit l i) k + altSum (fun i => digit l (2 * m - i)) (2 * m + 1 - k) =
        altSum (fun i => digit l (2 * m - i)) (2 * m + 1) := by
    intro k hk
    induction k with
    | zero =>
      rw [altSum, Nat.sub_zero, Int.zero_add]
    | succ j ih =>
      have h1 := ih (by omega)
      have hsplit : 2 * m + 1 - j = (2 * m - j) + 1 := by omega
      have hsub : 2 * m + 1 - (j + 1) = 2 * m - j := by omega
      have ha1 : altSum (fun i => digit l (2 * m - i)) (2 * m + 1 - j) =
          altSum (fun i => digit l (2 * m - i)) (2 * m - j) +
            (if (2 * m - j) % 2 = 0 then (digit l j : Int) else -(digit l j : Int)) := by
        rw [hsplit, altSum, show 2 * m - (2 * m - j) = j by omega]
      rw [ha1] at h1
      rw [hsub, altSum]
      by_cases he : j % 2 = 0
      · have he2 : (2 * m - j) % 2 = 0 := by omega
        rw [ite_eq_left he]
        rw [ite_eq_left he2] at h1
        omega
      · have ho2 : (2 * m - j) % 2 ≠ 0 := by omega
        rw [ite_eq_right he]
        rw [ite_eq_right ho2] at h1
        omega
  have h1 := hadd (2 * m + 1) (Nat.le_refl _)
  have h2 := hrev_eq (2 * m + 1) (Nat.le_refl _)
  rw [Nat.sub_self, altSum] at h2
  omega

/-- Theorem B (Exact Odd-Width Free-Growth Vanishing):
    If an EVEN-width growth input x (width x = 2m) produces a carry-free ODD-width row y = T(x),
    then ALL THREE alternating sums vanish identically in Int:
      1. altSum of mirror-sum row (row y) = 0,
      2. altSum of decimal digits (digits 10 y) = 0,
      3. altSum of outgoing growth carries (i ↦ r.c (i+1)) = 0! -/
theorem odd_free_growth_alt_sums_zero {x m : Nat} (hx : 0 < x) (hw : width x = 2 * m)
    (hg : Grows x) (r : Run (row x) (digits 10 (reverseAdd x)) 0)
    (hf : Free (row (reverseAdd x))) :
    altSum (fun i => digit (row (reverseAdd x)) i) (2 * m + 1) = 0 ∧
    altSum (fun i => digit (digits 10 (reverseAdd x)) i) (2 * m + 1) = 0 ∧
    altSum (fun i => r.c (i + 1)) (2 * m) = 0 := by
  have hglt : width x < width (reverseAdd x) := by unfold Grows at hg; omega
  obtain ⟨u, hu0, hulast, hlink⟩ := decimal_free_growth x hx hglt hf
  have hrow_eq : ∀ k ≤ 2 * m + 1,
      altSum (fun i => digit (row (reverseAdd x)) i) k =
        altSum (fun i => u i + u (i + 1)) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [altSum, ih (by omega), hlink j (by omega)]
  have halt_row : altSum (fun i => digit (row (reverseAdd x)) i) (2 * m + 1) = 0 := by
    rw [hrow_eq (2 * m + 1) (Nat.le_refl _), altSum_adj_eq, hu0, show 2 * m + 1 = width x + 1 by omega, hulast]
    simp
  have hylen : (digits 10 (reverseAdd x)).length = 2 * m + 1 := by
    unfold Grows width at hg
    unfold width at hw
    omega
  have halt_dig : altSum (fun i => digit (digits 10 (reverseAdd x)) i) (2 * m + 1) = 0 := by
    have h2 := altSum_row_odd (digits 10 (reverseAdd x)) m hylen
    change altSum (fun i => digit (row (reverseAdd x)) i) (2 * m + 1) = _ at h2
    omega
  have hpal := free_growth_palindromic_carries hx hg r hf
  have halt_car : altSum (fun i => r.c (i + 1)) (2 * m) = 0 := by
    apply altSum_even_palindromic (fun i => r.c (i + 1)) m
    intro i hi
    have h := hpal i (by omega)
    rw [hw] at h
    rw [show 2 * m - 1 - i + 1 = 2 * m - i by omega]
    exact h.symm
  exact ⟨halt_row, halt_dig, halt_car⟩

/-- Theorem C1 (Universal Growth-Step Cost & 11-Divisibility):
    For EVERY positive growth input x,
      T(T(x)) + 99 * bits x = 11 * T(x),
    and therefore 11 ∣ T(T(x)) unconditionally! -/
theorem growth_step_cost_and_div11 {x : Nat} (hx : 0 < x) (hg : Grows x) :
    reverseAdd (reverseAdd x) + 99 * bits x = 11 * reverseAdd x ∧
    11 ∣ reverseAdd (reverseAdd x) := by
  obtain ⟨hcost, _, _⟩ := WidthReturn.cost x hx 1 hg
  simp only [Nat.pow_one] at hcost
  have heq : reverseAdd (reverseAdd x) + 99 * bits x = 11 * reverseAdd x := by
    change (reverseAdd x + decimalReverse (reverseAdd x)) + 99 * bits x = 11 * reverseAdd x
    omega
  have hdiv : 11 ∣ reverseAdd (reverseAdd x) := by
    refine ⟨reverseAdd x - 9 * bits x, ?_⟩
    omega
  exact ⟨heq, hdiv⟩

/-- Theorem C2 (Unified Growth + Stay Block Equation):
    For every legal width-return block x → y = T(x) → ... → z = T^{d+1}(y) with d ≤ 3
    (i.e. k = d + 1 stays), combining growth cost with the packed stay endpoint test gives
      10 * z + 99 * (m + 10 * 2^d * bits x) = 110 * 2^d * T(x),
    where m packs the first d stay carry words (Below m (2^d)) and Covered d m ↔ Safe (T x) d. -/
theorem unified_block_equation {x d z : Nat} (hx : 0 < x)
    (hb : Block x (d + 1) z) :
    ∃ m, 10 * z + 99 * (m + 10 * 2^d * bits x) = 110 * 2^d * reverseAdd x ∧
      Below m (2^d) ∧ (Covered d m ↔ Safe (reverseAdd x) d) := by
  have hy : 0 < reverseAdd x := by unfold reverseAdd; omega
  obtain ⟨_, _, hlim⟩ := block_size x (d + 1) z hx hb
  obtain ⟨m, heq, hbelow, hcov⟩ := WidthReturn.packed (reverseAdd x) d hy
    (fun i hi => hb.2.1 i (by omega)) (by omega)
  have hgc := (growth_step_cost_and_div11 hx hb.1).1
  refine ⟨m, ?_, hbelow, hcov⟩
  have hz : z = reverseAdd (decimalOrbit (reverseAdd x) d) := by
    rw [hb.2.2.1, decimalOrbit]
  rw [← hz] at heq
  have hmul := congrArg (fun v => 10 * 2^d * v) hgc
  have h110 : 10 * 2^d * (11 * reverseAdd x) = 110 * 2^d * reverseAdd x := by
    rw [show (110 : Nat) = 10 * 11 by decide]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [h110] at hmul
  have hterm : 10 * 2^d * (reverseAdd (reverseAdd x) + 99 * bits x) =
      10 * (2^d * reverseAdd (reverseAdd x)) + 99 * (10 * 2^d * bits x) := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hterm] at hmul
  rw [Nat.mul_add]
  omega

/-- Theorem D (Stay-into-Free Without 9s ⇒ Carry-Palindromicity):
    If a stay step x → y produces a carry-free row y with NO 9s (every sum ≤ 8),
    then the stay carry vector of x is also 100% palindromic:
      r.c (i + 1) = r.c (width x - i) for all i < width x. -/
theorem stay_free_no9_palindromic_carries {x : Nat} (hx : 0 < x)
    (hst : width (reverseAdd x) = width x)
    (r : Run (row x) (digits 10 (reverseAdd x)) 0)
    (hno9 : ∀ i < width x, digit (row (reverseAdd x)) i ≠ 9) :
    ∀ i < width x, r.c (i + 1) = r.c (width x - i) := by
  obtain ⟨_, _, sym, _⟩ := real_run x hx
  have lp : (row x).length = width x := pairs_length (digits 10 x)
  have hrc : r.c (row x).length = 0 := by
    have hs := r.size
    have hb := r.bit (row x).length
    unfold width at hst lp
    omega
  intro i hi
  have h := (OrderedInverse.stayLetter r sym hrc i (by omega)).2
  have hne : digit (pairs (digits 10 (reverseAdd x))) i ≠ 9 := hno9 i hi
  rw [lp] at h
  exact h hne

end CarryPalindromicity

#print axioms CarryPalindromicity.free_growth_palindromic_carries
#print axioms CarryPalindromicity.odd_free_growth_alt_sums_zero
#print axioms CarryPalindromicity.growth_step_cost_and_div11
#print axioms CarryPalindromicity.unified_block_equation
#print axioms CarryPalindromicity.stay_free_no9_palindromic_carries

end Continuum
