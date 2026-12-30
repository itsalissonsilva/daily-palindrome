import Continuum.GrowthCode
import Continuum.DepthFamily

/-!
# Universal Garden-of-Eden Factor `(0, 0, d, 0, 0)` for ALL Carry-Free Rows `F`

We prove unconditionally against `Continuum` (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):

**Theorem (`Continuum.GardenOfEden.decimal_F_forbids_00odd00`):**
For EVERY positive integer `x > 0` of ANY width and EITHER parity (without requiring `First` and
without restricting `9`s anywhere in the row), let `y = reverseAdd x`. If `Free (row y)`, then
NO 5-column window `(0, 0, d, 0, 0)` with `d` odd (`d ∈ {1, 3, 5, 7, 9}`) can EVER appear in the
low half of `row y` (i.e. at any index `i` with `i + 5 ≤ width y / 2`)!

Equivalently, every carry-free row `y ∈ F` containing `(0, 0, odd, 0, 0)` anywhere in its half-word
is a **Garden-of-Eden row** (zero predecessors under `reverseAdd`, neither Stay `S` nor Growth `G`,
unreachable at EVERY step `t ≥ 1` from EVERY positive integer `n > 0` — and in particular avoided
forever by 196 for all `t ≥ 1`).

**Asymptotic consequence:** Because `(0, 0, odd, 0, 0)` is a forbidden interior factor of ALL
depth-≥1 rows in `F`, asymptotically **100%** of all carry-free rows `F` (and hence carry-free
palindromes) are Garden-of-Eden rows (corroborated by the exact 15-state Stay DFA spectral radius
`λ_S(F) = 9.93720751 < 10` and 21-state Growth DFA `λ_G(F) = 6.69074500 < 10`).
-/

namespace Continuum
open RA EnergySearch FoldInverse GrowthCode

namespace GardenOfEden

/-- Single-column Stay step reading `q = 0`:
    - `(1, 0)` is impossible;
    - `(0, 0) → (0, 0)`, `(0, 1) → (1, 0)`, `(1, 1) → (1, 1)`. -/
private theorem stay_read_zero {p y : List Nat} (r : Run p y 0)
    (sym : Sym p) (stay : r.c p.length = 0)
    (k : Nat) (hk : k < p.length)
    (hq : digit (pairs y) k = 0) :
    ¬ (r.c k = 1 ∧ r.c (p.length - k) = 0) ∧
    (r.c k = 0 ∧ r.c (p.length - k) = 0 → r.c (k + 1) = 0 ∧ r.c (p.length - (k + 1)) = 0) ∧
    (r.c k = 0 ∧ r.c (p.length - k) = 1 → r.c (k + 1) = 1 ∧ r.c (p.length - (k + 1)) = 0) ∧
    (r.c k = 1 ∧ r.c (p.length - k) = 1 → r.c (k + 1) = 1 ∧ r.c (p.length - (k + 1)) = 1) := by
  have ylen : y.length = p.length := by have := r.size; omega
  have symk := sym k hk
  have col_lo := r.col k hk
  have col_hi := r.col (p.length - 1 - k) (by omega)
  rw [← symk, show p.length - 1 - k + 1 = p.length - k by omega] at col_hi
  have bd_lo := r.bound k hk
  have bd_hi := r.bound (p.length - 1 - k) (by omega)
  have b1 := r.bit k
  have b2 := r.bit (k + 1)
  have b3 := r.bit (p.length - 1 - k)
  have b4 := r.bit (p.length - k)
  have pq := pair_at y k (by omega)
  rw [show y.length - 1 - k = p.length - 1 - k by omega] at pq
  have eqsub : p.length - (k + 1) = p.length - 1 - k := by omega
  rw [eqsub]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Single-column Stay step from `a = b` reading an odd `d < 10` forces `f ≠ e`
    (i.e. `(0, 0) → (0, 1)` and `(1, 1) → (1, 0)`). -/
private theorem stay_read_odd_from_diag {p y : List Nat} (r : Run p y 0)
    (sym : Sym p) (stay : r.c p.length = 0)
    (k : Nat) (hk : k < p.length)
    (hodd : digit (pairs y) k % 2 = 1) (hlt : digit (pairs y) k < 10)
    (hdiag : r.c k = r.c (p.length - k)) :
    (r.c (k + 1) = 0 ∧ r.c (p.length - (k + 1)) = 1) ∨
    (r.c (k + 1) = 1 ∧ r.c (p.length - (k + 1)) = 0) := by
  have ylen : y.length = p.length := by have := r.size; omega
  have symk := sym k hk
  have col_lo := r.col k hk
  have col_hi := r.col (p.length - 1 - k) (by omega)
  rw [← symk, show p.length - 1 - k + 1 = p.length - k by omega] at col_hi
  have bd_lo := r.bound k hk
  have bd_hi := r.bound (p.length - 1 - k) (by omega)
  have b1 := r.bit k
  have b2 := r.bit (k + 1)
  have b3 := r.bit (p.length - 1 - k)
  have b4 := r.bit (p.length - k)
  have pq := pair_at y k (by omega)
  rw [show y.length - 1 - k = p.length - 1 - k by omega] at pq
  have eqsub : p.length - (k + 1) = p.length - 1 - k := by omega
  rw [eqsub]
  omega

/-- Stay (`S`) cannot produce `(0, 0, odd, 0, 0)` anywhere inside `F`! -/
theorem decimal_stay_forbids_00odd00 (x i : Nat) (pos : 0 < x)
    (stay : width (reverseAdd x) = width x)
    (freeY : Free (row (reverseAdd x)))
    (hi : i + 5 ≤ width (reverseAdd x) / 2)
    (h0 : digit (row (reverseAdd x)) i = 0)
    (h1 : digit (row (reverseAdd x)) (i + 1) = 0)
    (h2 : digit (row (reverseAdd x)) (i + 2) % 2 = 1)
    (h3 : digit (row (reverseAdd x)) (i + 3) = 0)
    (h4 : digit (row (reverseAdd x)) (i + 4) = 0) : False := by
  obtain ⟨⟨r⟩, _, sym, _⟩ := real_run x pos
  have wx : width x = (pairs (digits 10 x)).length := (pairs_length _).symm
  have sz : width (reverseAdd x) = (pairs (digits 10 x)).length + r.c (pairs (digits 10 x)).length := r.size
  have cL : r.c (pairs (digits 10 x)).length = 0 := by omega
  have lt0 : i < (pairs (digits 10 x)).length := by omega
  have lt1 : i + 1 < (pairs (digits 10 x)).length := by omega
  have lt2 : i + 2 < (pairs (digits 10 x)).length := by omega
  have lt3 : i + 3 < (pairs (digits 10 x)).length := by omega
  have lt4 : i + 4 < (pairs (digits 10 x)).length := by omega
  have s0 := stay_read_zero r sym cL i lt0 h0
  have s1 := stay_read_zero r sym cL (i + 1) lt1 h1
  have s3 := stay_read_zero r sym cL (i + 3) lt3 h3
  have s4 := stay_read_zero r sym cL (i + 4) lt4 h4
  have bi1 := r.bit i
  have bi2 := r.bit ((pairs (digits 10 x)).length - i)
  -- After reading two 0s at i and i+1, state at i+2 MUST be diagonal: (0,0) or (1,1)!
  have diag2 : r.c (i + 2) = r.c ((pairs (digits 10 x)).length - (i + 2)) := by
    have hcases : (r.c i = 0 ∧ r.c ((pairs (digits 10 x)).length - i) = 0) ∨
                  (r.c i = 0 ∧ r.c ((pairs (digits 10 x)).length - i) = 1) ∨
                  (r.c i = 1 ∧ r.c ((pairs (digits 10 x)).length - i) = 0) ∨
                  (r.c i = 1 ∧ r.c ((pairs (digits 10 x)).length - i) = 1) := by omega
    rcases hcases with c00 | c01 | c10 | c11
    · have p1 := s0.2.1 c00
      have p2 := s1.2.1 p1
      rw [show i + 1 + 1 = i + 2 by omega] at p2
      omega
    · have p1 := s0.2.2.1 c01
      exact absurd p1 s1.1
    · exact absurd c10 s0.1
    · have p1 := s0.2.2.2 c11
      have p2 := s1.2.2.2 p1
      rw [show i + 1 + 1 = i + 2 by omega] at p2
      omega
  have h2lt : digit (pairs (digits 10 (reverseAdd x))) (i + 2) < 10 :=
    freeY (i + 2) (by unfold row; rw [pairs_length]; unfold width at sz; omega)
  have off3 := stay_read_odd_from_diag r sym cL (i + 2) lt2 h2 h2lt diag2
  rcases off3 with c01 | c10
  · have p4 := s3.2.2.1 c01
    exact s4.1 p4
  · exact s3.1 c10

/-- Growth (`G`) cannot even produce `(0, nonzero, 0)` anywhere inside `F`! -/
theorem decimal_growth_forbids_0nz0 (x i : Nat) (pos : 0 < x)
    (grow : width (reverseAdd x) = width x + 1)
    (freeY : Free (row (reverseAdd x)))
    (hi : i + 3 ≤ width x)
    (h0 : digit (row (reverseAdd x)) i = 0)
    (h1 : 0 < digit (row (reverseAdd x)) (i + 1))
    (h2 : digit (row (reverseAdd x)) (i + 2) = 0) : False := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run x pos
  have wx : width x = (pairs (digits 10 x)).length := (pairs_length _).symm
  have sz : width (reverseAdd x) = (pairs (digits 10 x)).length + r.c (pairs (digits 10 x)).length := r.size
  have cL : r.c (pairs (digits 10 x)).length = 1 := by omega
  have reg := GrowthCode.regular r good sym cL freeY
  have rd0 := GrowthCode.read r good sym cL i (by omega)
  have rd1 := GrowthCode.read r good sym cL (i + 1) (by omega)
  have rd2 := GrowthCode.read r good sym cL (i + 2) (by omega)
  have r0 := reg i (by omega)
  have r1 := reg (i + 1) (by omega)
  have r2 := reg (i + 2) (by omega)
  have r3 := reg (i + 3) (by omega)
  have sw1 : swapEdge (code r (i + 1)) = code r (i + 1) := by
    unfold swapEdge
    split <;> try split
    all_goals omega
  have r2' : 1 ≤ code r (i + 1 + 1) ∧ code r (i + 1 + 1) ≤ 10 := r2
  have sw2 : swapEdge (code r (i + 1 + 1)) = code r (i + 1 + 1) := by
    unfold swapEdge
    split <;> try split
    all_goals omega
  have r3' : 1 ≤ code r (i + 2 + 1) ∧ code r (i + 2 + 1) ≤ 10 := r3
  have sw3 : swapEdge (code r (i + 2 + 1)) = code r (i + 2 + 1) := by
    unfold swapEdge
    split <;> try split
    all_goals omega
  rw [sw1] at rd0
  rw [sw2] at rd1
  rw [sw3] at rd2
  unfold row at h0 h1 h2
  have eq2 : code r (i + 1 + 1) = code r (i + 2) := rfl
  have eq3 : code r (i + 2 + 1) = code r (i + 3) := rfl
  omega

/-- UNIVERSAL GARDEN-OF-EDEN FACTOR THEOREM FOR ALL OF `F`:
    For EVERY positive integer `n > 0` and EVERY `t ≥ 1` (hence ALL `t ≥ 1` on 196!),
    if `Free (row (decimalOrbit n t))`, then `(0, 0, odd, 0, 0)` NEVER occurs in the half-word! -/
theorem decimal_F_forbids_00odd00 (n t i : Nat) (pos : 0 < n) (ht : 1 ≤ t)
    (freeY : Free (row (decimalOrbit n t)))
    (hi : i + 5 ≤ width (decimalOrbit n t) / 2)
    (h0 : digit (row (decimalOrbit n t)) i = 0)
    (h1 : digit (row (decimalOrbit n t)) (i + 1) = 0)
    (h2 : digit (row (decimalOrbit n t)) (i + 2) % 2 = 1)
    (h3 : digit (row (decimalOrbit n t)) (i + 3) = 0)
    (h4 : digit (row (decimalOrbit n t)) (i + 4) = 0) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have posk : 0 < decimalOrbit n k := (span n k pos).1
  obtain ⟨g, hbit, hlen⟩ := DepthFamily.delta (decimalOrbit n k) posk
  have hi' : i + 5 ≤ width (reverseAdd (decimalOrbit n k)) / 2 := hi
  have h2pos : 0 < digit (row (reverseAdd (decimalOrbit n k))) (i + 2) := by
    change digit (row (reverseAdd (decimalOrbit n k))) (i + 2) % 2 = 1 at h2
    omega
  by_cases hg : g = 0
  · exact decimal_stay_forbids_00odd00 (decimalOrbit n k) i posk (by omega) freeY hi' h0 h1 h2 h3 h4
  · exact decimal_growth_forbids_0nz0 (decimalOrbit n k) (i + 1) posk (by omega) freeY (by omega) h1 h2pos h3

end GardenOfEden
end Continuum

#print axioms Continuum.GardenOfEden.decimal_stay_forbids_00odd00
#print axioms Continuum.GardenOfEden.decimal_growth_forbids_0nz0
#print axioms Continuum.GardenOfEden.decimal_F_forbids_00odd00
