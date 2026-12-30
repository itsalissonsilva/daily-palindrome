import Continuum.WidthReturn
import Continuum.GrowthCode

namespace Continuum
open RA EnergySearch FoldInverse GrowthCode WidthReturn

namespace GrowthCodeReduction

/-- Two runs on the same input row from the same starting carry have identical carry bits. -/
theorem run_c_unique {p y₁ y₂ : List Nat} (r₁ : Run p y₁ 0) (r₂ : Run p y₂ 0) :
    ∀ i ≤ p.length, r₁.c i = r₂.c i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact r₁.init.trans r₂.init.symm
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have c1 := r₁.col i (by omega)
    have c2 := r₂.col i (by omega)
    have b1 := r₁.bound i (by omega)
    have b2 := r₂.bound i (by omega)
    omega

/-- Equal mirror-sum rows imply equal width, equal next integer, and identical future iterates. -/
theorem row_eq_implies_same_future {y₁ y₂ : Nat}
    (heq : row y₁ = row y₂) :
    width y₁ = width y₂ ∧
    reverseAdd y₁ = reverseAdd y₂ ∧
    (∀ j, 0 < j → decimalOrbit y₁ j = decimalOrbit y₂ j) := by
  have hw : width y₁ = width y₂ := by
    unfold width
    rw [← pairs_length (digits 10 y₁), ← pairs_length (digits 10 y₂)]
    exact congrArg List.length heq
  have hnext : reverseAdd y₁ = reverseAdd y₂ := by
    have h1 := decimal_mirror_add_correct y₁
    have h2 := decimal_mirror_add_correct y₂
    rw [add_val, Nat.add_zero] at h1 h2
    change val (row y₁) = reverseAdd y₁ at h1
    change val (row y₂) = reverseAdd y₂ at h2
    rw [← h1, ← h2, heq]
  have horb_succ : ∀ k, decimalOrbit y₁ (k + 1) = decimalOrbit y₂ (k + 1) := by
    intro k
    induction k with
    | zero => exact hnext
    | succ k ih => exact congrArg reverseAdd ih
  have horb : ∀ j, 0 < j → decimalOrbit y₁ j = decimalOrbit y₂ j := by
    intro j hj
    cases j with
    | zero => omega
    | succ k => exact horb_succ k
  exact ⟨hw, hnext, horb⟩

/-- Equal input lists imply identical growth codes for any canonical runs. -/
theorem code_eq_of_run_eq {p₁ p₂ y₁ y₂ : List Nat} (heq : p₁ = p₂)
    (r₁ : Run p₁ y₁ 0) (r₂ : Run p₂ y₂ 0) :
    ∀ i ≤ p₁.length, code r₁ i = code r₂ i := by
  subst heq
  have hc := run_c_unique r₁ r₂
  intro i hi
  cases i with
  | zero => rfl
  | succ j =>
    simp only [code]
    rw [hc (j + 1) hi, hc (p₁.length - j) (by omega)]

/-- Equal length and equal full ordered growth codes at two genuine growth inputs
    imply identical post-growth mirror-sum rows. -/
theorem growth_code_determines_post_row {x₁ x₂ : Nat}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hg₁ : Grows x₁) (hg₂ : Grows x₂)
    (r₁ : Run (row x₁) (digits 10 (reverseAdd x₁)) 0)
    (r₂ : Run (row x₂) (digits 10 (reverseAdd x₂)) 0)
    (hlen : width x₁ = width x₂)
    (hcode : ∀ i ≤ width x₁, code r₁ i = code r₂ i) :
    row (reverseAdd x₁) = row (reverseAdd x₂) := by
  obtain ⟨_, good₁, sym₁, pos₁⟩ := real_run x₁ hx₁
  obtain ⟨_, good₂, sym₂, pos₂⟩ := real_run x₂ hx₂
  have lp₁ : (row x₁).length = width x₁ := pairs_length (digits 10 x₁)
  have lp₂ : (row x₂).length = width x₂ := pairs_length (digits 10 x₂)
  have hpos₁ : 0 < width x₁ := by
    change 0 < (row x₁).length at pos₁
    omega
  have hrc₁ : r₁.c (row x₁).length = 1 := by
    have hs := r₁.size
    have hb := r₁.bit (row x₁).length
    unfold Grows width at hg₁
    unfold width at lp₁
    omega
  have hrc₂ : r₂.c (row x₂).length = 1 := by
    have hs := r₂.size
    have hb := r₂.bit (row x₂).length
    unfold Grows width at hg₂
    unfold width at lp₂
    omega
  have ly₁ : (row (reverseAdd x₁)).length = width x₁ + 1 := by
    unfold row
    rw [pairs_length]
    exact hg₁
  have ly₂ : (row (reverseAdd x₂)).length = width x₂ + 1 := by
    unfold row
    rw [pairs_length]
    exact hg₂
  have lsame : (row (reverseAdd x₁)).length = (row (reverseAdd x₂)).length := by omega
  apply List.ext_getElem lsame
  intro i hi₁ hi₂
  rw [← get _ _ hi₁, ← get _ _ hi₂]
  by_cases hlt : i < width x₁
  · have a := GrowthCode.read r₁ good₁ sym₁ hrc₁ i (by omega)
    have b := GrowthCode.read r₂ good₂ sym₂ hrc₂ i (by omega)
    have c0 := hcode i (by omega)
    have c1 := hcode (i + 1) (by omega)
    change digit (row (reverseAdd x₁)) i + 2 = code r₁ i + swapEdge (code r₁ (i + 1)) at a
    change digit (row (reverseAdd x₂)) i + 2 = code r₂ i + swapEdge (code r₂ (i + 1)) at b
    rw [c0, c1] at a
    omega
  · -- Last position i = width x₁ equals position 0 by mirror-sum symmetry.
    have hi_eq : i = width x₁ := by omega
    have py₁ : 0 < reverseAdd x₁ := by unfold reverseAdd; omega
    have py₂ : 0 < reverseAdd x₂ := by unfold reverseAdd; omega
    obtain ⟨_, _, symy₁, _⟩ := real_run (reverseAdd x₁) py₁
    obtain ⟨_, _, symy₂, _⟩ := real_run (reverseAdd x₂) py₂
    have s1 := symy₁ i hi₁
    have s2 := symy₂ i hi₂
    have z1 : (row (reverseAdd x₁)).length - 1 - i = 0 := by omega
    have z2 : (row (reverseAdd x₂)).length - 1 - i = 0 := by omega
    change digit (row (reverseAdd x₁)) i = digit (row (reverseAdd x₁)) ((row (reverseAdd x₁)).length - 1 - i) at s1
    change digit (row (reverseAdd x₂)) i = digit (row (reverseAdd x₂)) ((row (reverseAdd x₂)).length - 1 - i) at s2
    rw [z1] at s1
    rw [z2] at s2
    have a0 := GrowthCode.read r₁ good₁ sym₁ hrc₁ 0 (by omega)
    have b0 := GrowthCode.read r₂ good₂ sym₂ hrc₂ 0 (by omega)
    have c0 := hcode 0 (by omega)
    have c1 := hcode 1 (by omega)
    change digit (row (reverseAdd x₁)) 0 + 2 = code r₁ 0 + swapEdge (code r₁ 1) at a0
    change digit (row (reverseAdd x₂)) 0 + 2 = code r₂ 0 + swapEdge (code r₂ 1) at b0
    rw [c0, c1] at a0
    omega

/-- First Lemma (§2): Equal length and equal full ordered growth codes at two genuine
    growth inputs imply identical post-growth rows, identical stay count, identical
    block safety (and endpoint test), identical next checkpoint row, and identical
    next checkpoint growth code — covering consecutive growths (k = 0) when z₁ ≠ z₂. -/
theorem growth_code_determines_block {x₁ x₂ k₁ k₂ z₁ z₂ : Nat}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (b₁ : Block x₁ k₁ z₁) (b₂ : Block x₂ k₂ z₂)
    (r₁ : Run (row x₁) (digits 10 (reverseAdd x₁)) 0)
    (r₂ : Run (row x₂) (digits 10 (reverseAdd x₂)) 0)
    (hlen : width x₁ = width x₂)
    (hcode : ∀ i ≤ width x₁, code r₁ i = code r₂ i) :
    row (reverseAdd x₁) = row (reverseAdd x₂) ∧
    k₁ = k₂ ∧
    (Safe (reverseAdd x₁) k₁ ↔ Safe (reverseAdd x₂) k₂) ∧
    (Test (reverseAdd x₁) k₁ z₁ ↔ Test (reverseAdd x₂) k₂ z₂) ∧
    row z₁ = row z₂ ∧
    width z₁ = width z₂ ∧
    (∀ (rz₁ : Run (row z₁) (digits 10 (reverseAdd z₁)) 0)
       (rz₂ : Run (row z₂) (digits 10 (reverseAdd z₂)) 0)
       (i : Nat), i ≤ width z₁ → code rz₁ i = code rz₂ i) := by
  have hy₁ : 0 < reverseAdd x₁ := by unfold reverseAdd; omega
  have hy₂ : 0 < reverseAdd x₂ := by unfold reverseAdd; omega
  have hpost := growth_code_determines_post_row hx₁ hx₂ b₁.1 b₂.1 r₁ r₂ hlen hcode
  obtain ⟨hwy, hny, horb⟩ := row_eq_implies_same_future hpost
  have step_w_eq : ∀ j, width (decimalOrbit (reverseAdd x₁) j) =
      width (decimalOrbit (reverseAdd x₂) j) := by
    intro j
    cases j with
    | zero => exact hwy
    | succ m => exact congrArg width (horb (m + 1) (by omega))
  have step_row_eq : ∀ j, row (decimalOrbit (reverseAdd x₁) j) =
      row (decimalOrbit (reverseAdd x₂) j) := by
    intro j
    cases j with
    | zero => exact hpost
    | succ m => exact congrArg row (horb (m + 1) (by omega))
  have step_grows_iff : ∀ j, Grows (decimalOrbit (reverseAdd x₁) j) ↔
      Grows (decimalOrbit (reverseAdd x₂) j) := by
    intro j
    unfold Grows
    change width (decimalOrbit (reverseAdd x₁) (j + 1)) = width (decimalOrbit (reverseAdd x₁) j) + 1 ↔
      width (decimalOrbit (reverseAdd x₂) (j + 1)) = width (decimalOrbit (reverseAdd x₂) j) + 1
    rw [step_w_eq (j + 1), step_w_eq j]
  have hk : k₁ = k₂ := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hst := b₂.2.1 k₁ hlt
      have hg := (step_grows_iff k₁).mp (b₁.2.2.1 ▸ b₁.2.2.2)
      unfold Grows at hg
      change width (decimalOrbit (reverseAdd x₂) (k₁ + 1)) =
        width (decimalOrbit (reverseAdd x₂) k₁) + 1 at hg
      omega
    · have hst := b₁.2.1 k₂ hgt
      have hg := (step_grows_iff k₂).mpr (b₂.2.2.1 ▸ b₂.2.2.2)
      unfold Grows at hg
      change width (decimalOrbit (reverseAdd x₁) (k₂ + 1)) =
        width (decimalOrbit (reverseAdd x₁) k₂) + 1 at hg
      omega
  subst hk
  have hsafe : Safe (reverseAdd x₁) k₁ ↔ Safe (reverseAdd x₂) k₁ := by
    unfold Safe
    constructor
    · intro hs i hi
      rw [← step_row_eq i]
      exact hs i hi
    · intro hs i hi
      rw [step_row_eq i]
      exact hs i hi
  have htest : Test (reverseAdd x₁) k₁ z₁ ↔ Test (reverseAdd x₂) k₁ z₂ := by
    obtain ⟨_, _, hlim₁⟩ := block_size x₁ k₁ z₁ hx₁ b₁
    obtain ⟨_, _, hlim₂⟩ := block_size x₂ k₁ z₂ hx₂ b₂
    rw [b₁.2.2.1, b₂.2.2.1,
      decimal_endpoint_test (reverseAdd x₁) k₁ hy₁ b₁.2.1 hlim₁,
      decimal_endpoint_test (reverseAdd x₂) k₁ hy₂ b₂.2.1 hlim₂]
    exact hsafe
  have hzrow : row z₁ = row z₂ := by
    rw [b₁.2.2.1, b₂.2.2.1]
    exact step_row_eq k₁
  have hzw : width z₁ = width z₂ := by
    rw [b₁.2.2.1, b₂.2.2.1]
    exact step_w_eq k₁
  have hzcode : ∀ (rz₁ : Run (row z₁) (digits 10 (reverseAdd z₁)) 0)
      (rz₂ : Run (row z₂) (digits 10 (reverseAdd z₂)) 0)
      (i : Nat), i ≤ width z₁ → code rz₁ i = code rz₂ i := by
    intro rz₁ rz₂ i hi
    have hlenz : (row z₁).length = width z₁ := pairs_length (digits 10 z₁)
    exact code_eq_of_run_eq hzrow rz₁ rz₂ i (by omega)
  exact ⟨hpost, rfl, hsafe, htest, hzrow, hzw, hzcode⟩

/-- Helper over abstract n so omega never inspects concrete large orbits. -/
theorem grows_of_large_outer (n : Nat) (hn : 0 < n) (h : 10 ≤ outer n) : Grows n := by
  obtain ⟨⟨r⟩, _, sym, pos⟩ := real_run n hn
  unfold Grows width
  unfold outer at h
  rw [← pairs_length (digits 10 n)]
  generalize hp : pairs (digits 10 n) = p at *
  have size := r.size
  have bit := r.bit p.length
  have hi := r.col (p.length - 1) (by omega)
  have top := r.bound (p.length - 1) (by omega)
  have sy := sym 0 pos
  rw [Nat.sub_zero] at sy
  rw [← sy, show p.length - 1 + 1 = p.length by omega] at hi
  omega

/-- Pure growth-code closure bridge to 196 avoidance from step 2115:
    if a predicate J(t, w, u) on time, width, and canonical growth code holds at
    (2115, 882, code(x_2115)), implies Test on every legal block, and is preserved
    by every legal block's next checkpoint code, then 196 never hits a palindrome. -/
theorem avoidance_from_2115_via_code
    (J : Nat → Nat → (Nat → Nat) → Prop)
    (base : ∀ (r : Run (row (decimalOrbit 196 2115))
                      (digits 10 (reverseAdd (decimalOrbit 196 2115))) 0),
            J 2115 (width (decimalOrbit 196 2115)) (code r))
    (closed : ∀ t x k z, 0 < x → Block x k z →
      ∀ (rx : Run (row x) (digits 10 (reverseAdd x)) 0)
        (rz : Run (row z) (digits 10 (reverseAdd z)) 0),
        J t (width x) (code rx) →
        Test (reverseAdd x) k z ∧ J (t + 1 + k) (width z) (code rz)) :
    ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  let I : Nat → Nat → Prop := fun t x =>
    ∃ (r : Run (row x) (digits 10 (reverseAdd x)) 0), J t (width x) (code r)
  have hbase : I 2115 (decimalOrbit 196 2115) := by
    obtain ⟨⟨r⟩, _, _, _⟩ := real_run (decimalOrbit 196 2115) (span 196 2115 (by decide)).1
    exact ⟨r, base r⟩
  have hclosed : Closed I := by
    intro t x k z hx ⟨rx, hjx⟩ hb
    obtain ⟨hzpos, _, _⟩ := block_size x k z hx hb
    obtain ⟨⟨rz⟩, _, _, _⟩ := real_run z hzpos
    obtain ⟨htest, hjz⟩ := closed t x k z hx hb rx rz hjx
    exact ⟨htest, rz, hjz⟩
  have hg2115 : Grows (decimalOrbit 196 2115) := by
    apply grows_of_large_outer _ (span 196 2115 (by decide)).1
    rw [FirstDepth.at2115.2]
    decide
  intro t pt pal
  obtain ⟨d, f⟩ := FirstDepth.first_of_hit t pt pal
  have hd := (decimal_first_depth d f).1
  have safe := all_safe I hclosed (d - 2115) 2115 _ (span 196 2115 (by decide)).1 hg2115 hbase
  rw [shift, show 2115 + (d - 2115) = d by omega] at safe
  exact safe f.1

end GrowthCodeReduction

#print axioms GrowthCodeReduction.growth_code_determines_block
#print axioms GrowthCodeReduction.avoidance_from_2115_via_code

end Continuum
