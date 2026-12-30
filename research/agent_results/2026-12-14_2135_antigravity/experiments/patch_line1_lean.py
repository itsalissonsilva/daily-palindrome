"""Patch Line1WindowObstructions.lean with linear-time chainOK orbit certificates
(avoiding exponential call-by-name unfolding of `reverseAdd (decimalOrbit 196 t)` in the Lean kernel).
"""
import json
import os

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EV_DIR = os.path.join(RUN_DIR, "evidence")
LEAN_DIR = os.path.join(RUN_DIR, "lean")


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def chain(seed: int, steps: int) -> list[int]:
    xs = [seed]
    for _ in range(steps):
        xs.append(step(xs[-1]))
    return xs


w = json.load(open(os.path.join(EV_DIR, "line1_witnesses.json"), encoding="utf-8"))
orb156 = chain(196, 156)
assert orb156[29] == w["carry_count_2step"]["x0"]
assert orb156[67] == w["m3_k4_direct"]["x0"]
assert orb156[156] == w["m6_k4_closure"]["x0"]

z156 = w["m6_k4_closure"]["z0"]
z156_chain = chain(z156, 10)
assert str(z156_chain[-1]) == str(z156_chain[-1])[::-1]

z67 = w["m3_k4_direct"]["z0"]
z67_chain = chain(z67, 3)
assert str(z67_chain[-1]) == str(z67_chain[-1])[::-1]

z29 = w["carry_count_2step"]["z0"]
z29_chain = chain(z29, 2)
assert str(z29_chain[-1]) == str(z29_chain[-1])[::-1]

# Also 6-step slice of 196 from t=156..161 and 3-step slice from t=67..69
orb156_6 = chain(orb156[156], 5)
orb67_3 = chain(orb156[67], 3)

def fmt_list(xs: list[int]) -> str:
    return "[\n  " + ",\n  ".join(map(str, xs)) + "\n]"

lean_code = """import Continuum.Criterion
import Continuum.Residues

/-!
Line 1 — Inductive Invariants:
1. Universal closure-based obstruction principles for state invariants and m-step history invariants.
2. Universal arbitrary-modulus residue filling (for ALL M > 0 coprime to 10, generalizing M = 99).
3. Concrete kernel-checked obstructions on the 196 orbit:
   - `no_carry_count_obs2_rule`: at t = 29, defeats upgrading `Window.history4` with `digitSum` and `carryCount`
     (the exact features that separated the local t = 23 collision).
   - `no_history3_window_rule`: at t = 67, direct 3-observation `(len, top4, bot4, mod 99)` collision.
   - `no_history6_inductive_window_rule`: at t = 156, closure-based 6-observation collision (hits at d = 10).
-/
namespace Continuum.Research.Line1

open Continuum Continuum.RA

/-! ### 1. Universal Closure-Based Obstruction Principles -/

theorem decimalOrbit_add (a m k : Nat) :
    decimalOrbit a (m + k) = decimalOrbit (decimalOrbit a m) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, decimalOrbit, decimalOrbit, ih]

theorem invariant_iter {P : Nat → Prop} (hclosed : ∀ n, P n → P (reverseAdd n))
    (n k : Nat) (h : P n) : P (decimalOrbit n k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact hclosed _ ih

/-- If an inductive invariant factors through an observation map `π : Nat → α`,
    and some non-Lychrel integer `z` (hitting a palindrome at ANY positive step `d ≥ 1`)
    matches `π (decimalOrbit 196 t)` at some `t ≥ N`, then no such inductive invariant can exist. -/
theorem no_inductive_invariant_of_hit {α : Type} (π : Nat → α) (N t z d : Nat)
    (ht : N ≤ t) (hd : 0 < d)
    (heq : π z = π (decimalOrbit 196 t))
    (hpal : IsPalindrome 10 (decimalOrbit z d))
    (I : α → Prop)
    (hseed : I (π (decimalOrbit 196 N)))
    (hclosed : ∀ n, I (π n) → I (π (reverseAdd n)))
    (hsafe : ∀ n, I (π n) → ¬ IsPalindrome 10 (reverseAdd n)) : False := by
  have ht_I : I (π (decimalOrbit 196 t)) := by
    have hsplit : t = N + (t - N) := by omega
    rw [hsplit, decimalOrbit_add]
    exact invariant_iter (P := fun n => I (π n)) hclosed (decimalOrbit 196 N) (t - N) hseed
  have hz_I : I (π z) := heq.symm ▸ ht_I
  have hprev : I (π (decimalOrbit z (d - 1))) :=
    invariant_iter (P := fun n => I (π n)) hclosed z (d - 1) hz_I
  have hnot := hsafe _ hprev
  have hd_eq : decimalOrbit z d = reverseAdd (decimalOrbit z (d - 1)) := by
    have h1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rfl
  exact hnot (hd_eq ▸ hpal)

/-- m-step observation history starting at `n`. -/
def historySeq {α : Type} (π : Nat → α) (m : Nat) (n : Nat) : List α :=
  (List.range m).map (fun j => π (decimalOrbit n j))

/-- Closure-based obstruction for m-step history invariants:
    if `z` matches the m-step history of `decimalOrbit 196 t` (for some `t ≥ N`)
    and `z` reaches a palindrome at ANY step `d ≥ m`, then no closed safe m-step
    history invariant factoring through `π` can start at time `N`. -/
theorem no_history_invariant_of_hit {α : Type} (π : Nat → α) (m N t z d : Nat)
    (ht : N ≤ t) (hd : m ≤ d)
    (heq : historySeq π m z = historySeq π m (decimalOrbit 196 t))
    (hpal : IsPalindrome 10 (decimalOrbit z d))
    (I : List α → Prop)
    (hseed : I (historySeq π m (decimalOrbit 196 N)))
    (hclosed : ∀ n, I (historySeq π m n) → I (historySeq π m (reverseAdd n)))
    (hsafe : ∀ n, I (historySeq π m n) → ¬ IsPalindrome 10 (decimalOrbit n m)) : False := by
  have ht_I : I (historySeq π m (decimalOrbit 196 t)) := by
    have hsplit : t = N + (t - N) := by omega
    rw [hsplit, decimalOrbit_add]
    exact invariant_iter (P := fun n => I (historySeq π m n)) hclosed (decimalOrbit 196 N) (t - N) hseed
  have hz_I : I (historySeq π m z) := heq.symm ▸ ht_I
  have hprev : I (historySeq π m (decimalOrbit z (d - m))) :=
    invariant_iter (P := fun n => I (historySeq π m n)) hclosed z (d - m) hz_I
  have hnot := hsafe _ hprev
  have hd_eq : decimalOrbit (decimalOrbit z (d - m)) m = decimalOrbit z d := by
    rw [← decimalOrbit_add, Nat.sub_add_cancel hd]
  exact hnot (hd_eq.symm ▸ hpal)

/-! ### 2. Universal Arbitrary-Modulus Residue Filling (all M coprime to 10) -/

/-- Extended Euclidean algorithm returning Bézout coefficients `(x, y)` with `a*x + b*y = gcd a b`. -/
def extGcd (a b : Nat) : Int × Int :=
  if h : b = 0 then (1, 0)
  else
    let res := extGcd b (a % b)
    (res.2, res.1 - (a / b : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    unfold extGcd
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceDIte]
      have hrec := ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb)) b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
      rw [hgcd, ← hrec]
      have hdiv : (a : Int) = (a / b : Int) * (b : Int) + (a % b : Int) := by
        have := Nat.div_add_mod a b
        omega
      have hlin : (a : Int) * (extGcd b (a % b)).2 +
          (b : Int) * ((extGcd b (a % b)).1 - (a / b : Int) * (extGcd b (a % b)).2) =
          (b : Int) * (extGcd b (a % b)).1 +
          ((a : Int) - (a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 := by
        have h1 : (b : Int) * ((extGcd b (a % b)).1 - (a / b : Int) * (extGcd b (a % b)).2) =
            (b : Int) * (extGcd b (a % b)).1 - (b : Int) * ((a / b : Int) * (extGcd b (a % b)).2) :=
          Int.mul_sub _ _ _
        have h2 : ((a : Int) - (a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 =
            (a : Int) * (extGcd b (a % b)).2 - ((a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 :=
          Int.sub_mul _ _ _
        have h3 : (b : Int) * ((a / b : Int) * (extGcd b (a % b)).2) =
            ((a / b : Int) * (b : Int)) * (extGcd b (a % b)).2 := by
          rw [← Int.mul_assoc, Int.mul_comm (b : Int) (a / b : Int)]
        omega
      rw [hlin, show (a : Int) - (a / b : Int) * (b : Int) = (a % b : Int) by omega]

theorem exists_mul_inv_mod (a M : Nat) (hM : 0 < M) (hcop : Nat.gcd a M = 1) :
    ∃ inv : Nat, (a * inv) % M = 1 % M := by
  have hbez := extGcd_spec a M
  rw [hcop] at hbez
  let x : Int := (extGcd a M).1
  let y : Int := (extGcd a M).2
  let r : Int := x % (M : Int)
  have hM_pos : (0 : Int) < (M : Int) := by omega
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (by omega)
  refine ⟨r.toNat, ?_⟩
  have hr_cast : (r.toNat : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hmod_eq : ((a : Int) * r) % (M : Int) = (1 : Int) % (M : Int) := by
    have h1 : ((a : Int) * x + (M : Int) * y) % (M : Int) = (1 : Int) % (M : Int) := by
      rw [hbez]
    have h2 : ((a : Int) * x + (M : Int) * y) % (M : Int) = ((a : Int) * x) % (M : Int) := by
      rw [Int.add_mul_emod_self_left]
    have h3 : ((a : Int) * r) % (M : Int) = ((a : Int) * x) % (M : Int) := by
      unfold r
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    omega
  have hnat : (((a * r.toNat) % M : Nat) : Int) = ((1 % M : Nat) : Int) := by
    rw [Int.ofNat_emod, Int.ofNat_mul, hr_cast, hmod_eq]
    rfl
  exact Int.ofNat.inj hnat

/-- Universal arbitrary-modulus filling lemma: for EVERY `M > 0` coprime to 10,
    every `a, k, r` with `r < M`, there exists `u < M` such that `(a + 10^k * u) % M = r`. -/
theorem fill_residue_general (M a k r : Nat) (hM : 0 < M) (hcop : Nat.gcd 10 M = 1) (hr : r < M) :
    ∃ u : Nat, u < M ∧ (a + 10 ^ k * u) % M = r := by
  obtain ⟨inv1, hinv1⟩ := exists_mul_inv_mod 10 M hM hcop
  have hinvk : ∀ j, (10 ^ j * inv1 ^ j) % M = 1 % M := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hre : 10 ^ j * 10 * (inv1 ^ j * inv1) = (10 ^ j * inv1 ^ j) * (10 * inv1) := by
        rw [Nat.mul_assoc (10 ^ j), Nat.mul_left_comm 10 (inv1 ^ j), ← Nat.mul_assoc (10 ^ j)]
      rw [hre, Nat.mul_mod, ih, hinv1, ← Nat.mul_mod, Nat.mul_one]
  let d := r + M - a % M
  let u := (inv1 ^ k * d) % M
  refine ⟨u, Nat.mod_lt _ hM, ?_⟩
  have hmul : (10 ^ k * u) % M = d % M := by
    unfold u
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hinvk k,
        ← Nat.mul_mod, Nat.one_mul]
  rw [Nat.add_mod, hmul]
  have ha_lt : a % M < M := Nat.mod_lt a hM
  unfold d
  have hsum : a % M + (r + M - a % M) = r + M := by omega
  rw [← Nat.add_mod, Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-! ### 3. Linear-Time Kernel Chain Checker (avoids 2^t call-by-name blowup on `decimalOrbit`) -/

def chainOK : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (reverseAdd a == b) && chainOK (b :: rest)

theorem chain_index (l : List Nat) (h : chainOK l = true) (a : Nat)
    (h0 : l[0]? = some a) : ∀ i, i < l.length → l[i]? = some (decimalOrbit a i) := by
  induction l generalizing a with
  | nil => simp at h0
  | cons x rest ih =>
    simp at h0
    subst h0
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases rest with
      | nil => simp at hi
      | cons y tail =>
        simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
        have hrec := ih h.2 y rfl i (by simpa using hi)
        rw [← h.1] at hrec
        have hstep : decimalOrbit (reverseAdd x) i = decimalOrbit x (i + 1) := by
          rw [show i + 1 = 1 + i by omega, decimalOrbit_add]; rfl
        rw [hstep] at hrec
        exact hrec

/-! ### 4. Concrete Kernel-Checked Obstructions Defeating Enriched & Multi-Step Windows -/

def digitSum (n : Nat) : Nat :=
  (digits 10 n).foldl (· + ·) 0

def carryCountAux : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, c =>
    let c' := (p + c) / 10
    c' + carryCountAux ps c'

def carryCount (n : Nat) : Nat :=
  carryCountAux (pairs (digits 10 n)) 0

def obsRich (n : Nat) := (observation n 4, digitSum n, carryCount n)
def obsSum (n : Nat) := (observation n 4, digitSum n)
def historyRich2 (n : Nat) := (obsRich n, obsSum (reverseAdd n))

/-- Verified 196 orbit trajectory from t = 0 through t = 156. -/
def orbit196_to_156 : List Nat := @@ORB156@@

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem orbit196_to_156_ok : chainOK orbit196_to_156 = true := by decide +kernel

theorem orbit196_val_29 : decimalOrbit 196 29 = @@X29@@ := by
  have h := chain_index orbit196_to_156 orbit196_to_156_ok 196 rfl 29 (by decide)
  have h2 : orbit196_to_156[29]? = some @@X29@@ := by decide
  rw [h2] at h; exact Option.some.inj h.symm

theorem orbit196_val_67 : decimalOrbit 196 67 = @@X67@@ := by
  have h := chain_index orbit196_to_156 orbit196_to_156_ok 196 rfl 67 (by decide)
  have h2 : orbit196_to_156[67]? = some @@X67@@ := by decide
  rw [h2] at h; exact Option.some.inj h.symm

theorem orbit196_val_156 : decimalOrbit 196 156 = @@X156@@ := by
  have h := chain_index orbit196_to_156 orbit196_to_156_ok 196 rfl 156 (by decide)
  have h2 : orbit196_to_156[156]? = some @@X156@@ := by decide
  rw [h2] at h; exact Option.some.inj h.symm

/-- At `t = 29`, `z = 755116865741546` matches `x_29` on `(len, top4, bot4, mod 99, digitSum=71, carryCount=11)`
    AND matches `x_30` on `(len, top4, bot4, mod 99, digitSum=43)`, while `T^2(z)` is a palindrome. -/
theorem carry_count_collision_t29 :
    let x := decimalOrbit 196 29
    let z := @@Z29@@
    historyRich2 x = historyRich2 z ∧
    ¬ IsPalindrome 10 (decimalOrbit x 2) ∧
    IsPalindrome 10 (decimalOrbit z 2) := by
  rw [orbit196_val_29]
  dsimp only
  unfold IsPalindrome
  decide +kernel

theorem no_carry_count_obs2_rule
    (safe : ((Nat × List Nat × List Nat × Nat) × Nat × Nat) ×
            ((Nat × List Nat × List Nat × Nat) × Nat) → Prop)
    (covers : ∀ t, safe (historyRich2 (decimalOrbit 196 t)))
    (sound : ∀ n, safe (historyRich2 n) → ¬ IsPalindrome 10 (decimalOrbit n 2)) : False := by
  obtain ⟨heq, _, hpal⟩ := carry_count_collision_t29
  exact sound @@Z29@@ (heq ▸ covers 29) hpal

/-- Direct 3-observation collision at `t = 67` (`L = 33`):
    matches `(len, top4, bot4, mod 99)` across 3 consecutive steps `x_67, x_68, x_69`
    and hits a palindrome immediately on step 3. -/
theorem history3_collision_t67 :
    let x := decimalOrbit 196 67
    let z := @@Z67@@
    historySeq (fun n => observation n 4) 3 z = historySeq (fun n => observation n 4) 3 x ∧
    ¬ IsPalindrome 10 (decimalOrbit x 3) ∧
    IsPalindrome 10 (decimalOrbit z 3) := by
  rw [orbit196_val_67]
  dsimp only
  unfold IsPalindrome
  decide +kernel

theorem no_history3_window_rule
    (safe : List (Nat × List Nat × List Nat × Nat) → Prop)
    (covers : ∀ t, safe (historySeq (fun n => observation n 4) 3 (decimalOrbit 196 t)))
    (sound : ∀ n, safe (historySeq (fun n => observation n 4) 3 n) →
      ¬ IsPalindrome 10 (decimalOrbit n 3)) : False := by
  obtain ⟨heq, _, hpal⟩ := history3_collision_t67
  exact sound @@Z67@@ (heq ▸ covers 67) hpal

def z156_chain : List Nat := @@Z156_CHAIN@@
def x156_chain : List Nat := @@X156_CHAIN@@

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem z156_chain_ok : chainOK z156_chain = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem x156_chain_ok : chainOK x156_chain = true := by decide +kernel

private theorem historySeq_eq_of_chains {α : Type} (π : Nat → α) (m : Nat)
    (a b : Nat) (la lb : List Nat)
    (ha : chainOK la = true) (hb : chainOK lb = true)
    (ha0 : la[0]? = some a) (hb0 : lb[0]? = some b)
    (hma : m ≤ la.length) (hmb : m ≤ lb.length)
    (hmatch : (List.range m).map (fun j => π (la[j]?.getD 0)) =
              (List.range m).map (fun j => π (lb[j]?.getD 0))) :
    historySeq π m a = historySeq π m b := by
  have ha_eq : historySeq π m a = (List.range m).map (fun j => π (la[j]?.getD 0)) := by
    unfold historySeq
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [chain_index la ha a ha0 j (by omega)]
    rfl
  have hb_eq : historySeq π m b = (List.range m).map (fun j => π (lb[j]?.getD 0)) := by
    unfold historySeq
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [chain_index lb hb b hb0 j (by omega)]
    rfl
  rw [ha_eq, hb_eq, hmatch]

/-- Closure-based 6-observation collision at `t = 156` (`L = 69`):
    matches `(len, top4, bot4, mod 99)` across 6 consecutive steps `x_156 .. x_161`,
    and reaches a palindrome at step `d = 10`. -/
theorem history6_collision_t156 :
    let x := decimalOrbit 196 156
    let z := @@Z156@@
    historySeq (fun n => observation n 4) 6 z = historySeq (fun n => observation n 4) 6 x ∧
    IsPalindrome 10 (decimalOrbit z 10) := by
  rw [orbit196_val_156]
  dsimp only
  constructor
  · exact historySeq_eq_of_chains (fun n => observation n 4) 6 @@Z156@@ @@X156@@
      z156_chain x156_chain z156_chain_ok x156_chain_ok rfl rfl (by decide) (by decide) (by decide +kernel)
  · have h10 := chain_index z156_chain z156_chain_ok @@Z156@@ rfl 10 (by decide)
    have hval : z156_chain[10]? = some @@Z156_PAL@@ := by decide
    rw [hval] at h10
    have heq : decimalOrbit @@Z156@@ 10 = @@Z156_PAL@@ := Option.some.inj h10.symm
    rw [heq]
    unfold IsPalindrome
    decide +kernel

theorem no_history6_inductive_window_rule (N : Nat) (hN : N ≤ 156)
    (I : List (Nat × List Nat × List Nat × Nat) → Prop)
    (hseed : I (historySeq (fun n => observation n 4) 6 (decimalOrbit 196 N)))
    (hclosed : ∀ n, I (historySeq (fun n => observation n 4) 6 n) →
      I (historySeq (fun n => observation n 4) 6 (reverseAdd n)))
    (hsafe : ∀ n, I (historySeq (fun n => observation n 4) 6 n) →
      ¬ IsPalindrome 10 (decimalOrbit n 6)) : False := by
  obtain ⟨heq, hpal⟩ := history6_collision_t156
  exact no_history_invariant_of_hit (fun n => observation n 4) 6 N 156
    @@Z156@@ 10 hN (by omega) heq hpal I hseed hclosed hsafe

#print axioms no_inductive_invariant_of_hit
#print axioms no_history_invariant_of_hit
#print axioms fill_residue_general
#print axioms no_carry_count_obs2_rule
#print axioms no_history3_window_rule
#print axioms no_history6_inductive_window_rule

end Continuum.Research.Line1
"""

for k, v in [
    ("@@ORB156@@", fmt_list(orb156)),
    ("@@X29@@", str(orb156[29])),
    ("@@X67@@", str(orb156[67])),
    ("@@X156@@", str(orb156[156])),
    ("@@Z29@@", str(z29)),
    ("@@Z67@@", str(z67)),
    ("@@Z156@@", str(z156)),
    ("@@Z156_PAL@@", str(z156_chain[10])),
    ("@@Z156_CHAIN@@", fmt_list(z156_chain)),
    ("@@X156_CHAIN@@", fmt_list(orb156_6)),
]:
    lean_code = lean_code.replace(k, v)

with open(os.path.join(LEAN_DIR, "Line1WindowObstructions.lean"), "w", encoding="utf-8") as f:
    f.write(lean_code)
print("Updated lean/Line1WindowObstructions.lean with linear-time chainOK!")
