import Continuum.Criterion

namespace Continuum
open RA
namespace CarryAlias

/-- Replacement sum with the same two outgoing carries, threshold and residue. -/
def replace (p a b : Nat) :=
  if 10 ≤ p then 10 + (p-10)%4
  else if p = 9 ∧ 0 < a+b then 9
  else if 0 < p ∧ p%4 = 0 ∧ a+b ≤ 1 then 4
  else p%4

def compatible (p q a b : Nat) : Prop :=
  q ≤ 18 ∧ (10 ≤ p ↔ 10 ≤ q) ∧ p%4 = q%4 ∧
  (0 < p → a+b ≤ 1 → 0 < q) ∧
  (p+a)/10 = (q+a)/10 ∧ (p+b)/10 = (q+b)/10 ∧
  (q+a)%10 + (q+b)%10 < 10

instance (p q a b : Nat) : Decidable (compatible p q a b) := by
  unfold compatible
  infer_instance

theorem local_rule (p a b : Nat) (hp : p ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) :
    compatible p (replace p a b) a b := by
  have table : ∀ x : Fin 19, ∀ u v : Fin 2,
      compatible x.val (replace x.val u.val v.val) u.val v.val := by decide +kernel
  exact table ⟨p,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩

def mate (w i : Nat) := w-1-i

/-- An ordered mirror-sum word, including both copies of each pair. -/
def Legal (w : Nat) (q : Nat → Nat) : Prop :=
  0 < w ∧ 0 < q 0 ∧ ∀ i < w,
    q i ≤ 18 ∧ q i = q (mate w i) ∧ (mate w i = i → q i % 2 = 0)

def sameTrace (w : Nat) (p q c : Nat → Nat) : Prop :=
  ∀ i < w, (10 ≤ p i ↔ 10 ≤ q i) ∧ p i % 4 = q i % 4 ∧
    (q i+c i)/10 = c (i+1)

def emitsFree (w : Nat) (q c : Nat → Nat) : Prop :=
  ∀ i < w, (q i+c i)%10 + (q (mate w i)+c (mate w i))%10 < 10

end CarryAlias
open CarryAlias

/-- A non-growing step always has a legal comparison word with exactly the
    same carries and column observations whose successor is carry-free. -/
theorem decimal_carry_alias {w : Nat} {p c : Nat → Nat}
    (ok : Legal w p) (init : c 0 = 0) (same : c w = 0)
    (bit : ∀ i, c i ≤ 1) (run : ∀ i < w, (p i+c i)/10 = c (i+1)) :
    ∃ q, Legal w q ∧ sameTrace w p q c ∧ c w = 0 ∧ emitsFree w q c := by
  let q := fun i => CarryAlias.replace (p i) (c i) (c (mate w i))
  have h (i : Nat) (lt : i < w) : compatible (p i) (q i) (c i) (c (mate w i)) :=
    local_rule _ _ _ (ok.2.2 i lt).1 (bit _) (bit _)
  have sym (i : Nat) (lt : i < w) : q i = q (mate w i) := by
    have inv : mate w (mate w i) = i := by unfold mate; omega
    dsimp only [q]
    rw [inv,← (ok.2.2 i lt).2.1]
    unfold CarryAlias.replace
    rw [Nat.add_comm (c i)]
  refine ⟨q,⟨ok.1,?_,?_⟩,?_,same,?_⟩
  · exact (h 0 ok.1).2.2.2.1 ok.2.1 (by have := bit (mate w 0); omega)
  · intro i hi
    refine ⟨(h i hi).1,sym i hi,?_⟩
    intro eq
    have := (ok.2.2 i hi).2.2 eq
    have := (h i hi).2.2.1
    omega
  · intro i hi
    exact ⟨(h i hi).2.1,(h i hi).2.2.1,(h i hi).2.2.2.2.1.symm.trans (run i hi)⟩
  · intro i hi
    rw [← sym i hi]
    exact (h i hi).2.2.2.2.2.2

end Continuum
