import Continuum.ReverseCost

namespace Continuum
open RA EnergySearch FoldInverse
namespace WidthReturn

def Covered (r m : Nat) :=
  ∀ j < r, ∃ i, dec m i / 2^j % 2 = 1

theorem bit_exists (b : Nat) (hb : Below b 2) (nz : b ≠ 0) :
    ∃ i, dec b i = 1 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have h := hb 0
    rw [dec] at h
    by_cases p : b%10 = 1
    · exact ⟨0,p⟩
    obtain ⟨i,hi⟩ := ih (b/10) (by omega) (fun j => hb (j+1)) (by omega)
    exact ⟨i+1,hi⟩

theorem pack_dec (m b : Nat) (hm : Below m 4) (hb : Below b 2) (i : Nat) :
    dec (2*m+b) i = 2*dec m i + dec b i := by
  induction i generalizing m b with
  | zero =>
    have a := hm 0
    have c := hb 0
    simp only [dec] at *
    omega
  | succ i ih =>
    have a := hm 0
    have c := hb 0
    rw [dec] at a c
    rw [dec,dec,dec,show (2*m+b)/10 = 2*(m/10)+b/10 by omega]
    exact ih _ _ (fun j => hm (j+1)) (fun j => hb (j+1))

theorem pack (m b r : Nat) (small : r < 3) (hm : Below m (2^r)) (hb : Below b 2) :
    Below (2*m+b) (2^(r+1)) ∧
    (Covered (r+1) (2*m+b) ↔ Covered r m ∧ b ≠ 0) := by
  have lim : 2^r ≤ 4 := by
    have : ∀ j : Fin 3, 2^j.val ≤ (4 : Nat) := by decide
    exact this ⟨r,small⟩
  have h := pack_dec m b (fun i => Nat.lt_of_lt_of_le (hm i) lim) hb
  have lift (i j : Nat) : dec (2*m+b) i / 2^(j+1) = dec m i / 2^j := by
    rw [h,Nat.pow_succ,Nat.mul_comm (2^j),← Nat.div_div_eq_div_mul,
      show (2*dec m i+dec b i)/2 = dec m i by have := hb i; omega]
  constructor
  · intro i
    rw [h,Nat.pow_succ]
    have := hm i
    have := hb i
    omega
  constructor
  · intro all
    constructor
    · intro j hj
      obtain ⟨i,t⟩ := all (j+1) (by omega)
      exact ⟨i,by rwa [lift] at t⟩
    · intro z
      obtain ⟨i,t⟩ := all 0 (by omega)
      rw [h,z,Nat.pow_zero,Nat.div_one] at t
      have := zeroBelow 1 (by decide) i
      omega
  · rintro ⟨prev,nz⟩ (_|j) hj
    · obtain ⟨i,t⟩ := bit_exists b hb nz
      exact ⟨i,by rw [h,t,Nat.pow_zero,Nat.div_one]; omega⟩
    · obtain ⟨i,t⟩ := prev j (by omega)
      exact ⟨i,by rw [lift]; exact t⟩

def Stays (y k : Nat) := ∀ i < k,
  width (decimalOrbit y (i+1)) = width (decimalOrbit y i)

def Safe (y k : Nat) := ∀ i < k, ¬ Free (row (decimalOrbit y i))

theorem extend_safe (y k : Nat) :
    Safe y (k+1) ↔ Safe y k ∧ ¬ Free (row (decimalOrbit y k)) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),h k (by omega)⟩
  · rintro ⟨h,t⟩ i hi
    by_cases e : i = k
    · exact e.symm ▸ t
    exact h i (by omega)

theorem packed (y d : Nat) (pos : 0 < y) (st : Stays y d) (le : d ≤ 3) :
    ∃ m, 10*reverseAdd (decimalOrbit y d) + 99*m = 10*(2^d*reverseAdd y) ∧
      Below m (2^d) ∧ (Covered d m ↔ Safe y d) := by
  induction d with
  | zero => exact ⟨0,by simp [decimalOrbit],zeroBelow 1 (by decide),by simp [Covered,Safe]⟩
  | succ d ih =>
    obtain ⟨m,e,hm,ok⟩ := ih (fun i hi => st i (by omega)) (by omega)
    obtain ⟨eq,hb,z⟩ := stay _ (span y d pos).1 (st d (by omega))
    obtain ⟨bound,b⟩ := pack _ _ d (by omega) hm hb
    refine ⟨_,?_,bound,?_⟩
    · rw [decimalOrbit,Nat.pow_succ,Nat.mul_comm (2^d),Nat.mul_assoc]
      omega
    · rw [b,ok,extend_safe,Ne,z]

/-- The final stay is read directly from the endpoint. The preceding at
    most three stays occupy independent bits of each quotient digit. -/
def Test (y : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | d+1, z => decimalReverse z < z ∧ Covered d ((10*(2^d*reverseAdd y - z))/99)

end WidthReturn
open WidthReturn

theorem decimal_endpoint_test (y k : Nat) (pos : 0 < y) (st : Stays y k) (le : k ≤ 4) :
    Test y k (decimalOrbit y k) ↔ Safe y k := by
  cases k with
  | zero => simp [Test,Safe]
  | succ d =>
    obtain ⟨m,e,_,ok⟩ := packed y d pos (fun i hi => st i (by omega)) (by omega)
    obtain ⟨eq,_,z⟩ := stay _ (span y d pos).1 (st d (by omega))
    have div : 10*(2^d*reverseAdd y - reverseAdd (decimalOrbit y d))/99 = m := by omega
    rw [Test,decimalOrbit,div,ok,extend_safe,← z]
    change 10*(reverseAdd (decimalOrbit y d)+decimalReverse (reverseAdd (decimalOrbit y d))) +
      _ = _ at eq
    have h : decimalReverse (reverseAdd (decimalOrbit y d)) < reverseAdd (decimalOrbit y d) ↔
        bits (decimalOrbit y d) ≠ 0 := by
      clear e div
      omega
    rw [h,and_comm]

end Continuum

#print axioms Continuum.decimal_endpoint_test
