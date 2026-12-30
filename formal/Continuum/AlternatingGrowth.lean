import Continuum.OrderedSpeed

namespace Continuum
open RA EnergySearch FoldInverse WidthReturn OrderedSpeed

namespace AlternatingGrowth

def Alternates (n : Nat) : Prop :=
  ∀ k, Grows (decimalOrbit n (2*k)) ∧
    width (decimalOrbit n (2*k+2)) = width (decimalOrbit n (2*k+1))

theorem edge (x : Nat) (pos : 0 < x) :
    let a := outer x
    let b := outer (reverseAdd x)
    (Grows x → 9 ≤ a ∧ a ≤ 18 ∧ b = a%10+1) ∧
    (width (reverseAdd x) = width x → a ≤ 9 ∧ 2*a ≤ b ∧ b ≤ 2*a+1) := by
  obtain ⟨⟨r⟩, good, sym, hp⟩ := real_run x pos
  dsimp only
  unfold Grows width outer
  rw [← pairs_length (digits 10 x)]
  generalize h : pairs (digits 10 x) = p at *
  generalize e : digits 10 (reverseAdd x) = y at *
  have sz := r.size
  have b := r.bit p.length
  have a := r.col 0 hp
  rw [r.init] at a
  have low := r.bound 0 hp
  have z := r.col (p.length-1) (by omega)
  have high := r.bound (p.length-1) (by omega)
  have sy := sym 0 hp
  rw [Nat.sub_zero] at sy
  rw [← sy, show p.length-1+1 = p.length by omega] at z
  have := (good 0 hp).1
  have := r.bit (p.length-1)
  rw [pair_at y 0 (by omega), Nat.sub_zero]
  constructor
  · intro grow
    rw [show y.length-1=p.length by omega,r.last]
    omega
  · intro stay
    rw [stay]
    omega

theorem locked (n : Nat) (pos : 0 < n) (wide : 2 ≤ width n)
    (alt : Alternates n) (k : Nat) :
    outer (decimalOrbit n (2*k)) = 17 ∧ outer (decimalOrbit n (2*k+1)) = 8 := by
  let x := fun j => decimalOrbit n (2*j)
  let y := fun j => reverseAdd (x j)
  have step (j : Nat) : x (j+1) = reverseAdd (y j) := by
    unfold x y
    rw [show 2*(j+1)=2*j+2 by omega]
    rfl
  have pin (j : Nat) : 0 < x j := (span _ _ pos).1
  have pout (j : Nat) : 0 < y j := (span n (2*j+1) pos).1
  have grow (j : Nat) : width (y j) = width (x j)+1 := (alt j).1
  have stay (j : Nat) : width (reverseAdd (y j)) = width (y j) := (alt j).2
  have bond (j : Nat) : 10 ≤ outer (x j) ∧ outer (x j) ≤ 18 ∧
      outer (y j)+9 = outer (x j) ∧
      2*outer (y j) ≤ outer (x (j+1)) ∧ outer (x (j+1)) ≤ 2*outer (y j)+1 := by
    have a := (edge _ (pin j)).1 (grow j)
    have b := (edge _ (pout j)).2 (stay j)
    rw [← step j] at b
    unfold y at *
    omega
  have lower (j : Nat) : 17 ≤ outer (x j) := by
    have a := bond j
    have b := bond (j+1)
    have c := bond (j+1+1)
    have d := bond (j+1+1+1)
    omega
  have wx (j : Nat) : 2 ≤ width (x j) := Nat.le_trans wide (Layered.path n (2*j) pos).1
  have rise (j : Nat) (eq : outer (x j) = 18) :
      outer (y j) = 9 ∧ 8 ≤ second (y j) ∧ (16 ≤ second (x j) → 10 ≤ second (y j)) := by
    have a := bond j
    have nine : outer (y j) = 9 := by omega
    have tight : Tight (x j) := by
      change 2*width (y j)+fast (outer (x j)) = 2*width (x j)+1+fast (outer (y j))
      rw [grow j,eq,nine]
      simp [fast]
      omega
    exact ⟨nine,((rules _ (pin j) (wx j) tight).2.2.1 nine).2⟩
  change outer (x k) = 17 ∧ outer (y k) = 8
  have a := bond k
  have b := lower k
  by_cases h : outer (x k) = 18
  · have r := rise k h
    have z := (bond (k+1)).2.1
    have e : outer (x (k+1)) = 18 := by omega
    have next := rise (k+1) e
    have back (j : Nat) (hy : outer (y j) = 9) (hx : outer (x (j+1)) = 18) :
        second (y j) ≤ 9 ∧ (8 ≤ second (y j) → 16 ≤ second (x (j+1))) := by
      rw [step] at hx ⊢
      have tight : Tight (y j) := by
        unfold Tight
        rw [stay,hy,hx]
        simp [fast]
      have w := grow j
      have t := wx j
      exact ((rules _ (pout j) (by omega) tight).2.2.2 hx).2
    have u := back k r.1 e
    have c := bond (k+1)
    have v := (bond (k+1+1)).2.1
    have d := back (k+1) next.1 (by omega)
    omega
  · omega

end AlternatingGrowth
open AlternatingGrowth

/-- An infinite alternating schedule would suffice for decimal existence. -/
theorem decimal_alternation_suffices (n : Nat) (pos : 0 < n) (wide : 2 ≤ width n)
    (alt : Alternates n) : ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit n t) := by
  intro t ht pal
  obtain ⟨k,h⟩ : ∃ k, t = 2*k+1 ∨ t = 2*k+2 := ⟨(t-1)/2, by omega⟩
  have lk := locked n pos wide alt k
  rcases h with rfl|rfl
  · have hn := (span n (2*k) pos).1
    have a := growth_safe _ hn (alt k).1
    have b := (decimal_palindrome_criterion _ hn).mp pal
    have hp := (real_run _ hn).2.2.2
    have c := b.resolve_left a
    have d := c 0 hp
    unfold outer at lk
    omega
  · have e := (locked n pos wide alt (k+1)).1
    rw [show 2*(k+1)=2*k+2 by omega] at e
    unfold outer at e
    have hp := (real_run _ (span n (2*k+2) pos).1).2.2.2
    rw [pairs_length] at hp
    rw [pair_at _ 0 hp, Nat.sub_zero] at e
    have d := (symmetric_iff _).mp pal 0 hp
    rw [Nat.sub_zero] at d
    omega

/-- A family certificate needs only a return of mirror sums. The representative
    decimal integers may split the digits differently at each return. -/
theorem decimal_alternating_family (n : Nat → Nat) (m : Nat) (hm : 0 < m)
    (pos : 0 < n 0) (wide : 2 ≤ width (n 0))
    (inside : ∀ k j, j < m →
      Grows (decimalOrbit (n k) (2*j)) ∧
      width (decimalOrbit (n k) (2*j+2)) = width (decimalOrbit (n k) (2*j+1)))
    (renew : ∀ k, row (decimalOrbit (n k) (2*m)) = row (n (k+1))) :
    ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit (n 0) t) := by
  have advance (x y d : Nat) (h : row x = row y) :
      row (decimalOrbit x d) = row (decimalOrbit y d) := by
    induction d with
    | zero => exact h
    | succ d ih =>
      have eq : reverseAdd (decimalOrbit x d) = reverseAdd (decimalOrbit y d) := by
        rw [← decimal_mirror_add_correct, ← decimal_mirror_add_correct]
        unfold row at ih
        rw [ih]
      exact congrArg row eq
  have atBlock (k : Nat) :
      row (decimalOrbit (n 0) (2*m*k)) = row (n k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, ← WidthReturn.join]
      exact (advance _ _ _ ih).trans (renew k)
  have lengths (k d : Nat) :
      width (decimalOrbit (n 0) (2*m*k+d)) = width (decimalOrbit (n k) d) := by
    have v := congrArg List.length (advance _ _ d (atBlock k))
    unfold row at v
    rw [pairs_length, pairs_length, WidthReturn.join] at v
    exact v
  apply decimal_alternation_suffices _ pos wide
  intro i
  let k := i/m
  let j := i%m
  have a := inside k j (Nat.mod_lt _ hm)
  have decomp : 2*i = 2*m*k+2*j := by
    have e : i = m*k+j := (Nat.div_add_mod i m).symm
    exact (congrArg (2*·) e).trans (by rw [Nat.mul_add,Nat.mul_assoc])
  unfold Grows at a ⊢
  rw [decomp, Nat.add_assoc, Nat.add_assoc (2*m*k) (2*j) 1]
  change width (decimalOrbit (n 0) (2*m*k+(2*j+1))) =
    width (decimalOrbit (n 0) (2*m*k+2*j))+1 ∧ _
  rw [lengths, lengths, lengths]
  exact a

end Continuum

#print axioms Continuum.decimal_alternation_suffices
#print axioms Continuum.decimal_alternating_family
