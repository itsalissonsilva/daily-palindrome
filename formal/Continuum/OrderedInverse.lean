import Continuum.GrowthCode

namespace Continuum
open RA EnergySearch FoldInverse GrowthCode
namespace OrderedInverse

variable {p y q z : List Nat}

theorem edge_injective (a b : Nat) (eq : swapEdge a = swapEdge b) : a = b := by
  have inv (x : Nat) : swapEdge (swapEdge x) = x := by
    unfold swapEdge
    repeat' first | split | omega
  exact (inv a).symm.trans ((congrArg swapEdge eq).trans (inv b))

theorem code_eq (r : Run p y 0) (s : Run q z 0)
    (gp : Good p) (gq : Good q) (sp : Sym p) (sq : Sym q)
    (gr : r.c p.length = 1) (gs : s.c q.length = 1)
    (len : p.length = q.length) (eq : pairs y = pairs z)
    (i : Nat) (fit : i ≤ p.length) : code r i = code s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := GrowthCode.read r gp sp gr i fit
    have b := GrowthCode.read s gq sq gs i (by omega)
    rw [eq,ih (by omega)] at a
    exact edge_injective _ _ (by omega)

theorem growthLetter (r : Run p y 0) (sp : Sym p) (i : Nat) (fit : i < p.length) :
    digit p i + 1 = code r (i+1) ∨ digit p i + 1 = code r (i+1) + 9 ∨
      (digit p i = 9 ∧ (code r (i+1) = 0 ∨ code r (i+1) = 11)) := by
  have a := r.col i fit
  have b := r.col (p.length-1-i) (by omega)
  rw [← sp i fit,show p.length-1-i+1=p.length-i by omega] at b
  have := r.bound i fit
  have := r.bound (p.length-1-i) (by omega)
  have := r.bit i
  have := r.bit (i+1)
  have := r.bit (p.length-i)
  have := r.bit (p.length-1-i)
  rw [code]
  rcases Nat.eq_zero_or_pos (r.c (i+1)) with h|h <;>
    rcases Nat.eq_zero_or_pos (r.c (p.length-i)) with k|k <;> omega

theorem stayLetter (r : Run p y 0) (sp : Sym p) (st : r.c p.length = 0)
    (i : Nat) (fit : i < p.length) :
    2*digit p i + r.c i + r.c (p.length-1-i) =
      digit (pairs y) i + 10*(r.c (i+1) + r.c (p.length-i)) ∧
    (digit (pairs y) i ≠ 9 → r.c (i+1) = r.c (p.length-i)) := by
  have a := r.col i fit
  have b := r.col (p.length-1-i) (by omega)
  rw [← sp i fit,show p.length-1-i+1=p.length-i by omega] at b
  have := r.bound i fit
  have := r.bound (p.length-1-i) (by omega)
  have := r.bit i
  have := r.bit (i+1)
  have := r.bit (p.length-i)
  have := r.bit (p.length-1-i)
  have size := r.size
  rw [pair_at _ _ (by omega),show y.length = p.length by omega]
  omega

theorem stay_eq (r : Run p y 0) (s : Run q z 0) (sp : Sym p) (sq : Sym q)
    (gr : r.c p.length = 0) (gs : s.c q.length = 0)
    (len : p.length = q.length) (eq : pairs y = pairs z)
    (par : ∀ i < p.length, digit (pairs y) i = 9 → digit p i % 2 = digit q i % 2)
    (i : Nat) (fit : i < p.length) : digit p i = digit q i := by
  have step (j : Nat) (hj : j < p.length) (a : r.c j = s.c j)
      (b : r.c (p.length-j) = s.c (q.length-j)) :
      digit p j = digit q j ∧ r.c (j+1) = s.c (j+1) ∧
      r.c (p.length-(j+1)) = s.c (q.length-(j+1)) := by
    obtain ⟨e,u⟩ := stayLetter r sp gr j hj
    obtain ⟨f,v⟩ := stayLetter s sq gs j (by omega)
    rw [← eq] at f v
    rw [Nat.sub_sub,Nat.add_comm 1 j] at e
    rw [Nat.sub_sub,Nat.add_comm 1 j] at f
    have := r.bit (p.length-(j+1))
    have := s.bit (q.length-(j+1))
    have := r.bit (j+1)
    have := s.bit (j+1)
    by_cases h : digit (pairs y) j = 9
    · have := par j hj h
      omega
    · have := u h
      have := v h
      omega
  have sync (j : Nat) (hj : j ≤ i) :
      r.c j = s.c j ∧ r.c (p.length-j) = s.c (q.length-j) := by
    induction j with
    | zero => simp [r.init,s.init,gr,gs]
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      exact (step j (by omega) a b).2
  exact (step i fit (sync i (Nat.le_refl _)).1 (sync i (Nat.le_refl _)).2).1

theorem growth_eq (r : Run p y 0) (s : Run q z 0)
    (gp : Good p) (gq : Good q) (sp : Sym p) (sq : Sym q)
    (gr : r.c p.length = 1) (gs : s.c q.length = 1)
    (len : p.length = q.length) (eq : pairs y = pairs z)
    (i : Nat) (fit : i < p.length) (par : digit p i % 2 = digit q i % 2) :
    digit p i = digit q i := by
  have a := growthLetter r sp i fit
  have b := growthLetter s sq i (by omega)
  rw [code_eq r s gp gq sp sq gr gs len eq (i+1) fit] at a
  let k := code s (i+1)
  have main (u v t : Nat) (bu : u ≤ 18) (bv : v ≤ 18) (parity : u%2 = v%2)
      (a : u+1 = t ∨ u+1 = t+9 ∨ u = 9 ∧ (t = 0 ∨ t = 11))
      (b : v+1 = t ∨ v+1 = t+9 ∨ v = 9 ∧ (t = 0 ∨ t = 11)) :
      u = v := by
    by_cases h : u = 9 ∨ v = 9
    · rcases h with e|e
      · subst u
        have : v = 0 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 18 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
      · subst v
        have : u = 0 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 18 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction
    have diff (x : Nat) : (x+9)%2 ≠ x%2 := by
      rw [Nat.add_mod]
      have := Nat.mod_lt x (show 0 < 2 by decide)
      omega
    have ne : u ≠ v + 9 := fun e => diff v (e ▸ parity : (v+9)%2 = v%2)
    have ne' : v ≠ u + 9 := fun e => diff u (e ▸ parity.symm : (u+9)%2 = u%2)
    omega
  exact main _ _ k (gp i fit).1 (gq i (by omega)).1 par a b

end OrderedInverse
open OrderedInverse

/-- Once the child and parent width are fixed, growth needs at most one
    parity bit per pair. A stay needs bits only under output nines. -/
theorem decimal_ordered_inverse (m n : Nat) (pm : 0 < m) (pn : 0 < n)
    (len : width m = width n) (eq : row (reverseAdd m) = row (reverseAdd n))
    (par : ∀ i < width m, (width m < width (reverseAdd m) ∨
      digit (row (reverseAdd m)) i = 9) → digit (row m) i % 2 = digit (row n) i % 2) :
    row m = row n := by
  obtain ⟨⟨r⟩,gp,sp,_⟩ := real_run m pm
  obtain ⟨⟨s⟩,gq,sq,_⟩ := real_run n pn
  have lp : (row m).length = width m := pairs_length _
  have lq : (row n).length = width n := pairs_length _
  have same : (row m).length = (row n).length := by omega
  have size : width (reverseAdd m) = width (reverseAdd n) := by
    have h := congrArg List.length eq
    unfold row at h
    rw [pairs_length,pairs_length] at h
    exact h
  have a := r.size
  have b := s.size
  change width (reverseAdd m) = (row m).length + r.c (row m).length at a
  change width (reverseAdd n) = (row n).length + s.c (row n).length at b
  have := r.bit (row m).length
  apply List.ext_getElem same
  intro i hi hj
  rw [← get _ _ hi,← get _ _ hj]
  by_cases g : r.c (row m).length = 0
  · exact stay_eq r s sp sq g (show s.c (row n).length = 0 by omega)
      same eq (fun j lt z => par j (show j < width m from Nat.lt_of_lt_of_eq lt lp) (.inr z)) i hi
  · exact growth_eq r s gp gq sp sq (show r.c (row m).length = 1 by omega)
      (show s.c (row n).length = 1 by omega) same eq i hi
      (par i (by omega) (.inl (by omega)))

end Continuum

#print axioms Continuum.decimal_ordered_inverse
