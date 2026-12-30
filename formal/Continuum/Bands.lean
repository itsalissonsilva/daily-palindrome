import Continuum.Rooted

namespace Continuum
open RA EnergySearch FoldInverse
namespace Bands

def kept (w a b i : Nat) : Prop :=
  i < a ∨ w ≤ i+a ∨ (b ≤ i ∧ i+b < w)

structure Agree (p q : List Nat) (a b : Nat) : Prop where
  len : p.length = q.length
  eq : ∀ i < p.length, kept p.length a b i → digit p i = digit q i

variable {p q y z : List Nat}

theorem through (r : Run p y 0) (s : Run q z 0) (len : p.length = q.length)
    (l h : Nat) (endp : h ≤ p.length) (init : r.c l = s.c l)
    (block : ∀ i, l ≤ i → i < h → digit p i = digit q i) :
    (∀ j, l ≤ j → j ≤ h → r.c j = s.c j) ∧
    (∀ i, l ≤ i → i < h → digit y i = digit z i) := by
  have go (j : Nat) (lo : l ≤ j) (hi : j ≤ h) : r.c j = s.c j := by
    induction j with
    | zero => exact (show l = 0 by omega) ▸ init
    | succ j ih =>
      by_cases e : l = j+1
      · rwa [e] at init
      have := ih (by omega) (by omega)
      have := block j (by omega) hi
      have := r.col j (by omega)
      have := s.col j (by omega)
      have := r.bound j (by omega)
      have := s.bound j (by omega)
      omega
  refine ⟨go,?_⟩
  intro i lo hi
  have := go i lo (by omega)
  have := go (i+1) (by omega) hi
  have := block i lo hi
  have := r.col i (by omega)
  have := s.col i (by omega)
  omega

theorem reset (r : Run p y 0) (s : Run q z 0) (len : p.length = q.length)
    (k : Nat) (hk : k < p.length) (same : digit p k = digit q k)
    (ne : digit p k ≠ 9) : r.c (k+1) = s.c (k+1) := by
  have := r.bit k
  have := s.bit k
  have := r.bit (k+1)
  have := s.bit (k+1)
  have := r.col k hk
  have := s.col k (by omega)
  have := r.bound k hk
  have := s.bound k (by omega)
  omega

theorem project (r : Run p y 0) (s : Run q z 0)
    {a b : Nat} (h : Agree p q a b)
    (sym : ∀ i < p.length, digit p i = digit p (p.length-1-i))
    (u v : Nat) (hu : u < a) (hab : a ≤ b) (hv : b ≤ v) (fit : v+v < p.length)
    (l : digit p u ≠ 9) (m : digit p v ≠ 9) :
    Agree (pairs y) (pairs z) (u+(y.length-p.length)) (v+1) := by
  have en := h.len
  have lo := through r s en 0 a (by omega) (r.init.trans s.init.symm)
    (fun i _ hi => h.eq i (by omega) (.inl hi))
  have rhi := reset r s en (p.length-1-u) (by omega)
    (h.eq _ (by omega) (by unfold kept; omega)) (by rwa [← sym u (by omega)])
  rw [show p.length-1-u+1 = p.length-u by omega] at rhi
  have hi := through r s en _ p.length (by omega) rhi
    (fun i t e => h.eq i e (by unfold kept; omega))
  have mid := through r s en _ (p.length-b) (by omega)
    (reset r s en v (by omega) (h.eq v (by omega) (by unfold kept; omega)) m)
    (fun i t e => h.eq i (by omega) (by unfold kept; omega))
  have last := hi.1 p.length (by omega) (by omega)
  have sz := r.size
  have tz := s.size
  have bit := r.bit p.length
  rw [← en] at tz
  have eq : y.length = z.length := by omega
  have agree (i : Nat) (e : i < y.length)
      (k : kept y.length (u+(y.length-p.length)) (v+1) i) : digit y i = digit z i := by
    unfold kept at k
    by_cases edge : i = p.length
    · subst i
      have endz := s.last
      rw [← en] at endz
      exact r.last.trans (last.trans endz.symm)
    rcases k with k|k|k
    · exact lo.2 i (by omega) (by omega)
    · exact hi.2 i (by omega) (by omega)
    · exact mid.2 i (by omega) (by omega)
  constructor
  · simpa
  intro i lt k
  rw [pairs_length] at lt k
  rw [pair_at y i lt,pair_at z i (by omega),← eq,agree i lt k,
      agree (y.length-1-i) (by omega) (by unfold kept at *; omega)]

/-- A path of two resets per step. Only the reference history n is inspected. -/
inductive Track : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | zero (n a b : Nat) : Track n a b 0 a b
  | more {n a b d u v i j : Nat} (h : Track n a b d u v)
      (inner : u ≤ v) (left : i < u) (right : v ≤ j)
      (room : j+j < (row (decimalOrbit n d)).length)
      (rl : digit (row (decimalOrbit n d)) i ≠ 9)
      (rr : digit (row (decimalOrbit n d)) j ≠ 9) :
      Track n a b (d+1) (i+(width (decimalOrbit n (d+1))-width (decimalOrbit n d))) (j+1)

end Bands
open Bands

theorem decimal_shared_bands {n m a b d u v : Nat} (pn : 0 < n) (pm : 0 < m)
    (agree : Agree (row n) (row m) a b) (h : Track n a b d u v) :
    Agree (row (decimalOrbit n d)) (row (decimalOrbit m d)) u v := by
  induction h with
  | zero => exact agree
  | @more d u v i j _ mid left right room rl rr ih =>
    obtain ⟨⟨r⟩,_,sym,_⟩ := real_run _ (span n d pn).1
    obtain ⟨⟨s⟩,_⟩ := real_run _ (span m d pm).1
    have e := Bands.project r s ih sym i j left mid right room rl rr
    rw [pairs_length] at e
    exact e

end Continuum
