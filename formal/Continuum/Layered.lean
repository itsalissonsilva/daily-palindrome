import Continuum.Strip
namespace Continuum
open RA EnergySearch FoldInverse Strip
namespace Layered

def initial : Nat → List (List Frame)
  | 0 => [[]]
  | k+1 => [0,1].flatMap fun g => (initial k).map (start g :: ·)

def send (i q : Nat) : List Frame → List (List Frame)
  | [] => [[]]
  | s::ss => (Strip.next i q s).flatMap fun (v,z) => (send i v ss).map (z :: ·)

def frontier (d : Nat) (w : List Nat) : Nat → List (List Frame)
  | 0 => initial d
  | i+1 => ((frontier d w i).flatMap (send i (digit w i))).eraseDups

/-- One common stack, newest first, for all scanned columns. -/
theorem path (n d : Nat) (pos : 0 < n) :
    width n ≤ width (decimalOrbit n d) ∧
    ∃ s : Nat → List Frame, s 0 ∈ initial d ∧
      ∀ i < width n, s (i+1) ∈ send i (digit (row (decimalOrbit n d)) i) (s i) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,fun _ => [],by simp [initial],by simp [send]⟩
  | succ d ih =>
    obtain ⟨le,s,init,move⟩ := ih
    obtain ⟨⟨r⟩,good,sym,_⟩ := real_run _ (span n d pos).1
    have len := r.size
    rw [pairs_length] at len
    refine ⟨?_,fun i => frame r i :: s i,?_,?_⟩
    · rw [decimalOrbit]
      unfold width at *
      omega
    · change frame r 0 :: s 0 ∈ initial (d+1)
      rw [entry,initial]
      apply List.mem_flatMap.mpr
      refine ⟨r.c (row (decimalOrbit n d)).length,?_,List.mem_map.mpr ⟨_,init,rfl⟩⟩
      have := r.bit (row (decimalOrbit n d)).length
      simp only [List.mem_cons,List.not_mem_nil]
      omega
    · intro i hi
      have fit := Nat.lt_of_lt_of_le hi le
      rw [send]
      exact List.mem_flatMap.mpr ⟨_,live r good sym i (by rw [pairs_length]; exact fit),
        List.mem_map.mpr ⟨_,move i hi,rfl⟩⟩

end Layered
open Layered

theorem decimal_layered_exclusion (n d : Nat) (pos : 0 < n) (w : List Nat)
    (fit : w.length ≤ width n) (dead : frontier d w w.length = []) :
    ¬ w <+: row (decimalOrbit n d) := by
  intro pre
  obtain ⟨_,s,start,move⟩ := path n d pos
  have inv (i : Nat) (le : i ≤ w.length) : s i ∈ frontier d w i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have h : i < w.length := le
      have eq : digit w i = digit (row (decimalOrbit n d)) i := by
        rw [get w _ h,pre.getElem h,get _ _ (by have := pre.length_le; omega)]
      rw [frontier,List.mem_eraseDups,eq]
      exact List.mem_flatMap.mpr ⟨_,ih (by omega),move _ (by omega)⟩
  have x := inv _ (Nat.le_refl _)
  rw [dead] at x
  contradiction

end Continuum
