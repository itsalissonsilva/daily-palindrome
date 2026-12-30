import Continuum.Strip

namespace Continuum
open RA Strip FoldInverse

namespace CarrySeparation

/-- Allowed sums for a carry-free successor in the masked comparison at
    step 2000. The extraction of this list is checked independently in Python. -/
def allowed : List (List Nat) :=
  [[4],[1],[10,14],[11],[0,4],[0,4],[11],[11],[11],[11],
   [12],[0,4],[3],[1],[0,4],[1],[10,14],[3],[10,14],[3],
   [11],[10,14],[1],[10,14],[3],[1],[1],[0,4],[11],[11],
   [9],[1],[10,14],[13],[11],[1],[13],[12],[2],[10,14],
   [13],[10],[12],[0,4],[1],[10,14],[2],[1],[1],[10,14],
   [1],[1],[3],[3],[11],[13],[13],[12],[12],[0]]

def search (xs : List (List Nat)) : Nat → List Frame
  | 0 => [start 0,start 1]
  | k+1 => ((search xs k).flatMap fun s =>
      (xs[k]?.getD []).flatMap fun q => (Strip.next k q s).map Prod.snd).eraseDups

def fits (xs : List (List Nat)) (ps : List Nat) :=
  ∀ i < xs.length, digit ps i ∈ xs[i]?.getD []

theorem survive {xs : List (List Nat)} {n : Nat} (pos : 0 < n)
    (room : xs.length ≤ (digits 10 n).length)
    (agree : fits xs (row (reverseAdd n))) :
    search xs xs.length ≠ [] := by
  obtain ⟨⟨r⟩,good,sym,_⟩ := real_run n pos
  have path (i : Nat) (le : i ≤ xs.length) : frame r i ∈ search xs i := by
    induction i with
    | zero =>
      rw [entry,search]
      have bit := r.bit (pairs (digits 10 n)).length
      rcases (show r.c (pairs (digits 10 n)).length = 0 ∨
          r.c (pairs (digits 10 n)).length = 1 by omega) with a|a <;> rw [a] <;> simp
    | succ i ih =>
      rw [search,List.mem_eraseDups]
      apply List.mem_flatMap.mpr
      refine ⟨_,ih (by omega),List.mem_flatMap.mpr ⟨_,agree i le,?_⟩⟩
      exact List.mem_map.mpr ⟨_,live r good sym i (by rw [pairs_length]; omega),rfl⟩
  intro dead
  have := path _ (Nat.le_refl _)
  rw [dead] at this
  contradiction

end CarrySeparation
open CarrySeparation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem decimal_carry_separation (n : Nat) (pos : 0 < n)
    (room : 60 ≤ (digits 10 n).length) :
    ¬ fits allowed (row (reverseAdd n)) := by
  intro h
  exact survive pos (xs := allowed) room h (by decide +kernel)

end Continuum
