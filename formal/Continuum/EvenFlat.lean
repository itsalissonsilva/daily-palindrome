import Continuum.FlatParent
import Continuum.FlatTable

namespace Continuum
open RA FoldInverse EnergySearch GrowthCode Strip
namespace Flat

def Readable (n m k : Nat) :=
  ∃ s : Nat → St, s 0 = init k ∧
    (∀ i < m, s (i+1) ∈ move i (digit (row n) i) (s i)) ∧
    mid (s m).2 (s m).1 = digit (row n) m

theorem fromGrowth (n m : Nat) (pos : 0 < n)
    (fit : width n = 2*m) (g : width (reverseAdd n) = 2*m+1) :
    Readable (reverseAdd n) m 0 := by
  obtain ⟨x,a,b,c,e,f⟩ := middle n m pos fit g
  refine ⟨fun i => ([],x i),by simp [init,a],?_,?_⟩
  · intro i hi
    obtain ⟨le,h⟩ := f i hi
    have r : swapEdge (swapEdge (x (i+1))) = x (i+1) := by
      unfold swapEdge
      repeat' first | split | omega
    have u : swapEdge (x (i+1)) ≤ 11 := by
      unfold swapEdge
      repeat' first | split | omega
    simp only [move,Flat.next]
    rw [ite_eq_left (by omega),show digit (row (reverseAdd n)) i + 2 - x i =
      swapEdge (x (i+1)) by omega,r]
    simp
  · simp only [mid,ite_eq_left (And.intro b c)]
    omega

theorem stay (n m k : Nat) (pos : 0 < n)
    (fit : width n = 2*m+1) (g : width (reverseAdd n) = 2*m+1)
    (prev : Readable n m k) : Readable (reverseAdd n) m (k+1) := by
  obtain ⟨s,entryS,adv,close⟩ := prev
  obtain ⟨⟨r⟩,good,sym,h⟩ := real_run n pos
  unfold width at fit g
  unfold Readable
  unfold row at *
  rw [← pairs_length (digits 10 n)] at fit
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have size := r.size
  have bit : r.c p.length = 0 := by omega
  refine ⟨fun i => (frame r i :: (s i).1,(s i).2),?_,?_,?_⟩
  · simp [entryS,entry,init,bit,List.replicate_succ]
  · intro i hi
    simp only [move,Flat.next]
    exact List.mem_flatMap.mpr ⟨(digit p i,frame r (i+1)),live r good sym i (by omega),
      List.mem_map.mpr ⟨s (i+1),adv i hi,rfl⟩⟩
  · have d := (good m (by omega)).1
    have a := r.col m (by omega)
    have b := r.bound m (by omega)
    simp only [frame,mid,close]
    rw [pair_at _ _ (by omega),show y.length-1-m=m by omega,
      show p.length-m=m+1 by omega,ite_eq_left (by omega)]
    omega

theorem lastGrowth (n m d : Nat) (pos : 0 < n)
    (old : width n < 2*m+1) (now : width (decimalOrbit n d) = 2*m+1) :
    ∃ k < d, Readable (decimalOrbit n d) m k := by
  induction d with
  | zero => rw [decimalOrbit] at now; omega
  | succ d ih =>
    have a := (span n d pos).1
    obtain ⟨g,l,e⟩ := DepthFamily.delta _ a
    rw [decimalOrbit] at now ⊢
    by_cases h : g = 1
    · exact ⟨0,by omega,fromGrowth _ m a (by omega) now⟩
    obtain ⟨k,b,c⟩ := ih (by omega)
    exact ⟨k+1,by omega,stay _ _ _ a (by omega) now c⟩

theorem blocked (n m : Nat) (pos : 0 < n)
    (size : width (decimalOrbit n 4) = 2*m+1) (head : outer (decimalOrbit n 4) = 10)
    (binary : ∀ i < width (decimalOrbit n 4),
      digit (row (decimalOrbit n 4)) i = 1 ∨ digit (row (decimalOrbit n 4)) i = 10) : False := by
  have lim := (span n 4 pos).2.2
  rw [head,show slow 10 = 3 by rfl] at lim
  have positive : 0 < width n := by
    have p := (real_run n pos).2.2.2
    rwa [pairs_length] at p
  have mp : 0 < m := by omega
  obtain ⟨k,lt,s,a,adv,close⟩ := lastGrowth n m 4 pos (by omega) size
  have inv (j : Nat) (hj : j+1 ≤ m) : s (j+1) ∈ pool := by
    induction j with
    | zero =>
      have b := adv 0 mp
      change digit (row (decimalOrbit n 4)) 0 = 10 at head
      rw [a,head] at b
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (check.1 ⟨k,lt⟩) _ b)
    | succ j ih =>
      have old := ih (by omega)
      have ok := List.all_eq_true.mp check.2 _ old
      rw [Bool.and_eq_true] at ok
      have v := ok.2
      have b := adv (j+1) hj
      unfold move at b
      rw [interior] at b
      apply List.contains_iff_mem.mp
      apply List.all_eq_true.mp v
      rcases binary (j+1) (by omega) with l|l
      · rw [l] at b; exact List.mem_append_left _ b
      · rw [l] at b; exact List.mem_append_right _ b
  have fin := inv (m-1) (by omega)
  rw [show m-1+1=m by omega] at fin
  have ok := List.all_eq_true.mp check.2 _ fin
  rw [Bool.and_eq_true] at ok
  have v := of_decide_eq_true ok.1
  rw [close] at v
  have odd := binary m (by omega)
  unfold row width at *
  rw [pair_at _ _ (by omega),show (digits 10 (decimalOrbit n 4)).length-1-m=m by omega] at odd v
  omega

end Flat

theorem decimal_even_flat_depth (n : Nat) (pos : 0 < n)
    (even : width (decimalOrbit n 5) % 2 = 0) :
    ¬ Flat.Target (decimalOrbit n 5) := by
  intro h
  rw [decimalOrbit] at h even
  obtain ⟨size,head,binary⟩ := decimal_flat_parent _ (span n 4 pos).1 h
  exact Flat.blocked n (width (decimalOrbit n 4)/2) pos (by omega) head binary

end Continuum

#print axioms Continuum.decimal_flat_parent
#print axioms Continuum.decimal_even_flat_depth
