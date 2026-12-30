import Continuum.EvenFlat

namespace Continuum
open RA EnergySearch FoldInverse GrowthCode Strip
namespace FactorDepth

def At (p : List Nat) (i : Nat) (w : List Nat) :=
  ∀ j < w.length, digit p (i+j) = digit w j

def readG (z : Nat) : List Nat → Bool
  | [] => true
  | q::w => decide (z ≤ q+2 ∧ q+2 ≤ z+11) && readG (swapEdge (q+2-z)) w

def possibleG (w : List Nat) :=
  (List.range 12).any (fun z => readG z w)

def readS (s : Frame) : List Nat → List (List Nat)
  | [] => [[]]
  | q::w => (Strip.next 1 q s).flatMap fun (u,t) => (readS t w).map (u :: ·)

def parentsS (w : List Nat) :=
  bits.flatMap fun (a,b) => readS (a,b,10) w

def accepts : Nat → List Nat → Bool
  | 0, _ => false
  | d+1, w => possibleG w || (parentsS w).any (accepts d)

theorem head {p w : List Nat} {i q : Nat} (a : At p i (q::w)) :
    digit p i = q ∧ At p (i+1) w := by
  refine ⟨by simpa using a 0 (by simp),?_⟩
  intro j hj
  rw [show i+1+j=i+(j+1) by omega]
  exact a (j+1) (by simp; omega)

theorem growth {n : Nat} (pos : 0 < n) (g : width n < width (reverseAdd n))
    (i : Nat) (w : List Nat) (fit : i+w.length ≤ width n)
    (a : At (row (reverseAdd n)) i w) : possibleG w = true := by
  obtain ⟨x,_,bd,b⟩ := decimal_growth_code n pos g
  refine List.any_eq_true.mpr ⟨x i,List.mem_range.mpr (Nat.lt_succ_of_le (bd _ (by omega))),?_⟩
  induction w generalizing i with
  | nil => rfl
  | cons q w ih =>
    rw [List.length_cons] at fit
    obtain ⟨e,f⟩ := head a
    have h := (b i (by omega)).2
    rw [e] at h
    have le := bd (i+1) (by omega)
    have u : swapEdge (x (i+1)) ≤ 11 := by
      unfold swapEdge
      repeat' first | split | omega
    have v : swapEdge (swapEdge (x (i+1))) = x (i+1) := by
      unfold swapEdge
      repeat' first | split | omega
    rw [readG,Bool.and_eq_true,decide_eq_true_eq,
        show q+2-x i=swapEdge (x (i+1)) by omega,v]
    exact ⟨by omega,ih _ (by omega) f⟩

theorem relax (i q : Nat) (s : Frame) (v : Nat × Frame)
    (h : v ∈ Strip.next i q s) : v ∈ Strip.next 1 q s := by
  obtain ⟨a,b,c⟩ := s
  simp only [Strip.next,List.mem_flatMap] at h ⊢
  obtain ⟨⟨f,e⟩,good,ok⟩ := h
  refine ⟨(f,e),good,?_⟩
  by_cases eq : c = 10 <;> simp only [eq,ite_true,ite_false] at ok ⊢
  all_goals
    split at ok
    · rename_i h
      rw [ite_eq_left (by exact ⟨h.1,by simp,h.2.2⟩)]
      exact ok
    · contradiction

theorem unchanged (n : Nat) (pos : 0 < n) (stay : width (reverseAdd n) = width n)
    (i : Nat) (w : List Nat) (fit : i+w.length ≤ width n)
    (a : At (row (reverseAdd n)) i w) :
    ∃ u ∈ parentsS w, u.length = w.length ∧ At (row n) i u := by
  obtain ⟨⟨r⟩,good,sym,_⟩ := real_run n pos
  unfold width at *
  unfold row at *
  rw [← pairs_length (digits 10 n)] at fit stay
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have size := r.size
  have g : r.c p.length = 0 := by omega
  have scan : ∃ u ∈ readS (frame r i) w, u.length = w.length ∧ At p i u := by
    induction w generalizing i with
    | nil => exact ⟨[],by simp [readS],rfl,by simp [At]⟩
    | cons q w ih =>
      rw [List.length_cons] at fit
      obtain ⟨e,b⟩ := head a
      obtain ⟨u,h,len,f⟩ := ih (i+1) (by omega) b
      have edge := relax _ _ _ _ (live r good sym i (by omega))
      rw [e] at edge
      refine ⟨digit p i :: u,?_,by simp [len],?_⟩
      · rw [readS]
        exact List.mem_flatMap.mpr ⟨_,edge,List.mem_map.mpr ⟨_,h,rfl⟩⟩
      · rintro (_|j) hj
        · simp
        · rw [show i+(j+1)=i+1+j by omega]
          exact f j (by simpa using hj)
  obtain ⟨u,t,b⟩ := scan
  refine ⟨u,?_,b⟩
  unfold frame at t
  rw [ite_eq_left g] at t
  apply List.mem_flatMap.mpr
  refine ⟨(r.c i,r.c (p.length-i)),?_,t⟩
  have := r.bit i
  have := r.bit (p.length-i)
  simp [bits]
  omega

/-- A rejected block forces every one of the preceding d additions to
    have preserved width. -/
theorem forced (n d : Nat) (pos : 0 < n) (i : Nat) (w : List Nat)
    (fit : i+w.length < width (decimalOrbit n d))
    (a : At (row (decimalOrbit n d)) i w) (no : accepts d w = false) :
    width (decimalOrbit n d) = width n := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [decimalOrbit] at fit a ⊢
    rw [accepts,Bool.or_eq_false_iff] at no
    have pn := (span n d pos).1
    obtain ⟨g,le,h⟩ := DepthFamily.delta _ pn
    by_cases eq : width (reverseAdd (decimalOrbit n d)) = width (decimalOrbit n d)
    · rw [eq] at fit ⊢
      obtain ⟨u,mem,len,f⟩ := unchanged _ pn eq i w (by omega) a
      exact ih u (by omega) f (by simpa using List.any_eq_false.mp no.2 u mem)
    have b := growth pn (by omega) i w (by omega) a
    rw [no.1] at b
    contradiction

end FactorDepth
open FactorDepth

theorem decimal_factor_depth (n : Nat) (pos : 0 < n)
    (f : Free (row (decimalOrbit n 4))) (i : Nat) (w : List Nat)
    (fit : i+w.length < width (decimalOrbit n 4))
    (a : At (row (decimalOrbit n 4)) i w) : accepts 4 w = true := by
  have e := (span n 4 pos).2.2
  have small : outer (decimalOrbit n 4) < 10 :=
    f 0 (real_run _ (span n 4 pos).1).2.2.2
  have sl : slow (outer (decimalOrbit n 4)) ≤ 3 := by
    unfold slow
    repeat' first | split | omega
  cases h : accepts 4 w with
  | true => rfl
  | false => have := forced n 4 pos i w fit a h; omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem decimal_six_obstruction :
    accepts 4 [0,3,0,1,0,0] = false ∧ accepts 4 [0,5,0,2,0,0] = false ∧
    accepts 4 [0,0,9,0,3,0] = false ∧ accepts 4 [0,3,0,3,2,0] = false := by
  decide +kernel

end Continuum

#print axioms Continuum.decimal_factor_depth
#print axioms Continuum.decimal_six_obstruction
