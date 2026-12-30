import Continuum.Layered
import Continuum.DepthGate

namespace Continuum
open RA EnergySearch FoldInverse Strip Layered

namespace DepthFamily
abbrev States := List (List Frame)
def init : States := [[start 1],[start 0,start 1],[start 0,start 0,start 1]]
def step (xs : States) (q : Nat) : States := (xs.flatMap (send 1 q)).eraseDups
def base : States := step ((init.flatMap (send 0 5)).eraseDups) 5
def four (s : States) := step (step (step (step s 5) 5) 5) 5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem table : (four base).all (fun v => base.contains v) = true ∧
    step (step (step base 0) 10) 10 = [] := by decide +kernel

theorem same (i q : Nat) (s : List Frame) : send (i+1) q s = send 1 q s := by
  induction s generalizing q with
  | nil => rfl
  | cons v s ih =>
    have e : Strip.next (i+1) q v = Strip.next 1 q v := by
      obtain ⟨a,b,h⟩ := v
      simp [Strip.next]
    simp only [send,e,ih]

def RunFrom (n : Nat) (xs : States) :=
  ∃ s : Nat → List Frame, s 0 ∈ xs ∧
    ∀ i, i+1 < width n → s (i+1) ∈ send i (digit (row n) i) (s i)

theorem link (n : Nat) (hn : 0 < n) (g : Nat)
    (sz : width (reverseAdd n) = width n + g)
    (xs : States) (before : g = 1 ∨ RunFrom n xs) (bits : g ≤ 1) :
    RunFrom (reverseAdd n) (if g = 1 then [[start 1]] else xs.map (start 0 :: ·)) := by
  obtain ⟨⟨r⟩,good,sym,_⟩ := real_run n hn
  have size := r.size
  have carry : r.c (row n).length = g := by
    unfold width at sz
    unfold row
    rw [pairs_length] at size ⊢
    omega
  by_cases h : g = 1
  · rw [ite_eq_left h]
    refine ⟨fun i => [frame r i],?_,?_⟩
    · change [frame r 0] ∈ [[start 1]]
      unfold row at carry
      rw [entry,carry,h]
      simp
    intro i hi
    rw [send]
    exact List.mem_flatMap.mpr ⟨_,live r good sym i (by rw [pairs_length]; unfold width at *; omega),
      List.mem_map.mpr ⟨[],by simp [send],rfl⟩⟩
  · rw [ite_eq_right h]
    obtain ⟨s,a,b⟩ := before.resolve_left h
    refine ⟨fun i => frame r i :: s i,?_,?_⟩
    · unfold row at carry
      simp only [entry,carry,show g = 0 by omega]
      exact List.mem_map.mpr ⟨_,a,rfl⟩
    intro i hi
    rw [send]
    exact List.mem_flatMap.mpr ⟨_,live r good sym i (by rw [pairs_length]; unfold width at *; omega),
      List.mem_map.mpr ⟨_,b i (by omega),rfl⟩⟩

theorem delta (n : Nat) (hn : 0 < n) : ∃ g ≤ 1, width (reverseAdd n) = width n + g := by
  obtain ⟨⟨r⟩,_⟩ := real_run n hn
  refine ⟨r.c (digits 10 n).length,r.bit _,?_⟩
  have e := r.size
  rw [pairs_length] at e
  exact e

theorem recent (n : Nat) (hn : 0 < n) (h : outer (decimalOrbit n 3) = 5) :
    RunFrom (decimalOrbit n 3) init := by
  let a := decimalOrbit n 1
  let b := decimalOrbit n 2
  let c := decimalOrbit n 3
  have pa : 0 < a := (span n 1 hn).1
  have pb : 0 < b := (span n 2 hn).1
  obtain ⟨u,hu,eu⟩ := delta n hn
  obtain ⟨v,hv,ev⟩ := delta a pa
  obtain ⟨w,hw,ew⟩ := delta b pb
  have age := (span n 3 hn).2.2
  rw [h,show slow 5 = 2 by rfl] at age
  change width a = _ at eu
  change width b = _ at ev
  change width c = _ at ew
  change _ ≤ 4*width c + 2 at age
  have lift {ys : States} (p : RunFrom c ys) (sub : ∀ s ∈ ys, s ∈ init) : RunFrom c init := by
    obtain ⟨s,z,t⟩ := p
    exact ⟨s,sub _ z,t⟩
  rcases (show w = 1 ∨ w = 0 by omega) with hw'|hw'
  · subst w
    exact lift (link b pb 1 ew [] (.inl rfl) hw) (by simp [init])
  subst w
  rcases (show v = 1 ∨ v = 0 by omega) with hv'|hv'
  · subst v
    have z := link a pa 1 ev [] (.inl rfl) hv
    exact lift (link b pb 0 ew _ (.inr z) hw) (by simp [init])
  subst v
  have hu' : u = 1 := by omega
  subst u
  have z := link n hn 1 eu [] (.inl rfl) hu
  have y := link a pa 0 ev _ (.inr z) hv
  exact lift (link b pb 0 ew _ (.inr y) hw) (by simp [init])

end DepthFamily
open DepthFamily

/-- The first 0,10,10 after 4k+2 fives cannot have three ancestors,
    regardless of all later columns. One extra column suffices. -/
theorem decimal_depth_family (n k : Nat) (hn : 0 < n) :
    let y := decimalOrbit n 3
    let l := 4*k+2
    l+3 < width y →
    (∀ i < l, digit (row y) i = 5) →
    digit (row y) l = 0 → digit (row y) (l+1) = 10 → digit (row y) (l+2) = 10 → False := by
  intro y l fit five z x u
  obtain ⟨s,initS,m⟩ := recent n hn (five 0 (by unfold l; omega))
  change ∀ i, i+1 < width y → s (i+1) ∈ send i (digit (row y) i) (s i) at m
  have adv {i q : Nat} {xs : States} (a : s i ∈ xs) (pos : 0 < i) (b : i+1 < width y)
      (e : digit (row y) i = q) : s (i+1) ∈ step xs q := by
    have c := m i b
    cases i with
    | zero => omega
    | succ j =>
      rw [same,e] at c
      exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,a,c⟩)
  have l2 : 2 ≤ l := by unfold l; omega
  have loop (j : Nat) (le : j ≤ k) : s (4*j+2) ∈ base := by
    induction j with
    | zero =>
      have t := m 0 (by omega)
      rw [five 0 (by omega)] at t
      exact adv (i := 1) (xs := (init.flatMap (send 0 5)).eraseDups)
        (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,initS,t⟩)) (by omega)
        (by omega) (five 1 (by omega))
    | succ j ih =>
      have lim : 4*j+6 ≤ l := by unfold l; omega
      have a := adv (ih (by omega)) (by omega) (by omega) (five _ (by omega))
      have b := adv a (by omega) (by omega) (five _ (by omega))
      have c := adv b (by omega) (by omega) (five _ (by omega))
      have d := adv c (by omega) (by omega) (five _ (by omega))
      rw [show 4*(j+1)+2 = 4*j+2+1+1+1+1 by omega]
      exact List.contains_iff_mem.mp (List.all_eq_true.mp table.1 _ d)
  have b : s l ∈ base := loop k (by omega)
  have c := adv b (by omega) (by omega) z
  have d := adv c (by omega) (by omega) x
  have e := adv d (by omega) (by omega) u
  rw [table.2] at e
  contradiction

end Continuum

#print axioms Continuum.decimal_depth_family
