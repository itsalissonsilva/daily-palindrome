import Continuum.CommonTiming

namespace Continuum
open RA EnergySearch FoldInverse Strip FactorDepth
namespace SharedHistory

/-- At an internal cut the two carries and any pending digit are unknown. -/
def inputs (g : Nat) (outside : Bool) : List Frame :=
  if outside then [start g] else
    bits.flatMap fun (a,b) => (if g = 0 then [10] else List.range 10).map (a,b,·)

def parents (g : Nat) (outside : Bool) (w : List Nat) : List (List Nat) :=
  (inputs g outside).flatMap fun s =>
    (readS s w).filter fun u => !outside || w.isEmpty || decide (0 < digit u 0)

def allows (outside : Bool) : List Nat → List Nat → Bool
  | [], _ => true
  | g::gs, w => (parents g outside w).any (allows outside gs)

theorem pull (n : Nat) (pos : 0 < n) (g : Nat) (size : width (reverseAdd n) = width n + g)
    (i : Nat) (w : List Nat) (fit : i+w.length ≤ width n)
    (a : At (row (reverseAdd n)) i w) :
    ∃ u ∈ parents g (decide (i = 0)) w, u.length = w.length ∧ At (row n) i u := by
  obtain ⟨⟨r⟩,good,sym,hp0⟩ := real_run n pos
  unfold width at *
  unfold row at *
  rw [← pairs_length (digits 10 n)] at fit size
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have sz := r.size
  have eq : g = r.c p.length := by omega
  have mem : frame r i ∈ inputs g (decide (i = 0)) := by
    rw [eq]
    by_cases z : i = 0
    · simp [z,inputs,entry]
    simp only [inputs,z,decide_false,ite_false, Bool.false_eq_true]
    apply List.mem_flatMap.mpr
    refine ⟨(r.c i,r.c (p.length-i)),?_,?_⟩
    · have := r.bit i
      have := r.bit (p.length-i)
      simp [bits]; omega
    · unfold frame
      split
      · simp
      · have := (r.valid (p.length-i) (by omega)).1
        exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩
  have scan : ∃ u ∈ readS (frame r i) w, u.length = w.length ∧ At p i u := by
    clear mem
    induction w generalizing i with
    | nil => exact ⟨[],by simp [readS],rfl,by simp [At]⟩
    | cons q w ih =>
      rw [List.length_cons] at fit
      obtain ⟨e,b⟩ := FactorDepth.head a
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
  obtain ⟨u,t,len,b⟩ := scan
  refine ⟨u,List.mem_flatMap.mpr ⟨_,mem,List.mem_filter.mpr ⟨t,?_⟩⟩,len,b⟩
  by_cases z : i = 0
  · subst i
    cases w with
    | nil => simp
    | cons q w =>
      have e := b 0 (by simp [len])
      have s := sym 0 hp0
      have l := (good (p.length-1) (by omega)).2 (by omega)
      simp only [Nat.sub_zero,Nat.add_zero] at s e
      have : 0 < digit u 0 := by omega
      simp [this]
  · simp [z]

/-- Each initial segment is read newest first, reserving one column per growth. -/
def Joint (m : Nat) (gs : List Nat) :=
  ∀ (r i : Nat) (w : List Nat), i+w.length+(gs.take r).sum ≤ width m →
    At (row m) i w → allows (decide (i = 0)) (gs.take r) w = true

theorem shared (n d : Nat) (pos : 0 < n) :
    ∃ gs : List Nat, gs.length = d ∧ (∀ g ∈ gs, g ≤ 1) ∧
      width (decimalOrbit n d) = width n + gs.sum ∧ Joint (decimalOrbit n d) gs := by
  induction d with
  | zero => exact ⟨[],rfl,by simp,by simp [decimalOrbit],by simp [Joint,allows]⟩
  | succ d ih =>
    obtain ⟨gs,len,bits,sz,ok⟩ := ih
    have pn := (span n d pos).1
    obtain ⟨g,le,e⟩ := DepthFamily.delta _ pn
    rw [decimalOrbit]
    refine ⟨g::gs,by simp [len],by simp [le]; exact bits,by rw [List.sum_cons]; omega,?_⟩
    rintro (_|r) i w fit a
    · rfl
    simp only [List.take_succ_cons,List.sum_cons] at fit ⊢
    obtain ⟨u,h,l,b⟩ := pull _ pn g e i w (by omega) a
    rw [allows]
    exact List.any_eq_true.mpr ⟨_,h,ok r i u (by omega) b⟩

def front : List Nat := [1,1,0,9]
def motif : List Nat := [0,3,3,9,9,0,0]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem forces : ∀ a b c : Fin 2,
    allows true [a.val,b.val,c.val] front = true → a.val = 1 ∧ b.val = 1 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem refuses : allows false [1,1] motif = false := by decide +kernel

def cycle : List Nat := [2,4,8,16,14,10]

set_option maxHeartbeats 6000000 in
theorem loopEdges : ∀ g : Fin 2, ∀ q ∈ cycle,
    ∃ u ∈ cycle, ∃ s ∈ inputs g.val false, (u,s) ∈ Strip.next 1 q s := by
  decide +kernel

theorem transparent (k : Nat) (gs : List Nat) (bits : ∀ g ∈ gs, g ≤ 1)
    (q : Nat) (hq : q ∈ cycle) : allows false gs (List.replicate k q) = true := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨u,hu,s,hs,loop⟩ := loopEdges ⟨g,Nat.lt_succ_of_le (bits g (by simp))⟩ q hq
    have rep : List.replicate k u ∈ readS s (List.replicate k q) := by
      clear ih
      induction k with
      | zero => simp [readS]
      | succ k prev =>
        rw [List.replicate_succ,List.replicate_succ,readS]
        exact List.mem_flatMap.mpr ⟨_,loop,List.mem_map.mpr ⟨_,prev,rfl⟩⟩
    rw [allows]
    exact List.any_eq_true.mpr ⟨_,List.mem_flatMap.mpr
      ⟨_,hs,List.mem_filter.mpr ⟨rep,by simp⟩⟩,ih (fun x h => bits x (by simp [h])) u hu⟩

/-- With a final growth, a shorter target inherits every test if its proper
    prefix agrees. The right boundary never enters the comparison. -/
theorem truncate (m n : Nat) (gs : List Nat) (ok : Joint m (1::gs))
    (le : width n ≤ width m)
    (same : ∀ j, j+1 < width n → digit (row n) j = digit (row m) j) :
    Joint n (1::gs) := by
  rintro (_|r) i w fit a
  · rfl
  refine ok (r+1) i w (by omega) ?_
  intro j hj
  simp only [List.take_succ_cons,List.sum_cons] at fit
  rw [← same _ (by omega)]
  exact a j hj

end SharedHistory
open SharedHistory

theorem decimal_shared_history_196 (t : Nat) (hit : FirstDepth.First 196 t) :
    let m := decimalOrbit 196 t
    ∃ gs : List Nat, gs.length = 2*width m+348 ∧ (∀ g ∈ gs, g ≤ 1) ∧
      2*width m+344 ≤ 4*gs.sum ∧ Joint m gs := by
  let m := decimalOrbit 196 t
  let d := 2*width m+348
  have le : d ≤ t := (decimal_first_depth t hit).2.1
  have p := (span 196 (t-d) (by decide)).1
  obtain ⟨gs,len,bits,sz,ok⟩ := shared _ d p
  have bound := (span _ d p).2.2
  rw [shift,show t-d+d=t by omega] at sz ok bound
  have small : outer m < 10 := hit.1 0 (real_run _ (span 196 t (by decide)).1).2.2.2
  have sl : slow (outer m) ≤ 3 := by
    unfold slow
    repeat' first | split | omega
  refine ⟨gs,len,bits,?_,ok⟩
  unfold d m at *
  omega

theorem decimal_two_growth_exclusion (n : Nat) (pos : 0 < n) (i : Nat)
    (fit : i+9 ≤ width (decimalOrbit n 3))
    (a : At (row (decimalOrbit n 3)) 0 front)
    (b : At (row (decimalOrbit n 3)) i motif) : False := by
  obtain ⟨gs,len,bits,_,ok⟩ := shared n 3 pos
  match gs with
  | [x,y,z] =>
    simp only [List.forall_mem_cons] at bits
    have h := ok 3 0 front (by simp [front]; omega) a
    obtain ⟨ex,ey⟩ := forces ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ h
    change x = 1 at ex
    change y = 1 at ey
    have ne : i ≠ 0 := by
      intro e
      subst i
      have h1 := (FactorDepth.head a).1
      have h2 := (FactorDepth.head b).1
      omega
    have bad := ok 2 i motif (by simp [motif,ex,ey]; omega) b
    simp [ne,ex,ey,refuses] at bad
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem decimal_two_growth_exclusion_196 (t i : Nat)
    (fit : i+9 ≤ width (decimalOrbit 196 t))
    (a : At (row (decimalOrbit 196 t)) 0 front)
    (b : At (row (decimalOrbit 196 t)) i motif) : False := by
  by_cases h : t < 3
  · have small : ∀ j : Fin 3, width (decimalOrbit 196 j.val) < 9 := by decide +kernel
    have s : width (decimalOrbit 196 t) < 9 := small ⟨t,h⟩
    omega
  have bad := decimal_two_growth_exclusion _ (span 196 (t-3) (by decide)).1 i
  rw [shift,show t-3+3=t by omega] at bad
  exact bad fit a b

/- The eight-column flat row passes all five-layer tests, while a real
    five-layer path to any flat row of width eight is impossible. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem decimal_joint_gap :
    (∃ gs : List Nat, gs.length = 5 ∧ (∀ g ∈ gs, g ≤ 1) ∧ gs.sum = 2 ∧
      Joint 11111110 gs) ∧ Flat.Target 11111110 ∧ width 11111110 = 8 ∧
    (∀ p, 0 < p → width (decimalOrbit p 5) = 8 → ¬ Flat.Target (decimalOrbit p 5)) := by
  let m := decimalOrbit 1293910 5
  have sz : width m = 9 := by decide +kernel
  have sz0 : width 1293910 = 7 := by decide +kernel
  have sz1 : width 11111110 = 8 := by decide +kernel
  have tbl : ∀ j : Fin 7,
      digit (row 11111110) j.val = digit (row m) j.val ∧
      digit (row m) j.val = (if j.val = 0 then 1 else 2) := by decide +kernel
  refine ⟨?_,⟨by decide +kernel,?_⟩,sz1,fun p hp e => decimal_even_flat_depth p hp (by omega)⟩
  · obtain ⟨gs,len,bit,eq,ok⟩ := shared 1293910 5 (by decide)
    change width m = _ at eq
    change Joint m gs at ok
    refine ⟨gs,len,bit,by omega,?_⟩
    cases gs with
    | nil => contradiction
    | cons g gs =>
      have b : g ≤ 1 := bit g (by simp)
      have eg : g = 1 := by
        apply Classical.byContradiction
        intro h
        have z : g = 0 := by omega
        have a : At (row m) 0 [1] := by
          intro j hj
          have ej : j = 0 := by simp at hj; omega
          subst j
          exact (tbl ⟨0,by decide⟩).2
        have test := ok 1 0 [1] (by simp [sz,z]) a
        rw [z] at test
        exact (by decide +kernel : allows true [0] [1] ≠ true) test
      subst g
      exact SharedHistory.truncate m _ _ ok (by omega) (fun j hj => (tbl ⟨j,by omega⟩).1)
  · intro i hi hi'
    have t := tbl ⟨i,by omega⟩
    simpa [show i ≠ 0 by omega] using t.1.trans t.2

/-- The only two initial pairs left by the fourteen inverse steps in
    the odd-width computation cannot be images of positive integers. -/
theorem decimal_odd_history_roots (n : Nat) (pos : 0 < n) (v : Nat)
    (e : v = 16 ∨ v = 17) (fit : 3 ≤ width (reverseAdd n))
    (a : At (row (reverseAdd n)) 0 [1,v]) : False := by
  obtain ⟨g,b,sz⟩ := DepthFamily.delta n pos
  obtain ⟨u,h,_⟩ := pull n pos g sz 0 [1,v] (by simp; omega) a
  have empty : parents g true [1,v] = [] := by
    have eg : g = 0 ∨ g = 1 := by omega
    rcases e with rfl|rfl <;> rcases eg with rfl|rfl <;> decide +kernel
  change u ∈ parents g true [1,v] at h
  rw [empty] at h
  contradiction

namespace SharedHistory

def six : List (List Nat) :=
  [8,17].flatMap fun a => [1,10].flatMap fun b => [2,11].flatMap fun c =>
    [7,16].flatMap fun d => [7,16].map fun e => [14,a,b,c,d,e]

def older (ws : List (List Nat)) : List (List Nat) :=
  ws.flatMap fun w => parents 0 true w ++ parents 1 true w

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem dead : older (older (older (older six))) = [] := by decide +kernel

theorem earlier (n : Nat) (pos : 0 < n) (ws : List (List Nat))
    (h : ∃ w ∈ ws, w.length = 6 ∧ At (row (reverseAdd n)) 0 w)
    (wide : 6 ≤ width n) : ∃ u ∈ older ws, u.length = 6 ∧ At (row n) 0 u := by
  obtain ⟨w,hw,l,f⟩ := h
  obtain ⟨g,b,sz⟩ := DepthFamily.delta n pos
  obtain ⟨u,mem,len,a⟩ := pull _ pos _ sz 0 w (by omega) f
  refine ⟨u,List.mem_flatMap.mpr ⟨w,hw,?_⟩,by omega,a⟩
  have eg : g = 0 ∨ g = 1 := by omega
  rcases eg with rfl|rfl
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

end SharedHistory

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
theorem decimal_six_history (n : Nat) (pos : 0 < n) (wide : 10 ≤ width (decimalOrbit n 4))
    (w : List Nat) (hw : w ∈ SharedHistory.six)
    (a : At (row (decimalOrbit n 4)) 0 w) : False := by
  have len : w.length = 6 := by
    have check : SharedHistory.six.all (fun x => decide (x.length = 6)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check _ hw)
  have aux (k : Nat) : width (decimalOrbit n (k+1)) ≤ width (decimalOrbit n k)+1 := by
    obtain ⟨g,b,e⟩ := DepthFamily.delta _ (span n k pos).1
    rw [decimalOrbit]; omega
  have h0 := aux 0
  have h1 := aux 1
  have h2 := aux 2
  have h3 := aux 3
  simp only [Nat.reduceAdd] at h0 h1 h2 h3
  have x := earlier _ (span n 3 pos).1 SharedHistory.six ⟨w,hw,len,a⟩ (by omega)
  have y := earlier _ (span n 2 pos).1 _ x (by omega)
  have z := earlier _ (span n 1 pos).1 _ y (by omega)
  obtain ⟨_,bad,_⟩ := earlier _ (span n 0 pos).1 _ z (by omega)
  exact List.not_mem_nil (SharedHistory.dead ▸ bad)

end Continuum

#print axioms Continuum.SharedHistory.truncate
#print axioms Continuum.SharedHistory.transparent
#print axioms Continuum.decimal_shared_history_196
#print axioms Continuum.decimal_two_growth_exclusion
#print axioms Continuum.decimal_two_growth_exclusion_196
#print axioms Continuum.decimal_joint_gap
#print axioms Continuum.decimal_odd_history_roots
#print axioms Continuum.decimal_six_history
