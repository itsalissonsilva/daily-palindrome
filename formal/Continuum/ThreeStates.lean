import Continuum.Criterion

namespace Continuum
open RA

namespace ThreeStates

abbrev Letter := Fin 19
abbrev State := Fin 3
abbrev Step := State → Letter → State

/-- Short tests are genuine low-first decimal words. Each letter gives one
    mirror sum. The even center marker is implicit. -/
def split (w : List Letter) :=
  (w.map fun x => x.val/2) ++ (w.reverse.map fun x => (x.val+1)/2)

def danger : Nat → List Nat → Bool
  | 0, ds => (pairs ds).all (fun p => decide (p < 10))
  | n+1, ds =>
    let ps := pairs ds
    ps.all (fun p => decide (p < 10)) || danger n (addCols ps 0)

def full (w : List Letter) := w.map Fin.val ++ (w.map Fin.val).reverse

def loses (w : List Letter) :=
  let n := val (split w)
  let ds := digits 10 n
  decide (0 < n) && (pairs ds == full w) && danger 16 ds

def unavoidable (w : List Letter) :=
  loses (1::w) || loses (2::w) || loses (3::w)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
theorem short : ∀ a : Fin 3,
    loses [⟨a.val+1,by omega⟩] = true ∧
    ∀ b : Letter, loses [⟨a.val+1,by omega⟩,b] = true := by decide +kernel

theorem suffix : ∀ u v : Letter, unavoidable [u,v] = true := by decide +kernel

/-- Along a path from a rejecting state to acceptance some rejecting
    state has a one-letter edge into the accepting set. -/
theorem edge (f : Step) (ok : State → Bool) (s : State) (l : List Letter)
    (no : ok s = false) (yes : ok (l.foldl f s) = true) :
    ∃ b v, ok b = false ∧ ok (f b v) = true := by
  induction l generalizing s with
  | nil => simp [no] at yes
  | cons x xs ih =>
    cases h : ok (f s x) with
    | false => exact ih _ h yes
    | true => exact ⟨s,x,no,h⟩

theorem third (a b c d : State) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (db : d ≠ b) (dc : d ≠ c) : d = a := by
  have h1 : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have h4 : d.val ≠ b.val := fun h => db (Fin.ext h)
  have h5 : d.val ≠ c.val := fun h => dc (Fin.ext h)
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  apply Fin.ext
  omega

theorem danger_sound {n : Nat} (pos : 0 < n) (k : Nat)
    (bad : danger k (digits 10 n) = true) :
    ∃ d ≤ k, Free (pairs (digits 10 (decimalOrbit n d))) := by
  have now {p : List Nat} (h : p.all (fun q => decide (q < 10)) = true) : Free p := by
    intro i hi
    rw [get _ _ hi]
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hi))
  induction k generalizing n with
  | zero => exact ⟨0,Nat.le_refl _,now bad⟩
  | succ k ih =>
    simp only [danger,Bool.or_eq_true] at bad
    rcases bad with b|b
    · exact ⟨0,Nat.zero_le _,now b⟩
    have hp : 0 < reverseAdd n := by unfold reverseAdd; omega
    obtain ⟨_,good,_⟩ := real_run _ pos
    have hc := canonical _ (run _ 0 good (by omega)).valid (reverseAdd n + 1)
      (by rw [decimal_mirror_add_correct]; omega)
    rw [decimal_mirror_add_correct] at hc
    have he : digits 10 (reverseAdd n) = addCols (pairs (digits 10 n)) 0 := by
      simpa [digits,Nat.ne_of_gt hp] using hc
    rw [← he] at b
    obtain ⟨d,le,hit⟩ := ih hp b
    have eq (j : Nat) : decimalOrbit (reverseAdd n) j = decimalOrbit n (j+1) := by
      induction j with
      | zero => rfl
      | succ j hj => exact congrArg reverseAdd hj
    rw [eq] at hit
    exact ⟨_,Nat.succ_le_succ le,hit⟩

end ThreeStates
open ThreeStates

/-- No three-interior-state classifier rejecting these short routes to F
    accepts any even-width folded word with initial sum 2. -/
theorem decimal_three_state_limit (f : Step) (s : State) (ok : State → Bool)
    (safe : ∀ w : List Letter, w.length ≤ 3 → loses w = true →
      ok (w.foldl f s) = false)
    (tail : List Letter) : ok ((2::tail).foldl f s) = false := by
  let a := f s 2
  have ha : ok a = false := safe [2] (by decide) (short 1).1
  have hn (u : Letter) : ok (f a u) = false :=
    safe [2,u] (by simp) ((short 1).2 u)
  cases hit : ok ((2::tail).foldl f s) with
  | false => rfl
  | true =>
    obtain ⟨b,v,hb,hv⟩ := edge f ok a tail ha hit
    have ab : a ≠ b := by intro e; rw [← e,hn] at hv; contradiction
    have ac : a ≠ f b v := by intro e; rw [← e,ha] at hv; contradiction
    have bc : b ≠ f b v := by intro e; rw [← e,hb] at hv; contradiction
    have same (d : State) (hd : ok d = false) (he : ok (f d v) = false) : d = a := by
      apply third a b (f b v) d ab ac bc
      · intro e; rw [e,hv] at he; contradiction
      · intro e; rw [e,hv] at hd; contradiction
    have h1 : f s 1 = a := same _ (safe [1] (by decide) (short 0).1)
      (safe [1,v] (by simp) ((short 0).2 v))
    have h3 : f s 3 = a := same _ (safe [3] (by decide) (short 2).1)
      (safe [3,v] (by simp) ((short 2).2 v))
    have loop (u : Letter) : f a u = a := by
      apply same _ (hn u)
      have bad := suffix u v
      simp only [unavoidable,Bool.or_eq_true] at bad
      rcases bad with (h|h)|h
      · simpa only [List.foldl_cons,List.foldl_nil,h1] using safe [1,u,v] (by simp) h
      · exact safe [2,u,v] (by simp) h
      · simpa only [List.foldl_cons,List.foldl_nil,h3] using safe [3,u,v] (by simp) h
    have stop (l : List Letter) : l.foldl f a = a := by
      induction l with
      | nil => rfl
      | cons x xs ih => rwa [List.foldl_cons,loop]
    change ok (tail.foldl f a) = true at hit
    rw [stop,ha] at hit
    contradiction

/-- The recognized even language is tested on every legal decimal word.
    Excluding actual orbits reaching Free suffices to force rejection. -/
theorem decimal_three_state_tail (f : Step) (s : State) (ok : State → Bool)
    (safe : ∀ (n : Nat) (w : List Letter), 0 < n → pairs (digits 10 n) = full w →
       (∃ d ≤ 16, Free (pairs (digits 10 (decimalOrbit n d)))) →
       ok (w.foldl f s) = false)
    (tail : List Letter) : ok ((2::tail).foldl f s) = false := by
  apply decimal_three_state_limit f s ok _ tail
  intro w _ h
  simp only [loses,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact safe _ _ h.1.1 h.1.2 (danger_sound h.1.1 16 h.2)

end Continuum
