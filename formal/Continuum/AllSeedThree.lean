import Continuum.ThreeStates
import Continuum.EnergyAge

namespace Continuum
open RA ThreeStates EnergySearch

namespace AllSeedThree

def letter (n : Nat) : Letter := ⟨n%19,by omega⟩

def test (w : List Letter) :=
  let n := val (ThreeStates.split w)
  let ds := digits 10 n
  decide (0 < n) && (pairs ds == full w) && danger 23 ds

def obstruct (a : Nat) (b : Letter) :=
  test [letter a,b] || (decide (a ≤ 8) && test [letter (2*a),b] && test [letter (2*a+1),b])

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem table :
    (∀ i : Fin 18, test [letter (i.val+1)] = true) ∧
    (∀ i : Fin 10, ∀ b : Letter, obstruct (i.val+1) b = true) := by decide +kernel

theorem boundary (n : Nat) (hn : 0 < n) :
    let y := reverseAdd n
    width y ≤ width n + 1 ∧
    (width n < width y → 1 ≤ outer y ∧ outer y ≤ 10) ∧
    (outer n ≤ 8 → width y = width n ∧
      (outer y = 2 * outer n ∨ outer y = 2 * outer n + 1)) := by
  obtain ⟨⟨r⟩,_,sym,pos⟩ := real_run n hn
  dsimp only
  unfold width outer
  rw [← pairs_length (digits 10 n)]
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have size := r.size
  have bit := r.bit p.length
  have lo := r.col 0 pos
  rw [r.init] at lo
  have bot := r.bound 0 pos
  have hi := r.col (p.length-1) (by omega)
  have top := r.bound (p.length-1) (by omega)
  have sy := sym 0 pos
  rw [Nat.sub_zero] at sy
  rw [← sy, show p.length-1+1 = p.length by omega] at hi
  have := r.bit (p.length-1)
  rw [pair_at _ _ (by omega), Nat.sub_zero]
  refine ⟨by omega,?_,?_⟩
  · intro g
    rw [show y.length-1 = p.length by omega,r.last]
    omega
  · intro h
    have hw : y.length = p.length := by omega
    rw [hw]
    omega

theorem fresh (n : Nat) (hn : 0 < n) :
    ∃ t, width (decimalOrbit n t) % 2 = 0 ∧
      1 ≤ outer (decimalOrbit n t) ∧ outer (decimalOrbit n t) ≤ 10 := by
  let w := 2*width n + 2
  have small : width n < w := by unfold w; omega
  have cross (k : Nat) (le : w ≤ width (decimalOrbit n k)) :
      ∃ t, width (decimalOrbit n t) = w ∧
        1 ≤ outer (decimalOrbit n t) ∧ outer (decimalOrbit n t) ≤ 10 := by
    induction k with
    | zero => rw [decimalOrbit] at le; omega
    | succ k ih =>
      by_cases prev : w ≤ width (decimalOrbit n k)
      · exact ih prev
      have b := boundary _ (span n k hn).1
      dsimp only at b
      rw [decimalOrbit] at le
      refine ⟨k+1,?_⟩
      rw [decimalOrbit]
      exact ⟨by omega,b.2.1 (by omega)⟩
  let k := 4*w+4
  have b := span n k hn
  have := bounds (outer (decimalOrbit n k))
  dsimp only at b
  have upper : w ≤ width (decimalOrbit n k) := by
    have : k = 4*w+4 := rfl
    omega
  obtain ⟨t,h,l,u⟩ := cross k upper
  exact ⟨t,by rw [h]; unfold w; omega,l,u⟩

def live (f : Step) (ok : State → Bool) (a : State) :=
  ∃ l : List Letter, ok (l.foldl f a) = true

end AllSeedThree
open AllSeedThree

/-- Even the leading letters of the even rows of any positive orbit
    cannot all be productive in a safe single three-interior-state machine. -/
theorem decimal_three_state_all_seeds (f : Step) (s : State) (ok : State → Bool)
    (safe : ∀ (m : Nat) (w : List Letter), 0 < m → pairs (digits 10 m) = full w →
       (∃ d ≤ 23, Free (pairs (digits 10 (decimalOrbit m d)))) →
       ok (w.foldl f s) = false)
    (n : Nat) (hn : 0 < n)
    (covers : ∀ t, width (decimalOrbit n t) % 2 = 0 →
      live f ok (f s (letter (outer (decimalOrbit n t))))) : False := by
  have reject (w : List Letter) (h : test w = true) : ok (w.foldl f s) = false := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact safe _ _ h.1.1 h.1.2 (danger_sound h.1.1 23 h.2)
  have dead : ¬live f ok (f s 2) := by
    rintro ⟨l,e⟩
    have h := decimal_three_state_tail f s ok (by
      rintro m w hm eq ⟨d,le,hit⟩
      exact safe m w hm eq ⟨d,by omega,hit⟩) l
    change ok (l.foldl f (f s 2)) = false at h
    rw [h] at e
    contradiction
  have single (a : Nat) (lo : 1 ≤ a) (hi : a ≤ 18) : ok (f s (letter a)) = false := by
    have h := table.1 ⟨a-1,by omega⟩
    dsimp only at h
    rw [Nat.sub_add_cancel lo] at h
    exact reject _ h
  obtain ⟨t,even,lo,hi⟩ := fresh n hn
  let a := outer (decimalOrbit n t)
  have liveA := covers t even
  obtain ⟨l,h⟩ := liveA
  obtain ⟨b,v,hb,hv⟩ := edge f ok _ l (single a lo (by unfold a; omega)) h
  have bD : b ≠ f s 2 := fun e => dead (e ▸ (show live f ok b from ⟨[v],hv⟩))
  have bC : b ≠ f b v := by intro e; rw [← e,hb] at hv; contradiction
  have DC : f s 2 ≠ f b v := fun e => dead ⟨[],by simp only [List.foldl_nil,e,hv]⟩
  have forced (x : Nat) (xl : 1 ≤ x) (xh : x ≤ 18) (alive : live f ok (f s (letter x))) :
      test [letter x,v] = false := by
    have neq : f s (letter x) ≠ f s 2 := fun e => dead (e ▸ alive)
    have ne : f s (letter x) ≠ f b v := by
      intro e
      have r := single x xl xh
      rw [e,hv] at r
      contradiction
    have eq := third b _ _ _ bD bC DC neq ne
    cases htest : test [letter x,v] with
    | false => rfl
    | true =>
      have no := reject _ htest
      simp only [List.foldl_cons,List.foldl_nil,eq,hv] at no
      exact no
  have q := table.2 ⟨a-1,by unfold a; omega⟩ v
  dsimp only at q
  have al : 1 ≤ a := lo
  rw [Nat.sub_add_cancel al,obstruct,forced a lo (by unfold a; omega) (covers t even)] at q
  simp only [Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at q
  have ax : a ≤ 8 := q.1.1
  obtain ⟨eq,alt⟩ := (boundary _ (span n t hn).1).2.2 ax
  have ev : width (decimalOrbit n (t+1)) % 2 = 0 := by rwa [decimalOrbit,eq]
  have more := covers (t+1) ev
  rw [decimalOrbit] at more
  change outer (reverseAdd (decimalOrbit n t)) = 2*a ∨
    outer (reverseAdd (decimalOrbit n t)) = 2*a+1 at alt
  rcases alt with e|e
  · rw [e] at more
    have := forced _ (by omega) (by omega) more
    rw [q.1.2] at this
    contradiction
  · rw [e] at more
    have := forced _ (by omega) (by omega) more
    rw [q.2] at this
    contradiction

end Continuum
