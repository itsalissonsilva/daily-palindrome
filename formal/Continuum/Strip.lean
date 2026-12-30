import Continuum.Rooted

namespace Continuum
open RA EnergySearch FoldInverse
namespace Strip

/-- Low incoming bit, high outgoing bit and the pending high digit.
    Sentinel 10 means no growth. -/
abbrev Frame := Nat × Nat × Nat
abbrev Stack := Frame × Frame × Frame

def start (g : Nat) : Frame := (0,g,if g = 0 then 10 else 1)
def begins : List Stack :=
  [0,1].flatMap fun x => [0,1].flatMap fun y =>
    [0,1].map fun z => (start x,start y,start z)

def frame {p y : List Nat} (r : Run p y 0) (i : Nat) : Frame :=
  (r.c i,r.c (p.length-i),if r.c p.length = 0 then 10 else digit y (p.length-i))

def next (i q : Nat) (s : Frame) : List (Nat × Frame) :=
  let (a,b,h) := s
  bits.flatMap fun (f,e) =>
    let u := if h = 10 then (q+10*(f+b)-a-e)/2 else q+10*f-a-h
    let z := (u+e)%10
    if u ≤ 18 ∧ (i = 0 → 0 < u) ∧ (u+a)/10 = f ∧ (u+e)/10 = b ∧
        q = (u+a)%10 + (if h = 10 then z else h) then
      [(u,f,e,if h = 10 then 10 else z)]
    else []

theorem entry {p y : List Nat} (r : Run p y 0) :
    frame r 0 = start (r.c p.length) := by
  simp only [frame,start,r.init,Nat.sub_zero,r.last]
  have := r.bit p.length
  split <;> simp_all <;> omega

theorem live {p y : List Nat} (r : Run p y 0) (good : Good p)
    (sym : ∀ j < p.length, digit p j = digit p (p.length-1-j))
    (i : Nat) (lt : i < p.length) :
    (digit p i,frame r (i+1)) ∈ next i (digit (pairs y) i) (frame r i) := by
  have size := r.size
  have bit := r.bit p.length
  have s := sym i lt
  have l := r.col i lt
  have h := r.col (p.length-1-i) (by omega)
  rw [← s, show p.length-1-i+1 = p.length-i by omega] at h
  have lb := (r.valid i (by omega)).1
  have hb := (r.valid (p.length-1-i) (by omega)).1
  have v := pair_at y i (by omega)
  let d := if r.c p.length = 0 then 10 else digit y (p.length-i)
  have eqD : d = 10 ↔ r.c p.length = 0 := by
    unfold d
    split
    · simp_all
    · have := (r.valid (p.length-i) (by omega)).1
      omega
  have out : digit (pairs y) i = digit y i +
      (if d = 10 then digit y (p.length-1-i) else d) := by
    rw [v]
    by_cases b : r.c p.length = 0
    · rw [ite_eq_left (eqD.mpr b),show y.length-1-i = p.length-1-i by omega]
    rw [ite_eq_right (mt eqD.mp b),show y.length-1-i = p.length-i by omega]
    simp [d,b]
  have eq : (if d = 10 then
      (digit (pairs y) i + 10*(r.c (i+1)+r.c (p.length-i))-r.c i-r.c (p.length-1-i))/2
      else digit (pairs y) i+10*r.c (i+1)-r.c i-d) = digit p i := by
    by_cases b : d = 10 <;> simp [b] at out ⊢ <;> omega
  change _ ∈ next _ _ (r.c i,r.c (p.length-i),d)
  unfold next
  apply List.mem_flatMap.mpr
  refine ⟨(r.c (i+1),r.c (p.length-1-i)),?_,?_⟩
  · have := r.bit (i+1)
    have := r.bit (p.length-1-i)
    simp [bits]; omega
  dsimp only
  rw [eq,show (digit p i+r.c i)%10 = digit y i by omega,
    show (digit p i+r.c (p.length-1-i))%10 = digit y (p.length-1-i) by omega,ite_eq_left]
  · simp only [frame,List.mem_singleton,eqD,show p.length-1-i = p.length-(i+1) by omega]
  · refine ⟨(good i lt).1,?_,by omega,by omega,out⟩
    intro e
    rw [s]
    exact (good _ (by omega)).2 (by omega)

def advance3 (i q : Nat) (s : Stack) : List Stack :=
  (next i q s.1).flatMap fun a =>
    (next i a.1 s.2.1).flatMap fun b =>
      (next i b.1 s.2.2).map fun c => (a.2,b.2,c.2)

def scan (w : List Nat) : Nat → List Stack
  | 0 => begins
  | i+1 => ((scan w i).flatMap (advance3 i (digit w i))).eraseDups

theorem survives (n : Nat) (pos : 0 < n) (w : List Nat)
    (fits : w.length ≤ width n)
    (pre : w <+: row (reverseAdd (reverseAdd (reverseAdd n)))) :
    scan w w.length ≠ [] := by
  have p : 0 < reverseAdd n := by unfold reverseAdd; omega
  have q : 0 < reverseAdd (reverseAdd n) := by unfold reverseAdd; omega
  obtain ⟨⟨c⟩,gc,sc,_⟩ := real_run n pos
  obtain ⟨⟨b⟩,gb,sb,_⟩ := real_run _ p
  obtain ⟨⟨a⟩,ga,sa,_⟩ := real_run _ q
  have sz := c.size
  have tz := b.size
  rw [pairs_length] at sz tz
  unfold width at fits
  have inv (k : Nat) (hk : k ≤ w.length) :
      (frame a k,frame b k,frame c k) ∈ scan w k := by
    induction k with
    | zero =>
      rw [scan,entry,entry,entry]
      have bit (u : Nat) (le : u ≤ 1) : u ∈ [0,1] := by simp; omega
      exact List.mem_flatMap.mpr ⟨_,bit _ (a.bit _),List.mem_flatMap.mpr
        ⟨_,bit _ (b.bit _),List.mem_map.mpr ⟨_,bit _ (c.bit _),rfl⟩⟩⟩
    | succ i ih =>
      have lt : i < w.length := hk
      have eql : digit w i = digit (row (reverseAdd (reverseAdd (reverseAdd n)))) i := by
        rw [get w i lt,pre.getElem lt, get _ _ (by have := pre.length_le; omega)]
      rw [scan,List.mem_eraseDups,eql]
      apply List.mem_flatMap.mpr
      refine ⟨_,ih (by omega),?_⟩
      exact List.mem_flatMap.mpr ⟨_,live a ga sa i (by rw [pairs_length]; omega),
        List.mem_flatMap.mpr ⟨_,live b gb sb i (by rw [pairs_length]; omega),
        List.mem_map.mpr ⟨_,live c gc sc i (by rw [pairs_length]; omega),rfl⟩⟩⟩
  intro e
  have h := inv _ (Nat.le_refl _)
  rw [e] at h
  contradiction

def forbidden : List Nat := [6,9,9,10,12,11,4,8,11,11,16,8,9,10,11]

end Strip
open Strip

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
theorem decimal_three_layer_exclusion (n : Nat) (pos : 0 < n) (wide : 15 ≤ width n) :
    ¬ forbidden <+: row (reverseAdd (reverseAdd (reverseAdd n))) := by
  intro pre
  exact survives n pos forbidden wide pre (by decide +kernel)

end Continuum
