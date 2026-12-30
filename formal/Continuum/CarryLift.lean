import Continuum.OrderedSpeed

namespace Continuum
open RA EnergySearch FoldInverse WidthReturn
namespace CarryLift

/-- Only the input width and carries c(0)..c(w) are read. -/
structure Layer where
  w : Nat
  c : Nat → Nat

def grow (a : Layer) := a.c a.w
def size (a : Layer) := a.w + grow a
def mirrorAt (a : Layer) (i : Nat) := size a - 1 - i
def input (a : Layer) (i : Nat) := a.c i + a.c (mirrorAt a i)
def out (a : Layer) (i : Nat) :=
  if i < a.w then a.c (i+1) else 0
def charge (a : Layer) (i : Nat) := 10*(out a i + out a (mirrorAt a i))

def addLayer (e : Layer → Nat → Nat) (a : Layer) (f : Nat → Nat) (i : Nat) :=
  if i < size a then
    e a i + if grow a = 0 then 2*f i else f i + f (mirrorAt a i)
  else 0

/-- Newest layer first. -/
def total (e : Layer → Nat → Nat) : List Layer → Nat → Nat
  | [], _ => 0
  | a::ls, i => addLayer e a (total e ls) i

def stays : List Layer → Nat
  | [] => 0
  | a::ls => if grow a = 0 then stays ls+1 else stays ls

def spread (n : Nat) : Nat → Nat → Nat
  | 0, i => digit (row n) i
  | k+1, i =>
    if i < width n + k + 1 then spread n k i + spread n k (width n+k-i) else 0

def Genuine (n : Nat) (a : Layer) :=
  ∃ r : Run (row n) (digits 10 (reverseAdd n)) 0, a = ⟨width n,r.c⟩

def History (n : Nat) : List Layer → Prop
  | [] => True
  | a::ls => History n ls ∧ Genuine (decimalOrbit n ls.length) a

theorem exists_history (n t : Nat) (pos : 0 < n) :
    ∃ ls : List Layer, ls.length = t ∧ History n ls := by
  induction t with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ t ih =>
    obtain ⟨ls,len,ok⟩ := ih
    obtain ⟨⟨r⟩,_⟩ := real_run _ (span n ls.length pos).1
    exact ⟨⟨width (decimalOrbit n ls.length),r.c⟩::ls,by simp [len],ok,r,rfl⟩

theorem layer (n : Nat) (pos : 0 < n) (a : Layer) (ok : Genuine n a) :
    width n = a.w ∧ width (reverseAdd n) = size a ∧ grow a ≤ 1 ∧
    ∀ i < size a, digit (row (reverseAdd n)) i + charge a i =
      input a i + (if grow a = 0 then 2*digit (row n) i
                   else digit (row n) i + digit (row n) (mirrorAt a i)) := by
  obtain ⟨r,rfl⟩ := ok
  let a : Layer := ⟨width n,r.c⟩
  have l : (row n).length = width n := pairs_length _
  have sz := r.size
  rw [l] at sz
  change width (reverseAdd n) = size a at sz
  refine ⟨rfl,sz,r.bit _,?_⟩
  intro i hi
  change i < size a at hi
  have m : mirrorAt a i < size a := by unfold mirrorAt; omega
  have col (j : Nat) (hj : j < size a) :
      digit (digits 10 (reverseAdd n)) j + 10*out a j = digit (row n) j + a.c j := by
    by_cases h : j < width n
    · rw [out,ite_eq_left (show j < a.w from h)]
      exact (r.col _ (by omega)).symm
    have e : j = (row n).length := by
      have := r.bit (width n)
      change j < width n + r.c (width n) at hj
      omega
    rw [out,ite_eq_right (show ¬j < a.w from h),e,r.last]
    simp [digit,a]
  have h := col i hi
  have k := col _ m
  change digit (pairs (digits 10 (reverseAdd n))) i + charge a i = input a i + _
  rw [pair_at _ _ (show i < width (reverseAdd n) by omega)]
  have q : (digits 10 (reverseAdd n)).length-1-i = mirrorAt a i := by
    change width (reverseAdd n)-1-i = _
    rw [sz]; rfl
  rw [q]
  change _ = input a i + (if grow a = 0 then 2*digit (row n) i
      else digit (row n) i + digit (row n) (mirrorAt a i))
  unfold charge input
  split
  · rename_i g
    have w : size a = width n := by rw [size,g]; rfl
    have b := (real_run n pos).2.2.1 i (show i < (row n).length by omega)
    change digit (row n) i = digit (row n) ((row n).length-1-i) at b
    rw [l,← w] at b
    change digit (row n) i = digit (row n) (mirrorAt a i) at b
    omega
  · omega

theorem pad (p : List Nat) (i : Nat) (h : p.length ≤ i) : digit p i = 0 := by
  simp [digit,List.getElem?_eq_none h]

theorem spread_pad (n g i : Nat) (h : width n+g ≤ i) : spread n g i = 0 := by
  cases g with
  | zero =>
    rw [spread]
    exact pad _ _ (by unfold row; rw [pairs_length]; unfold width at h; omega)
  | succ g => rw [spread,ite_eq_right (by omega)]

def Lift (n : Nat) (ls : List Layer) (g : Nat) :=
  width (decimalOrbit n ls.length) = width n + g ∧ ls.length = g + stays ls ∧
  ∀ i, digit (row (decimalOrbit n ls.length)) i + total charge ls i =
    total input ls i + 2^stays ls * spread n g i

theorem lift (n : Nat) (pos : 0 < n) (ls : List Layer) (ok : History n ls) :
    ∃ g, Lift n ls g := by
  induction ls with
  | nil =>
    refine ⟨0,rfl,rfl,?_⟩
    simp [decimalOrbit,spread,total,stays]
  | cons a ls ih =>
    obtain ⟨prev,h⟩ := ok
    obtain ⟨g,sz,len,recall⟩ := ih prev
    obtain ⟨w,v,b,col⟩ := layer _ (span n ls.length pos).1 _ h
    have widthEq : size a = width n + (g + grow a) := by unfold size; omega
    refine ⟨g+grow a,?_⟩
    unfold Lift
    rw [List.length_cons,decimalOrbit]
    refine ⟨v.trans widthEq,by rw [stays]; split <;> omega,?_⟩
    intro i
    rw [total,total,addLayer,addLayer]
    by_cases hi : i < size a
    · rw [ite_eq_left hi,ite_eq_left hi,stays]
      have m := recall i
      have k := col i hi
      by_cases z : grow a = 0
      · simp only [z,ite_true,Nat.add_zero,Nat.pow_succ,Nat.mul_right_comm (2^stays ls) 2] at k ⊢
        omega
      · have e : grow a = 1 := by omega
        have fi := recall (mirrorAt a i)
        simp only [z,ite_false] at k ⊢
        have mi : mirrorAt a i = width n + g - i := by unfold mirrorAt; omega
        rw [e,spread,ite_eq_left (by omega),← mi,Nat.mul_add]
        omega
    · rw [ite_eq_right hi,ite_eq_right hi,spread_pad n _ _ (by omega),
        pad _ _ (by unfold row; rw [pairs_length]; unfold width at v; omega)]
      simp

def decode (ls : List Layer) (i : Nat) :=
  (total input ls i + 32 - (total charge ls i % 32)) % 32

theorem decode_ok (n : Nat) (pos : 0 < n) (ls : List Layer) (ok : History n ls)
    (s : 5 ≤ stays ls) (i : Nat) (hi : i < width (decimalOrbit n ls.length)) :
    decode ls i = digit (row (decimalOrbit n ls.length)) i := by
  obtain ⟨g,_,_,eq⟩ := lift _ pos _ ok
  have bound := (real_run _ (span n ls.length pos).1).2.1 i
    (show i < (row (decimalOrbit n ls.length)).length by
      unfold row; rw [pairs_length]; exact hi)
  change digit (row (decimalOrbit n ls.length)) i ≤ 18 ∧ _ at bound
  have f : 2^stays ls * spread n g i =
      32 * (2^(stays ls-5) * spread n g i) := by
    rw [← Nat.mul_assoc,show 32 = 2^5 by rfl,← Nat.pow_add,
      show 5+(stays ls-5) = stays ls by omega]
  have e := eq i
  rw [f] at e
  unfold decode
  omega

theorem five (n : Nat) (pos : 0 < n) (ls : List Layer) (ok : History n ls)
    (wide : 2 ≤ width n) (h : 11 ≤ ls.length) : 5 ≤ stays ls := by
  obtain ⟨g,w,len,_⟩ := lift _ pos _ ok
  have s := decimal_ordered_speed n ls.length pos wide (by omega)
  omega

end CarryLift
open CarryLift

/-- Exact identity for all columns at every depth, including the exterior. -/
theorem decimal_ordered_lift (n : Nat) (pos : 0 < n) (ls : List Layer) (ok : History n ls) :
    ∃ g, Lift n ls g := lift n pos ls ok

/-- Eleven recent carry layers suffice for this arithmetic decoder. -/
theorem decimal_carry_decoder (n : Nat) (pos : 0 < n) (ls : List Layer) (ok : History n ls)
    (wide : 2 ≤ width n) (len : 11 ≤ ls.length) :
    Free (row (decimalOrbit n ls.length)) ↔
      ∀ i < width (decimalOrbit n ls.length), decode ls i < 10 := by
  unfold Free
  have sz : (row (decimalOrbit n ls.length)).length = width (decimalOrbit n ls.length) :=
    pairs_length _
  rw [sz]
  constructor <;> intro h i hi
  · rw [decode_ok _ pos _ ok (five _ pos _ ok wide len) _ hi]
    exact h i hi
  · rw [← decode_ok _ pos _ ok (five _ pos _ ok wide len) _ hi]
    exact h i hi

/-- Still conditional. The remaining hypothesis is a carry-only condition. -/
theorem decimal_carry_persistence
    (h : ∀ j, ∀ ls : List Layer, ls.length = 11 → History (decimalOrbit 196 j) ls →
      ∃ i < width (decimalOrbit 196 (j+11)), 10 ≤ decode ls i) :
    ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  intro t pt pal
  obtain ⟨d,f⟩ := FirstDepth.first_of_hit t pt pal
  have age := (decimal_first_depth d f).1
  let j := d-11
  have p := (span 196 j (by decide)).1
  obtain ⟨ls,len,ok⟩ := exists_history _ 11 p
  obtain ⟨i,hi,hot⟩ := h j ls len ok
  have wide : 2 ≤ width (decimalOrbit 196 j) :=
    Nat.le_trans (show 2 ≤ width 196 by decide +kernel) (Layered.path _ _ (by decide)).1
  have eq := decimal_carry_decoder _ p _ ok wide (by omega)
  rw [join,len,show j+11 = d by unfold j; omega] at eq
  rw [show j+11 = d by unfold j; omega] at hi
  exact Nat.not_lt_of_ge hot (eq.mp f.1 i hi)

end Continuum
#print axioms Continuum.decimal_ordered_lift
#print axioms Continuum.decimal_carry_decoder
#print axioms Continuum.decimal_carry_persistence
