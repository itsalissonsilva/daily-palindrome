import Continuum.GapCheck

namespace Continuum
open RA EnergySearch FoldInverse Strip FactorDepth WidthReturn
namespace WidthGap

def Pref (n : Nat) (w : Word) := w.length ≤ width n ∧ At (row n) 0 w

theorem edge {i q a b h u : Nat} {t : Frame}
    (e : (u,t) ∈ Strip.next i q (a,b,h)) (w v : Word)
    (mem : v ∈ moves w t.1 t.2.1 t.2.2) :
    q::v ∈ moves (u::w) a b h := by
  simp only [Strip.next,List.mem_flatMap] at e
  obtain ⟨⟨f,j⟩,bit,ok⟩ := e
  have bj : j ∈ [0,1] := by simp [FoldInverse.bits] at bit; simp; omega
  dsimp only at ok
  by_cases he : h = 10 <;> simp only [he,ite_true,ite_false] at ok
  all_goals
    split at ok
    · rename_i checks
      simp only [List.mem_singleton,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      rw [moves]
      refine List.mem_flatMap.mpr ⟨j,bj,?_⟩
      simp only [he,ite_true,ite_false,checks.2.2.2.1,checks.2.2.1]
      exact List.mem_map.mpr ⟨v,mem,by rw [← checks.2.2.2.2]⟩
    · contradiction

theorem project (n g : Nat) (pos : 0 < n) (size : width (reverseAdd n) = width n+g)
    (w : Word) (p : Pref n w) : ∃ v ∈ go g w, Pref (reverseAdd n) v := by
  obtain ⟨⟨r⟩,good,sym,_⟩ := real_run n pos
  generalize hp : pairs (digits 10 n) = l at r good sym
  have sz := r.size
  have len : l.length = width n := by rw [←hp,pairs_length]; rfl
  have carry : r.c l.length = g := by unfold width at *; omega
  let y := row (reverseAdd n)
  have read (w : Word) (i : Nat) (fit : i+w.length ≤ l.length) (a : At l i w) :
      ∃ v ∈ moves w (frame r i).1 (frame r i).2.1 (frame r i).2.2,
        v.length = w.length ∧ At y i v := by
    induction w generalizing i with
    | nil => exact ⟨[],by simp [moves],rfl,by simp [At]⟩
    | cons u w ih =>
      rw [List.length_cons] at fit
      obtain ⟨h,t⟩ := FactorDepth.head a
      obtain ⟨v,mem,vl,z⟩ := ih (i+1) (by omega) t
      have e := live r good sym i (by omega)
      rw [h] at e
      refine ⟨digit y i::v,edge e w v mem,by simp [vl],?_⟩
      rintro (_|j) hj
      · simp
      · rw [show i+(j+1)=i+1+j by omega]
        exact z j (by simpa using hj)
  obtain ⟨fit,a⟩ := p
  change At (pairs (digits 10 n)) 0 w at a
  rw [hp] at a
  have h := read w 0 (by omega) a
  rw [entry,carry] at h
  obtain ⟨v,mem,vl,b⟩ := h
  exact ⟨v,mem,by omega,b⟩

theorem doubled (n : Nat) (pos : 0 < n) (f : Free (row n)) (w : Word) (p : Pref n w) :
    width (reverseAdd n) = width n ∧ Pref (reverseAdd n) (w.map (2*·)) := by
  obtain ⟨⟨r⟩,_,sym,_⟩ := real_run n pos
  obtain ⟨pal,final⟩ := (free_iff r sym).mp f
  have e := r.size
  rw [final,pairs_length,Nat.add_zero] at e
  have l : width (reverseAdd n) = width n := e
  have zeros (i : Nat) (hi : i ≤ (row n).length) : r.c i = 0 := by
    induction i with
    | zero => exact r.init
    | succ i ih =>
      have := ih (by omega)
      have := r.col i hi
      have := f i hi
      unfold row at *
      omega
  have fit := p.1
  refine ⟨l,by simp [l,fit],?_⟩
  intro j hj
  simp only [List.length_map] at hj
  have lt : j < (row n).length := by unfold row; rw [pairs_length]; unfold width at *; omega
  have c := r.col j lt
  rw [zeros j (by omega),zeros (j+1) lt] at c
  have a := p.2 j hj
  have ly : j < (digits 10 (reverseAdd n)).length := by rw [e]; unfold width at *; omega
  rw [Nat.zero_add] at a ⊢
  rw [get (w.map (2*·)) j (by simp [hj]),List.getElem_map,← get w j hj]
  change digit (pairs (digits 10 (reverseAdd n))) j = _
  rw [pair_at _ _ ly,← (symmetric_iff _).mp pal j ly]
  unfold row at a
  omega

theorem reach_sound (ok : Word → Bool) (k d n r : Nat) (pos : 0 < n)
    (le : d ≤ k) (bit : r ≤ 1) (size : width (decimalOrbit n d) = width n+r)
    (last : ∀ w, Pref (decimalOrbit n d) w → ok w = true)
    (w : Word) (p : Pref n w) : reach ok k r w = true := by
  induction k generalizing n d r w with
  | zero =>
    have : d = 0 := by omega
    subst d
    rw [decimalOrbit] at size
    have : r = 0 := by omega
    subst r
    exact last w p
  | succ k ih =>
    cases d with
    | zero =>
      rw [decimalOrbit] at size
      have : r = 0 := by omega
      simp [reach,this,show ok w = true from last w p]
    | succ d =>
      rw [Nat.add_comm d 1,← join] at size last
      have pn := (span n 1 pos).1
      have lo := (Layered.path _ d pn).1
      obtain ⟨g,hg,sz⟩ := DepthFamily.delta n pos
      obtain ⟨v,mem,f⟩ := project _ _ pos sz w p
      change width (decimalOrbit n 1) = width n+g at sz
      have a := ih d _ (r-g) pn (by omega) (by omega) (by omega) last v f
      rw [reach]
      simp only [Bool.or_eq_true,Bool.and_eq_true]
      by_cases z : g = 0
      · subst g
        exact .inl (.inr (List.any_eq_true.mpr ⟨v,mem,a⟩))
      · have : r = 1 := by omega
        subst r
        have : g = 1 := by omega
        subst g
        exact .inr ⟨rfl,List.any_eq_true.mpr ⟨v,mem,a⟩⟩

def Visits : Nat → Nat → Prop
  | 0, x => Free (row x)
  | d+1, x => Free (row x) ∧ ∃ k, width (decimalOrbit x k) = width x+1 ∧
      Visits d (decimalOrbit x k)

theorem first (d n : Nat) (h : Visits d n) : Free (row n) := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

theorem small_of (n : Nat) (f : Free (row n)) (w : Word) (p : Pref n w) :
    small w = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have a := p.2 i hi
  rw [Nat.zero_add,get w i hi] at a
  have fit := p.1
  have e := f i (by unfold row; rw [pairs_length]; unfold width at *; omega)
  rw [a] at e
  exact decide_eq_true e

theorem passes (d n : Nat) (pos : 0 < n) (h : Visits d n)
    (w : Word) (p : Pref n w) : chain d w = true := by
  induction d generalizing n w with
  | zero => exact small_of n h w p
  | succ d ih =>
    obtain ⟨f,k,sz,t⟩ := h
    cases k with
    | zero => simp [decimalOrbit] at sz
    | succ k =>
      obtain ⟨l,b⟩ := doubled _ pos f w p
      have bound := (span n (k+1) pos).2.2
      have pn := (span n (k+1) pos).1
      have sm : outer (decimalOrbit n (k+1)) < 10 :=
        first d _ t 0 (real_run _ pn).2.2.2
      have sl : slow (outer (decimalOrbit n (k+1))) ≤ 3 := by
        unfold slow
        repeat' first | split | omega
      have le : k ≤ 6 := by omega
      rw [Nat.add_comm k 1,← join] at sz t pn
      rw [chain,Bool.and_eq_true]
      exact ⟨small_of _ f w p,reach_sound _ 6 k (reverseAdd n) 1
        (by unfold reverseAdd; omega) le (by omega) (by rw [l]; exact sz)
        (fun v a => ih _ pn t v a) _ b⟩

theorem listed (n : Nat) (pos : 0 < n) (h : Visits 6 n) (l : Nat) (fits : l ≤ width n) :
    (row n).take l ∈ roots l := by
  have size : (row n).length = width n := pairs_length _
  induction l with
  | zero => simp [roots]
  | succ l ih =>
    have lt : l < (row n).length := by omega
    have f := first _ _ h
    have eq : (row n).take (l+1) = (row n).take l ++ [(row n)[l]] :=
      List.take_succ_eq_append_getElem lt
    rw [roots]
    refine List.mem_flatMap.mpr ⟨_,ih (by omega),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact List.mem_map.mpr ⟨digit (row n) l,List.mem_range.mpr (f _ lt),by rw [get _ _ lt,eq]⟩
    · have p : Pref n ((row n).take (l+1)) := by
        refine ⟨by rw [List.length_take]; omega,?_⟩
        intro j hj
        rw [Nat.zero_add,get _ _ (by rw [List.length_take] at hj; omega),
          get _ _ hj,List.getElem_take]
      rw [Bool.and_eq_true]
      refine ⟨?_,passes _ _ pos h _ p⟩
      by_cases z : l = 0
      · subst l
        obtain ⟨_,good,sym,nonempty⟩ := real_run n pos
        change Good (row n) at good
        have s := sym 0 nonempty
        have hi := (good _ (show (row n).length-1 < (row n).length by omega)).2 (by omega)
        change digit (row n) 0 = digit (row n) ((row n).length-1-0) at s
        rw [Nat.sub_zero,get _ _ lt] at s
        have ne : (row n)[0] ≠ 0 := by omega
        simp [eq]
        exact ne
      · simp [z]

theorem visits_of (d n : Nat) (pos : 0 < n) (f : Free (row n))
    (h : ∀ i ≤ d, ∃ t, width (decimalOrbit n t) = width n+i ∧ Free (row (decimalOrbit n t))) :
    Visits d n := by
  induction d generalizing n with
  | zero => exact f
  | succ d ih =>
    obtain ⟨t,e,b⟩ := h 1 (by omega)
    refine ⟨f,t,e,ih _ (span n t pos).1 b ?_⟩
    intro i hi
    by_cases z : i = 0
    · exact ⟨0,by simp [decimalOrbit,z],b⟩
    obtain ⟨s,a,c⟩ := h (i+1) (by omega)
    have ts : t ≤ s := by
      apply Nat.le_of_not_gt
      intro gt
      have w := (Layered.path _ (t-s) (span n s pos).1).1
      rw [join,show s+(t-s)=t by omega] at w
      omega
    refine ⟨s-t,?_⟩
    rw [join,show t+(s-t)=s by omega]
    exact ⟨by omega,c⟩

theorem absent {w : Word} {l : List Word} (e : l = []) (m : w ∈ l) : False := by
  rw [e] at m
  contradiction

end WidthGap
open WidthGap

theorem decimal_width_gap (he : roots 7 = []) (n w : Nat) (pos : 0 < n) (wide : 7 ≤ w) :
    ∃ i ≤ 6, ∀ t, width (decimalOrbit n t) = w+i → ¬ Free (row (decimalOrbit n t)) := by
  apply Classical.byContradiction
  intro no
  have h (i : Nat) (le : i ≤ 6) :
      ∃ t, width (decimalOrbit n t) = w+i ∧ Free (row (decimalOrbit n t)) := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨i,le,fun t a b => bad ⟨t,a,b⟩⟩
  obtain ⟨s,a,b⟩ := h 0 (by omega)
  have v : Visits 6 (decimalOrbit n s) := by
    apply visits_of 6 _ (span n s pos).1 b
    intro i hi
    by_cases z : i = 0
    · exact ⟨0,by simp [decimalOrbit,z],b⟩
    obtain ⟨t,e,u⟩ := h i hi
    have st : s ≤ t := by
      apply Nat.le_of_not_gt
      intro gt
      have le := (Layered.path _ (s-t) (span n t pos).1).1
      rw [join,show t+(s-t)=s by omega] at le
      omega
    refine ⟨t-s,?_⟩
    rw [join,show s+(t-s)=t by omega]
    exact ⟨by omega,u⟩
  have bad := listed _ (span n s pos).1 v 7 (by omega)
  exact absent he bad

theorem decimal_palindrome_width_gap (he : roots 7 = []) (n w : Nat) (pos : 0 < n) (wide : 7 ≤ w) :
    ∃ i ≤ 6, ∀ t, 0 < t → width (decimalOrbit n t) = w+i →
      ¬ IsPalindrome 10 (decimalOrbit n t) := by
  obtain ⟨i,le,h⟩ := decimal_width_gap he n w pos wide
  refine ⟨i,le,?_⟩
  rintro (_|t) ht sz pal
  · omega
  have p := (span n t pos).1
  rcases (decimal_palindrome_criterion _ p).mp pal with f|f
  · have e := (doubled _ p f [] ⟨by simp,by simp [At]⟩).1
    rw [decimalOrbit,e] at sz
    exact h t sz f
  · exact h (t+1) sz (FirstDepth.special _ p f)

end Continuum

#print axioms Continuum.decimal_width_gap
#print axioms Continuum.decimal_palindrome_width_gap
