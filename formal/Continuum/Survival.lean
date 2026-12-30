import Continuum.Projection

namespace Continuum.RA

abbrev Rows := List (List Nat)

def possible : Rows → List Nat
  | [] => List.range 19
  | [_] => List.range 19
  | w :: t :: rest =>
    let es := options w t
    let ys := possible (t :: rest)
    (List.range 19).filter fun q =>
      es.any fun e => [0,1].any fun v =>
        (q+v)/10 == e.high && ys.contains (e.next q v)

def Fits (k : Nat) : Nat → Rows → Prop
  | _, [] => True
  | n, w :: ws => view (pairs (digits 10 n)) k = w ∧ Fits k (reverseAdd n) ws

theorem survives (k : Nat) (hk : 0 < k) (rows : Rows) (n : Nat) (hn : 0 < n)
    (wide : k < (digits 10 n).length) (hf : Fits k n rows) :
    pairAt n k ∈ possible rows := by
  induction rows generalizing n with
  | nil =>
    obtain ⟨_,good,_⟩ := real_run n hn
    exact List.mem_range.mpr (Nat.lt_succ_of_le (good k (by simpa)).1)
  | cons w ws ih =>
    obtain ⟨⟨r⟩,good,sym,_⟩ := real_run n hn
    have hkw : k < (pairs (digits 10 n)).length := by simpa
    cases ws with
    | nil => exact List.mem_range.mpr (Nat.lt_succ_of_le (good k hkw).1)
    | cons t rest =>
      have size := r.size
      have hw : k < (digits 10 (reverseAdd n)).length := by omega
      rw [Fits] at hf
      have next := ih (reverseAdd n) (by unfold reverseAdd; omega) hw hf.2
      have ht := project_law r sym k hk hkw
      rw [hf.1, (show Fits k (reverseAdd n) (t :: rest) from hf.2).1] at ht
      obtain ⟨hq,v,hv,hu,hy⟩ := lift_column r good sym k hkw
      rw [possible]
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hq), ?_⟩
      refine List.any_eq_true.mpr ⟨_,ht,List.any_eq_true.mpr ⟨v, ?_, ?_⟩⟩
      · simp; omega
      · apply Bool.and_eq_true_iff.mpr
        exact ⟨beq_iff_eq.mpr hu, List.contains_iff_mem.mpr (by unfold pairAt at next; rw [hy] at next; exact next)⟩

def Excluded (rows : Rows) : Prop :=
  ∀ k n : Nat, 0 < k → 0 < n → k < (digits 10 n).length → ¬ Fits k n rows

theorem exclude {rows : Rows} (h : possible rows = []) : Excluded rows := by
  intro k n hk hn hw hf
  have := survives k hk rows n hn hw hf
  rw [h] at this
  contradiction

end Continuum.RA
