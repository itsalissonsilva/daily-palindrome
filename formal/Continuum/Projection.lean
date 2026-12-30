import Continuum.Edges
namespace Continuum.RA

def view (p : List Nat) (k : Nat) := (List.range k).map (digit p)

def scan (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | i+1 => (f i + scan f s i) / 10

def lo (w : List Nat) := scan (digit w) 0
def hi (w : List Nat) (u : Nat) := scan (fun i => digit w (w.length-1-i)) u

def top (w : List Nat) (u i : Nat) :=
  (digit w i + hi w u (w.length-1-i)) % 10

def project (w : List Nat) (u : Nat) :=
  (List.range w.length).map fun i =>
    (digit w i + lo w i) % 10 +
    if hi w u w.length = 0 then top w u i
    else if i = 0 then 1 else top w u (i-1)

def tag (w : List Nat) (u : Nat) : Edge :=
  ⟨lo w w.length, u, if hi w u w.length = 0 then none else some (top w u (w.length-1))⟩

def options (w target : List Nat) : List Edge :=
  ([0,1].filter fun u => project w u == target).map (tag w)

@[simp] theorem view_len (p : List Nat) (k : Nat) : (view p k).length = k := by simp [view]
theorem view_digit (p : List Nat) {i k : Nat} (h : i < k) :
    digit (view p k) i = digit p i := by
  rw [get _ _ (by simpa)]
  simp [view]

variable {p y : List Nat}

theorem project_law (r : Run p y 0)
    (sym : ∀ i < p.length, digit p i = digit p (p.length-1-i))
    (k : Nat) (hk : 0 < k) (hk' : k < p.length) :
    boundary r k ∈ options (view p k) (view (pairs y) k) := by
  let u := r.c (p.length-k)
  have hs := r.size
  have hc := r.bit p.length
  have col : ∀ i < p.length,
      r.c (i+1) = (digit p i + r.c i)/10 ∧
      digit y i = (digit p i + r.c i)%10 := by
    intro i h
    have := r.col i h
    have := (r.valid i (by omega)).1
    constructor <;> omega
  have l : ∀ i ≤ k, lo (view p k) i = r.c i := by
    intro i
    induction i with
    | zero => exact fun _ => r.init.symm
    | succ i ih =>
      intro h
      change (digit (view p k) i + lo (view p k) i)/10 = _
      rw [view_digit p h, ih (by omega), (col i (by omega)).1]
  have h : ∀ i ≤ k, hi (view p k) u i = r.c (p.length-k+i) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro e
      change (digit (view p k) ((view p k).length-1-i) + hi (view p k) u i)/10 = _
      rw [view_len, view_digit p (by omega), ih (by omega), sym _ (by omega),
          show p.length-1-(k-1-i) = p.length-k+i by omega,
          ← (col (p.length-k+i) (by omega)).1, Nat.add_assoc]
  have hl := h k (by omega)
  rw [Nat.sub_add_cancel (by omega : k ≤ p.length)] at hl
  have t : ∀ i < k, top (view p k) u i = digit y (p.length-1-i) := by
    intro i e
    rw [top, view_len, view_digit p e, h _ (by omega),
        show p.length-k+(k-1-i) = p.length-1-i by omega,
        sym i (by omega), ← (col _ (by omega)).2]
  have out : project (view p k) u = view (pairs y) k := by
    unfold project
    rw [view_len]
    apply List.map_congr_left
    intro i e
    have ei := List.mem_range.mp e
    rw [view_digit p ei, l _ (by omega), ← (col i (by omega)).2, hl,
        pair_at y i (by omega)]
    by_cases he : r.c p.length = 0
    · rw [ite_eq_left he, t i ei, show y.length = p.length by omega]
    · rw [ite_eq_right he, show y.length-1 = p.length by omega]
      by_cases hz : i = 0
      · subst i; simp [r.last, show r.c p.length = 1 by omega]
      · rw [ite_eq_right hz, t _ (by omega), show p.length-1-(i-1) = p.length-i by omega]
  apply List.mem_map.mpr
  refine ⟨u, List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr out⟩, ?_⟩
  · have : u ≤ 1 := r.bit _
    simp; omega
  · rw [tag, view_len, l k (by omega), hl, t _ (by omega),
        show p.length-1-(k-1) = p.length-k by omega]
    rfl

end Continuum.RA
