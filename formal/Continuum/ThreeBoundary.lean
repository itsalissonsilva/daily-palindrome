import Std

/- The temporal operator in THREE_BOUNDARY.md is (T-2)/2 modulo 9.
   Its convenient integral representative is 5T-1. -/
namespace Continuum.ThreeBoundary

abbrev Seq := Nat → Int
def step (x : Seq) : Seq := fun i => 5*x (i+1) - x i
def tower (x : Seq) : Nat → Seq
  | 0 => x
  | j+1 => tower (step x) j

/-- The flux changes by a fixed nonzero multiple of three every three pairs. -/
theorem drift (s0 s1 s2 s3 a b c r : Int)
    (same : a%3 = r%3 ∧ b%3 = r%3)
    (total : a+b+c = 6*r)
    (h0 : s1%9 = (4*s0+4*a)%9)
    (h1 : s2%9 = (4*s1+4*b)%9)
    (h2 : s3%9 = (4*s2+4*c)%9) :
    s3%9 = (s0+6*r)%9 := by omega

/-- A solution of the homogeneous first-order equation flips sign after
    any odd multiple of three steps. -/
theorem flip (v : Seq) (h : ∀ i, step v i % 9 = 0) (n i : Nat) :
    (v (i+(6*n+3)) + v i) % 9 = 0 := by
  have three : ∀ k, (v (k+3) + v k) % 9 = 0 := by
    intro k
    have a := h k
    have b := h (k+1)
    have c := h (k+2)
    unfold step at a b c
    have he : v (k+3) + v k =
        9 * (14*v (k+3) - (5*v (k+1)-v k)/9 -
          5*((5*v (k+2)-v (k+1))/9) - 25*((5*v (k+3)-v (k+2))/9)) := by
      change (5*v (k+2)-v (k+1))%9 = 0 at b
      change (5*v (k+3)-v (k+2))%9 = 0 at c
      omega
    rw [he, Int.mul_emod_right]
  induction n with
  | zero => simpa using three i
  | succ n ih =>
    have a := three (i+(6*n+3))
    have b := three (i+(6*n+3)+3)
    have e : i+(6*(n+1)+3) = i+(6*n+3)+3+3 := by omega
    rw [e]
    omega

theorem anti (j : Nat) (x : Seq) (h : ∀ i, tower x j i % 9 = 0) :
    ∃ n : Nat, ∀ i, (x (i+(6*n+3)) + x i) % 9 = 0 := by
  induction j generalizing x with
  | zero =>
    change ∀ i, x i % 9 = 0 at h
    exact ⟨0, fun i => by have a := h i; have b := h (i+(6*0+3)); omega⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih (step x) h
    let d := 6*n+3
    let v : Seq := fun i => x (i+d) + x i
    have hv : ∀ i, step v i % 9 = 0 := by
      intro i
      have a := hn i
      change (step x (i+d) + step x i) % 9 = 0 at a
      unfold step at *
      dsimp [v]
      rw [show i+1+d = i+d+1 by omega]
      omega
    have thrice : ∀ i, (x (i+d+d+d) + x i - 3*v i) % 9 = 0 := by
      intro i
      have a : (v (i+d) + v i) % 9 = 0 := flip v hv n i
      have b : (v (i+d+d) + v (i+d)) % 9 = 0 := flip v hv n (i+d)
      dsimp [v] at *
      omega
    refine ⟨9*n+4, ?_⟩
    intro i
    let k := i+d+d+d
    let l := k+d+d+d
    have a := thrice i
    have b := thrice k
    have c := thrice l
    have u : (v k + v i) % 9 = 0 := by
      rw [show k = i+(6*(3*n+1)+3) by unfold k d; omega]
      exact flip v hv _ _
    have w : (v l + v k) % 9 = 0 := by
      rw [show l = k+(6*(3*n+1)+3) by unfold l d; omega]
      exact flip v hv _ _
    change (x k + x i - 3*v i) % 9 = 0 at a
    change (x l + x k - 3*v k) % 9 = 0 at b
    rw [show i+(6*(9*n+4)+3) = l+d+d+d by unfold l k d; omega]
    omega

theorem constant_shift (j : Nat) (x : Seq) (c : Int) (hc : c = 3 ∨ c = -3) :
    ∀ i, tower (fun t => x t - c) j i % 9 = (tower x j i - c) % 9 := by
  have congr : ∀ (n : Nat) (u v : Seq), (∀ i, u i % 9 = (v i - c) % 9) →
      ∀ i, tower u n i % 9 = (tower v n i - c) % 9 := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro u v h
      apply ih (step u) (step v)
      intro i
      have a := h i
      have b := h (i+1)
      unfold step
      omega
  exact congr j _ _ (fun _ => rfl)

/-- A single ternary column cannot account for an order-three drift,
    regardless of its location or the positive time lag. -/
theorem no_single (j lag : Nat) (k : Seq) (hk : ∀ i, -1 ≤ k i ∧ k i ≤ 1)
    (c : Int) (hc : c = 3 ∨ c = -3)
    (h : ∀ i, tower (fun t => k (t+lag) - k t) j i % 9 = c % 9) : False := by
  let x : Seq := fun t => k (t+lag) - k t
  have hz : ∀ i, tower (fun t => x t - c) j i % 9 = 0 := by
    intro i
    rw [constant_shift j x c hc]
    have a : tower x j i % 9 = c % 9 := h i
    omega
  obtain ⟨n, hn⟩ := anti _ _ hz
  have push : ∀ t, (c = 3 ∧ k (t+lag) < k t) ∨ (c = -3 ∧ k (t+lag) > k t) := by
    intro t
    have a := hn t
    dsimp [x] at a
    have b := hk t
    have e := hk (t+lag)
    have f := hk (t+(6*n+3))
    have g := hk (t+(6*n+3)+lag)
    omega
  have a := push 0
  have b := push (0+lag)
  have d := push (0+lag+lag)
  have e := hk 0
  have f := hk (0+lag+lag+lag)
  omega

end Continuum.ThreeBoundary

#print axioms Continuum.ThreeBoundary.drift
#print axioms Continuum.ThreeBoundary.no_single
