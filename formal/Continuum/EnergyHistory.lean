import Continuum.EnergyTransfer
import Continuum.EnergyInverse

namespace Continuum
open RA LocalEnergy
namespace EnergyHistory

def orbit401 : Nat := 1370503222051527388542822338506498342540540838373193247183132581001937364191982534546964263459744446179191573729200086132370841402363838946035234984705734218334883824260221304083

def high (n : Nat) : Prop := 9 * mirrorMass n < mirrorEnergy n

private def walk : Nat → List Nat → List Nat
  | 0, ds => ds
  | t+1, ds => addCols (pairs (walk t ds)) 0

private theorem walk_eq (t : Nat) : walk t (digits 10 196) = digits 10 (decimalOrbit 196 t) ∧
    0 < decimalOrbit 196 t := by
  induction t with
  | zero => exact ⟨rfl, by decide⟩
  | succ t ih =>
    obtain ⟨_,good,_⟩ := real_run _ ih.2
    let r := run _ 0 good (by omega)
    have hp : 0 < reverseAdd (decimalOrbit 196 t) := by
      have := ih.2
      unfold reverseAdd
      omega
    have hc := canonical _ r.valid (reverseAdd (decimalOrbit 196 t) + 1)
      (by rw [decimal_mirror_add_correct]; omega)
    rw [decimal_mirror_add_correct] at hc
    rw [walk, ih.1, decimalOrbit]
    exact ⟨by simpa [digits, Nat.ne_of_gt hp] using hc.symm, hp⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem exact401 : decimalOrbit 196 401 = orbit401 := by
  have h : val (walk 401 (digits 10 196)) = orbit401 := by decide +kernel
  obtain ⟨eq, pos⟩ := walk_eq 401
  rw [eq] at h
  have hv := (extract (decimalOrbit 196 401) (decimalOrbit 196 401 + 1) (by omega)).1
  unfold digits at h
  exact (show val (digits 10 (decimalOrbit 196 401)) = decimalOrbit 196 401 by
    simpa [digits, Nat.ne_of_gt pos] using hv).symm.trans h

private def place (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: place a bs

private def ordered : List Nat → List Nat
  | [] => []
  | a :: l => place a (ordered l)

private def blocks2 : List Nat → List Nat
  | a :: b :: xs => (19*a+b) :: blocks2 (b :: xs)
  | _ => []

private def blocks3 : List Nat → List Nat
  | a :: b :: c :: xs => (361*a+19*b+c) :: blocks3 (b :: c :: xs)
  | _ => []

def observe (n : Nat) :=
  let d := digits 10 n
  let p := pairs d
  (d.length, d.take 14, d.reverse.take 14, n % 99, ordered d, ordered p,
    ordered (blocks2 p), ordered (blocks3 p), mirrorMass n, mirrorEnergy n,
    score p d.length, score p (d.length+1))

theorem same401 : observe orbit401 = observe alt401 := by
  simp only [observe, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals decide +kernel

theorem divergence401 :
    mirrorEnergy (decimalOrbit orbit401 5) = 9 * mirrorMass (decimalOrbit orbit401 5) + 892 ∧
    mirrorEnergy (decimalOrbit alt401 5) + 28 = 9 * mirrorMass (decimalOrbit alt401 5) := by
  decide +kernel

end EnergyHistory
open EnergyHistory

private theorem gap_contra {a b : Nat} (h : a+28 = b) (e : b < a) : False := by omega

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- No state predicate using just these observations is inductive and implies high energy. -/
theorem decimal_energy_history_obstruction (I : Nat → Prop)
    (seed : I (decimalOrbit 196 401))
    (depends : ∀ a b, observe a = observe b → I a → I b)
    (closed : ∀ a, I a → I (reverseAdd a))
    (safe : ∀ a, I a → high a) : False := by
  rw [exact401] at seed
  have hz := depends _ _ same401 seed
  have good := safe _ (closed _ (closed _ (closed _ (closed _ (closed _ hz)))))
  change 9 * mirrorMass (decimalOrbit alt401 5) < mirrorEnergy (decimalOrbit alt401 5) at good
  exact gap_contra divergence401.2 good

end Continuum
