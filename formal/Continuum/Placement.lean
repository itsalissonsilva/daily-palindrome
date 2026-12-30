import Continuum.Strip

namespace Continuum
open FoldInverse Strip EnergySearch
namespace Placement

/-- Growth bits are recorded newest first, as in the inverse scan. -/
def lifted (n a b c : Nat) : Prop :=
  let x := reverseAdd n
  let y := reverseAdd x
  let z := reverseAdd y
  width x = width n + c ∧ width y = width x + b ∧ width z = width y + a ∧
  ((row z).drop 1).take 15 = forbidden

end Placement

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decimal_interior_examples :
    Placement.lifted 1091999238916099906900070009640700 0 0 0 ∧
    Placement.lifted 2959099469989999982075026006702020 1 0 0 ∧
    Placement.lifted 9248892765355377000000000000000005 1 0 1 := by
  unfold Placement.lifted
  decide +kernel

end Continuum
