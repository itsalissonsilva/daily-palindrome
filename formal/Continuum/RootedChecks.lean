import Continuum.Rooted

namespace Continuum
open RA Rooted

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

/-- The two control targets disagree with the unique rooted row, even
    allowing arbitrary new digit splits and different inverse paths. -/
theorem decimal_control_columns :
    (digit root 14 = 9 ∧ digit root 47 = 11) ∧
    (∀ p, Path 51 p → digit p 7 = 9) ∧
    (∀ p, Path 196 p → digit p 18 = 12) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro p h
    rw [(decimal_anchor_exact _ _).mp h]
    decide +kernel
  · intro p h
    rw [(decimal_anchor_exact _ _).mp h]
    decide +kernel

end Continuum
