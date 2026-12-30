import Continuum.FoldInverse
namespace Continuum
namespace FoldInverse
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem long_empty : forest 2 (row long) = [] := by decide +kernel
theorem moment_empty : forest 4 (row Splice.alternative) = [] := by decide +kernel

end FoldInverse
open FoldInverse

theorem decimal_shared_inverse :
    (∀ n, 0 < n → row (decimalOrbit n 2) ≠ row long) ∧
    (∀ n, 0 < n → row (decimalOrbit n 4) ≠ row Splice.alternative) := by
  constructor
  · intro n hn eq
    have h := path_real n 2 hn
    rw [eq, long_empty] at h
    contradiction
  · intro n hn eq
    have h := path_real n 4 hn
    rw [eq, moment_empty] at h
    contradiction

end Continuum
