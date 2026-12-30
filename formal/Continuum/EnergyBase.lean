import Continuum.Prefix0
import Continuum.Prefix1
import Continuum.Prefix2
import Continuum.Prefix3
import Continuum.Prefix4
import Continuum.Prefix5
import Continuum.Prefix6
import Continuum.Prefix7

namespace Continuum
open BaseProof

/-- All energy gaps from 261 through 1999 on the genuine orbit. -/
theorem decimal_energy_base (t : Nat) (lo : 261 ≤ t) (hi : t < 2000) :
    9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) :=
  from_block (join (join (join (join (join (join (join (band0) band1) band2) band3) band4) band5) band6) band7) t lo hi

end Continuum
