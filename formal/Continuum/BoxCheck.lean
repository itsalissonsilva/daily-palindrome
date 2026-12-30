import Continuum.BoxRules
namespace Continuum.BoxRules
set_option maxRecDepth 262144
set_option maxHeartbeats 260000000
theorem all115 : pass 115 initial = true := by decide +kernel
end Continuum.BoxRules
