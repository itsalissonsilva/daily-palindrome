import Continuum.GapCheck

-- From formal, run lake env lean CheckWidthGap.lean after lake build.
-- This is an executable check, not a proof term for the kernel.
open Continuum.WidthGap
#guard (roots 7).isEmpty
