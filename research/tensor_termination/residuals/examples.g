# Optional AutomGrp comparison on the full binary tree.
# Number the digits 0 and 1 by 1 and 2 respectively in GAP.
if LoadPackage("automgrp") = fail then
    Error("AutomGrp is required");
fi;

# Signed addition and its inverse. Each first-level permutation swaps bits.
signedClock := AutomatonGroup("u=(1,v)(1,2), v=(u,1)(1,2)");
Print("Signed odometer growth through radius 8: ", Growth(signedClock,8), "\n");
Print("Contracting: ",IsContracting(signedClock),"\n");
Print("Nucleus: ", GroupNucleus(signedClock), "\n");

# These three states are x -> 3*x+i for i=0,1,2.
# Use a positive semigroup. Adjoining inverses would change the count.
affinePositive := AutomatonSemigroup("r=(r,s), s=(r,t)(1,2), t=(s,t)");
Print("Positive affine growth through radius 6: ",Growth(affinePositive,6),"\n");
