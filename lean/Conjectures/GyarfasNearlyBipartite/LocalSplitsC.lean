import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part C

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_1_1_rest14 : subsetWalk (localTest 1)
    [2, 3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [1] = true := by
  decide +kernel

theorem walk_1_0_rest12 : subsetWalk (localTest 1)
    [12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [0] = true := by
  decide +kernel

theorem walk_1_0_3_rest12 : subsetWalk (localTest 1)
    [12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [3, 0] = true := by
  decide +kernel

theorem walk_1_0_2_rest13 : subsetWalk (localTest 1)
    [3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [2, 0] = true := by
  decide +kernel

theorem walk_1_0_1_rest14 : subsetWalk (localTest 1)
    [2, 3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [1, 0] = true := by
  decide +kernel

theorem walk_2_rest11 : subsetWalk (localTest 2)
    [17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [] = true := by
  decide +kernel

end GyarfasNearlyBipartite
