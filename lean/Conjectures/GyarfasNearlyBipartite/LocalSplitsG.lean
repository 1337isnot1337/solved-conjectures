import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part G

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_4_0_rest12 : subsetWalk (localTest 4)
    [12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [0] = true := by
  decide +kernel

theorem walk_4_0_3_rest12 : subsetWalk (localTest 4)
    [12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [3, 0] = true := by
  decide +kernel

theorem walk_4_0_2_rest13 : subsetWalk (localTest 4)
    [3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [2, 0] = true := by
  decide +kernel

theorem walk_4_0_1_rest14 : subsetWalk (localTest 4)
    [2, 3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [1, 0] = true := by
  decide +kernel

theorem walk_5_rest11 : subsetWalk (localTest 5)
    [17, 18, 19, 28, 29, 30, 31, 36, 37, 38, 39] [] = true := by
  decide +kernel

theorem walk_5_16_rest11 : subsetWalk (localTest 5)
    [17, 18, 19, 28, 29, 30, 31, 36, 37, 38, 39] [16] = true := by
  decide +kernel

end GyarfasNearlyBipartite
