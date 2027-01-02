import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part B

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_0_4_6_rest13 : subsetWalk (localTest 0)
    [7, 12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [6, 4] = true := by
  decide +kernel

theorem walk_0_4_5_rest14 : subsetWalk (localTest 0)
    [6, 7, 12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [5, 4] = true := by
  decide +kernel

theorem walk_1_rest11 : subsetWalk (localTest 1)
    [13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [] = true := by
  decide +kernel

theorem walk_1_12_rest11 : subsetWalk (localTest 1)
    [13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [12] = true := by
  decide +kernel

theorem walk_1_3_rest12 : subsetWalk (localTest 1)
    [12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [3] = true := by
  decide +kernel

theorem walk_1_2_rest13 : subsetWalk (localTest 1)
    [3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [2] = true := by
  decide +kernel

end GyarfasNearlyBipartite
