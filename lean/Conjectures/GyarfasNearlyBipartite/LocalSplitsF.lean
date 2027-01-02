import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part F

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_4_rest11 : subsetWalk (localTest 4)
    [13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [] = true := by
  decide +kernel

theorem walk_4_12_rest11 : subsetWalk (localTest 4)
    [13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [12] = true := by
  decide +kernel

theorem walk_4_3_rest12 : subsetWalk (localTest 4)
    [12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [3] = true := by
  decide +kernel

theorem walk_4_2_rest13 : subsetWalk (localTest 4)
    [3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [2] = true := by
  decide +kernel

theorem walk_4_1_rest14 : subsetWalk (localTest 4)
    [2, 3, 12, 13, 14, 15, 20, 21, 22, 23, 32, 33, 34, 35] [1] = true := by
  decide +kernel

end GyarfasNearlyBipartite
