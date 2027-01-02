import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part E

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_2_8_10_rest13 : subsetWalk (localTest 2)
    [11, 16, 17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [10, 8] = true := by
  decide +kernel

theorem walk_2_8_9_rest14 : subsetWalk (localTest 2)
    [10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [9, 8] = true := by
  decide +kernel

theorem walk_3_rest14 : subsetWalk (localTest 3)
    [2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23] [] = true := by
  decide +kernel

theorem walk_3_1_rest14 : subsetWalk (localTest 3)
    [2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23] [1] = true := by
  decide +kernel

theorem walk_3_0_rest14 : subsetWalk (localTest 3)
    [2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23] [0] = true := by
  decide +kernel

theorem walk_3_0_1_rest14 : subsetWalk (localTest 3)
    [2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23] [1, 0] = true := by
  decide +kernel

end GyarfasNearlyBipartite
