import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part D

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_2_16_rest11 : subsetWalk (localTest 2)
    [17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [16] = true := by
  decide +kernel

theorem walk_2_11_rest12 : subsetWalk (localTest 2)
    [16, 17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [11] = true := by
  decide +kernel

theorem walk_2_10_rest13 : subsetWalk (localTest 2)
    [11, 16, 17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [10] = true := by
  decide +kernel

theorem walk_2_9_rest14 : subsetWalk (localTest 2)
    [10, 11, 16, 17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [9] = true := by
  decide +kernel

theorem walk_2_8_rest13 : subsetWalk (localTest 2)
    [11, 16, 17, 18, 19, 24, 25, 26, 27, 36, 37, 38, 39] [8] = true := by
  decide +kernel

end GyarfasNearlyBipartite
