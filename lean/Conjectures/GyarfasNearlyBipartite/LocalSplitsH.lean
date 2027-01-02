import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part H

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_5_15_rest12 : subsetWalk (localTest 5)
    [16, 17, 18, 19, 28, 29, 30, 31, 36, 37, 38, 39] [15] = true := by
  decide +kernel

theorem walk_5_14_rest13 : subsetWalk (localTest 5)
    [15, 16, 17, 18, 19, 28, 29, 30, 31, 36, 37, 38, 39] [14] = true := by
  decide +kernel

theorem walk_5_13_rest14 : subsetWalk (localTest 5)
    [14, 15, 16, 17, 18, 19, 28, 29, 30, 31, 36, 37, 38, 39] [13] = true := by
  decide +kernel

theorem walk_5_12_rest15 : subsetWalk (localTest 5)
    [13, 14, 15, 16, 17, 18, 19, 28, 29, 30, 31, 36, 37, 38, 39] [12] = true := by
  decide +kernel

end GyarfasNearlyBipartite
