import Conjectures.GyarfasNearlyBipartite.LocalSplits

/-!
# Splits at the branch ports, part A

Each theorem runs the search for one test from a given choice at its first sites.
-/

namespace GyarfasNearlyBipartite

theorem walk_0_rest11 : subsetWalk (localTest 0)
    [13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [] = true := by
  decide +kernel

theorem walk_0_12_rest11 : subsetWalk (localTest 0)
    [13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [12] = true := by
  decide +kernel

theorem walk_0_7_rest12 : subsetWalk (localTest 0)
    [12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [7] = true := by
  decide +kernel

theorem walk_0_6_rest13 : subsetWalk (localTest 0)
    [7, 12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [6] = true := by
  decide +kernel

theorem walk_0_5_rest14 : subsetWalk (localTest 0)
    [6, 7, 12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [5] = true := by
  decide +kernel

theorem walk_0_4_rest12 : subsetWalk (localTest 0)
    [12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [4] = true := by
  decide +kernel

theorem walk_0_4_7_rest12 : subsetWalk (localTest 0)
    [12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35] [7, 4] = true := by
  decide +kernel

end GyarfasNearlyBipartite
