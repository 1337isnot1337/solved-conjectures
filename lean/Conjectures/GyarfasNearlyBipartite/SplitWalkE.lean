import Conjectures.GyarfasNearlyBipartite.SplitSearch

/-!
# The split enumeration, part E

Each theorem runs the search from given codes at the ports `0` and `1`.
-/

namespace GyarfasNearlyBipartite

theorem splitWalk_26_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 26 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_26_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 26 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_28_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 28 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_28_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 28 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_28_2 : splitWalk (splitLevels.drop 2) 2 (2 ^ 28 ||| 2 ^ 34) = true := by
  decide +kernel

theorem splitWalk_28_3 : splitWalk (splitLevels.drop 2) 2 (2 ^ 28 ||| 2 ^ 35) = true := by
  decide +kernel

theorem splitWalk_30_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 30 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_30_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 30 ||| 2 ^ 33) = true := by
  decide +kernel

end GyarfasNearlyBipartite
