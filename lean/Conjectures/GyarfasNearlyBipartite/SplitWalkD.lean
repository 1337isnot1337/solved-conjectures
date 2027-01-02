import Conjectures.GyarfasNearlyBipartite.SplitSearch

/-!
# The split enumeration, part D

Each theorem runs the search from given codes at the ports `0` and `1`.
-/

namespace GyarfasNearlyBipartite

theorem splitWalk_18_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 18 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_18_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 18 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_20_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 20 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_20_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 20 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_20_2 : splitWalk (splitLevels.drop 2) 2 (2 ^ 20 ||| 2 ^ 34) = true := by
  decide +kernel

theorem splitWalk_20_3 : splitWalk (splitLevels.drop 2) 2 (2 ^ 20 ||| 2 ^ 35) = true := by
  decide +kernel

theorem splitWalk_22_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 22 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_22_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 22 ||| 2 ^ 33) = true := by
  decide +kernel

end GyarfasNearlyBipartite
