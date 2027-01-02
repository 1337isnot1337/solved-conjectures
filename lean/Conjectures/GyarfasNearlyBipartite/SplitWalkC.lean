import Conjectures.GyarfasNearlyBipartite.SplitSearch

/-!
# The split enumeration, part C

Each theorem runs the search from given codes at the ports `0` and `1`.
-/

namespace GyarfasNearlyBipartite

theorem splitWalk_10_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 10 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_10_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 10 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_12_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 12 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_12_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 12 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_12_2 : splitWalk (splitLevels.drop 2) 2 (2 ^ 12 ||| 2 ^ 34) = true := by
  decide +kernel

theorem splitWalk_12_3 : splitWalk (splitLevels.drop 2) 2 (2 ^ 12 ||| 2 ^ 35) = true := by
  decide +kernel

theorem splitWalk_14_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 14 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_14_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 14 ||| 2 ^ 33) = true := by
  decide +kernel

end GyarfasNearlyBipartite
