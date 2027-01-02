import Conjectures.GyarfasNearlyBipartite.SplitSearch

/-!
# The split enumeration, part B

Each theorem runs the search from given codes at the ports `0` and `1`.
-/

namespace GyarfasNearlyBipartite

theorem splitWalk_2_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 2 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_4_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 4 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_4_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 4 ||| 2 ^ 33) = true := by
  decide +kernel

theorem splitWalk_4_2 : splitWalk (splitLevels.drop 2) 2 (2 ^ 4 ||| 2 ^ 34) = true := by
  decide +kernel

theorem splitWalk_4_3 : splitWalk (splitLevels.drop 2) 2 (2 ^ 4 ||| 2 ^ 35) = true := by
  decide +kernel

theorem splitWalk_6_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 6 ||| 2 ^ 32) = true := by
  decide +kernel

theorem splitWalk_6_1 : splitWalk (splitLevels.drop 2) 2 (2 ^ 6 ||| 2 ^ 33) = true := by
  decide +kernel

end GyarfasNearlyBipartite
