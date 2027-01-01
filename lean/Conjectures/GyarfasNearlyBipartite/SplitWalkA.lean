import Conjectures.GyarfasNearlyBipartite.SplitSearch

/-!
# The split enumeration, part A

Each theorem runs the search from given codes at the ports `0` and `1`.
-/

namespace GyarfasNearlyBipartite

theorem splitWalk_2_0 : splitWalk (splitLevels.drop 2) 2 (2 ^ 2 ||| 2 ^ 32) = true := by
  decide +kernel

end GyarfasNearlyBipartite
