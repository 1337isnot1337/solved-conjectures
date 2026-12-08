import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk5`: rows `1089 ≤ a < 1998` (`W = 60`, `7` columns)
-/

namespace JinNebel

theorem chunk5 : run 60 1089 909 (rowAt 60 1089 (List.replicate 7 1)) = true := by
  decide +kernel

end JinNebel
