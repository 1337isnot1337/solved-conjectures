import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk4`: rows `525 ≤ a < 1089` (`W = 93`, `14` columns)
-/

namespace JinNebel

theorem chunk4 : run 93 525 564 (rowAt 93 525 (List.replicate 14 1)) = true := by
  decide +kernel

end JinNebel
