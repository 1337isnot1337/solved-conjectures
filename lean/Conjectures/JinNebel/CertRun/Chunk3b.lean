import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk3b`: rows `480 ≤ a < 525` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk3b : run 190 480 45 (rowAt 190 480 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
