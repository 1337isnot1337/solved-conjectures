import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk3a`: rows `430 ≤ a < 480` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk3a : run 190 430 50 (rowAt 190 430 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
