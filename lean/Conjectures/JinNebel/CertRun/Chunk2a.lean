import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk2a`: rows `300 ≤ a < 365` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk2a : run 190 300 65 (rowAt 190 300 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
