import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk1c`: rows `235 ≤ a < 300` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk1c : run 190 235 65 (rowAt 190 235 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
