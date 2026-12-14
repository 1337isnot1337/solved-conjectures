import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk1a`: rows `0 ≤ a < 150` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk1a : run 190 0 150 (rowAt 190 0 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
