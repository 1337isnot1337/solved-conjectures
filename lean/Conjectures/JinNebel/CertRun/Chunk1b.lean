import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk1b`: rows `150 ≤ a < 235` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk1b : run 190 150 85 (rowAt 190 150 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
