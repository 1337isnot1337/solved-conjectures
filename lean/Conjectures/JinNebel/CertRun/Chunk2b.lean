import Conjectures.JinNebel.CertCore

/-!
# §6, run shard `Chunk2b`: rows `365 ≤ a < 430` (`W = 190`, `36` columns)
-/

namespace JinNebel

theorem chunk2b : run 190 365 65 (rowAt 190 365 (List.replicate 36 1)) = true := by
  decide +kernel

end JinNebel
