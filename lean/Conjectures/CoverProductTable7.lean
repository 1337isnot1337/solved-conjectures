import Conjectures.CoverProductBitsSound

namespace CoverProduct.Bits

/-- Incidence table of the 7 blocks on 7 points from the cyclic
or affine images of the seeds in the covering product verifier.
Bit m records the block whose point mask is m. -/
def table7 : ℕ :=
  0x4010000200002100000400800

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
theorem design7 : ∃ M, Design (Finset.range 7) M 2 := by
  exact sound (u := table7) (by decide +kernel)

end CoverProduct.Bits
