import Conjectures.APNInverseDistance.Certificate

/-! # Finite certificate for `n = 5`

Concrete model of `𝔽_{2^5}` modulo `0x25` (constant term in the low bit), with
packed exponential and logarithm tables for the generator `X` and the packed mask of the
criterion `Good`.  All tables and counts are checked by kernel evaluation.
Here `ℓ = m = 3`, the rows `(1, h)` attaining it are `h ∈ [3, 5, 12, 17, 26]`, and each such
row carries a forced-pair obstruction.
-/

namespace APNInverseDistance

/-- The concrete model of `𝔽_{2^5}`. -/
def data5 : Data where
  n := 5
  m := 37
  ex := 26123046934389750782758618732681130701236736065
  lg := 719976087585702537242947323940304841317326324736
  gm := 3356356374

set_option maxHeartbeats 0 in
theorem data5_check :
    data5.certCheck 3 [3, 5, 12, 17, 26] 3 [(3, [11, 18, 24], [3, 21, 23]), (5, [7, 9, 15], [5, 24, 28]), (12, [6, 9, 14], [12, 21, 24]), (17, [10, 18, 25], [7, 17, 23]), (26, [9, 23, 31], [7, 26, 28])] = true := by
  decide +kernel

/-- **Dimension 5**: `d(I, G) ≥ ℓ + 2` for every APN map `G ≠ I` on a field of order `2^5`. -/
theorem ell_add_two_le_dist_5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = 2 ^ 5) {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F 5 + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) :=
  ell_add_two_le_of_certCheck (D := data5) data5_check hcard (by decide) hG hne

end APNInverseDistance
