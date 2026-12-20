import Conjectures.APNInverseDistance.Certificate

/-! # Finite certificate for `n = 3`

Concrete model of `𝔽_{2^3}` modulo `0xb` (constant term in the low bit), with
packed exponential and logarithm tables for the generator `X` and the packed mask of the
criterion `Good`.  All tables and counts are checked by kernel evaluation.
Here every normalized row has at least `1` triples, while one Kloosterman sum has
absolute value `5`, so `ℓ < 1`.
-/

namespace APNInverseDistance

/-- The concrete model of `𝔽_{2^3}`. -/
def data3 : Data where
  n := 3
  m := 11
  ex := 1566481
  lg := 11740736
  gm := 170

set_option maxHeartbeats 0 in
theorem data3_check : data3.gapCheck 1 1 = true := by
  decide +kernel

/-- **Dimension 3**: `d(I, G) ≥ ℓ + 2` for every APN map `G ≠ I` on a field of order `2^3`. -/
theorem ell_add_two_le_dist_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = 2 ^ 3) {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F 3 + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) :=
  ell_add_two_le_of_gapCheck (D := data3) data3_check hcard (by decide) hG hne

end APNInverseDistance
