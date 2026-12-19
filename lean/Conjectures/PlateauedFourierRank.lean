import Conjectures.PlateauedFourierRank.Plateaued
import Conjectures.PlateauedFourierRank.Bent

/-!
# Exact rank bounds for plateaued spectra and affine families of bent functions

Formalization of `results/plateaued-fourier-rank/`.

* `PlateauedFourierRank.mainStmt` — spectral form of the main inequality.
* `PlateauedFourierRank.affine_rank_add_le` — theorem (a) for Boolean signs on `𝔽₂ⁿ`:
  `dim aff(supp f̂) + |Q f̂(x)| ≤ 2Q - 1` when `Q = 2^q` clears all Fourier denominators.
* `PlateauedFourierRank.linear_rank_le` — the linear-span form `dim span(supp f̂) ≤ 2Q - 1`.
* `PlateauedFourierRank.plateaued_affine_rank_le`, `plateaued_linear_rank_le`,
  `plateaued_sharp` — theorem (b) with sharpness.
* `PlateauedFourierRank.bent_affine_dim_le`, `bent_affine_dim_sharp` — theorem (c) with sharpness.
-/

namespace PlateauedFourierRank

open Module

/-- Theorem (a), restated for reference. -/
example {n q : ℕ} (f : Cube n → ℤ) (hf : IsBooleanSign f)
    (hQ : ∀ x, ∃ m : ℤ, (2 : ℚ) ^ q * fourierCoeff f x = m) (x : Cube n) (m : ℤ)
    (hm : (2 : ℚ) ^ q * fourierCoeff f x = m) :
    finrank (ZMod 2) (vectorSpan (ZMod 2) (fourierSupport f)) + m.natAbs ≤ 2 * 2 ^ q - 1 :=
  affine_rank_add_le f hf hQ x m hm

end PlateauedFourierRank

#print axioms PlateauedFourierRank.mainStmt
#print axioms PlateauedFourierRank.affine_rank_add_le
#print axioms PlateauedFourierRank.linear_rank_le
#print axioms PlateauedFourierRank.plateaued_affine_rank_le
#print axioms PlateauedFourierRank.plateaued_linear_rank_le
#print axioms PlateauedFourierRank.plateaued_sharp
#print axioms PlateauedFourierRank.bent_affine_dim_le
#print axioms PlateauedFourierRank.bent_affine_dim_sharp
