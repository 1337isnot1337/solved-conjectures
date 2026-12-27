import GrekosScalarDefs

namespace GrekosScalar
open GrekosOrderGrowth.Uniform

/-- Each permutation raises one coordinate, except on a small face. -/
structure Axes {H : Type*} [AddCommGroup H] {Λ : Type*} [Fintype Λ]
    {d : ℕ} (a : Fin d → H) (e : H) (u : Λ → H) where
  step : Fin d → Equiv.Perm Λ
  face : Fin d → Finset Λ
  small : ∀ i, d * (face i).card ≤ Fintype.card Λ
  shift : ∀ i w, w ∉ face i → u (step i w) = u w + a i - e

end GrekosScalar
