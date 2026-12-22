import Conjectures.MooreFactorTrace
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace MooreGap.Factor
open Polynomial
noncomputable section

theorem distinct {p : ℤ[X]} (hm : p.Monic) (hi : Irreducible p) :
    (p.map (Int.castRingHom ℝ)).roots.Nodup := by
  have rational := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  have h := rational.separable.map (f := Rat.castHom ℝ)
  rw [map_map,show (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from
    Subsingleton.elim _ _] at h
  exact nodup_roots h

end
end MooreGap.Factor
