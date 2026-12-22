import Conjectures.MooreFactorProduct

namespace MooreGap.Factor
open Finset Polynomial
noncomputable section

theorem product_bound {p : ℤ[X]} (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits)
    {S : Finset ℝ} (roots : (p.map (Int.castRingHom ℝ)).roots = S.val) :
    1 ≤ ∏ x ∈ S, ∏ y ∈ S.erase x, |x-y| := by
  obtain ⟨z,hz⟩ := product_integer hm sp roots
  have nz : z ≠ 0 := by
    intro eq
    have nonzero : (∏ x ∈ S, ∏ y ∈ S.erase x, (x-y)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun x _ => prod_ne_zero_iff.mpr fun y hy => ?_
      exact sub_ne_zero.mpr (mem_erase.mp hy).1.symm
    exact nonzero (hz.trans (by rw [eq,Int.cast_zero]))
  have h : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.cast_one,Int.cast_le]
    exact Int.one_le_abs nz
  rw [← hz] at h
  simpa only [abs_prod] using h

end
end MooreGap.Factor
