import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic

/-! Remove one occurrence of a known integer root before passing to
the list of nonprincipal eigenvalues. -/

namespace MooreGap.Spectrum
open Polynomial
noncomputable section

theorem remove_root {q : ℤ[X]} (hm : q.Monic) (sp : (q.map (Int.castRingHom ℝ)).Splits)
    {d : ℕ} (root : (d:ℝ) ∈ (q.map (Int.castRingHom ℝ)).roots) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (q.map (Int.castRingHom ℝ)).roots = {(d:ℝ)} + (p.map (Int.castRingHom ℝ)).roots := by
  let φ := Int.castRingHom ℝ
  have mapped : φ (d:ℤ) = (d:ℝ) := map_natCast φ d
  have hd : q.IsRoot (d:ℤ) := by
    rw [← mapped] at root
    exact (isRoot_of_mem_roots root).of_map (Int.cast_injective (α := ℝ))
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hd
  have monic : p.Monic := (monic_X_sub_C _).of_mul_monic_left (hp ▸ hm)
  have eq : q.map φ = (X - C (d:ℝ)) * p.map φ := by
    rw [hp,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,mapped]
  rw [eq] at sp
  refine ⟨p,monic,splits_X_sub_C_mul_iff.mp sp,?_⟩
  rw [eq,roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (monic.map φ).ne_zero),roots_X_sub_C]

end
end MooreGap.Spectrum
