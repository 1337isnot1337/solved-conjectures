import Conjectures.MooreFactorBasic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A rational linear functional sends each real combination of rational
vectors to a rational combination, when applied coordinatewise. -/

namespace MooreGap.Factor
noncomputable section

theorem rational_image {k : ℕ} {V : Set (Fin k → ℚ)} {c : Fin k → ℝ}
    (hc : c ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i : ℝ)) '' V))
    (L : ℝ →ₗ[ℚ] ℚ) : (fun i => L (c i)) ∈ Submodule.span ℚ V := by
  induction hc using Submodule.closure_induction with
  | zero =>
    exact (show (fun i : Fin k => L ((0 : Fin k → ℝ) i)) = 0 from
      funext fun _ => map_zero L).symm ▸ (Submodule.span ℚ V).zero_mem
  | add x y _ _ hx hy =>
    have eq : (fun i => L ((x+y) i)) = (fun i => L (x i)) + (fun i => L (y i)) :=
      funext fun _ => map_add L _ _
    rw [eq]
    exact (Submodule.span ℚ V).add_mem hx hy
  | smul_mem r w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    have eq : (fun i => L ((r • (fun j => (v j : ℝ))) i)) = L r • v := by
      funext i
      change L (r * (v i : ℝ)) = L r * v i
      rw [mul_comm r,← Rat.smul_def,map_smul,smul_eq_mul,mul_comm]
    rw [eq]
    exact (Submodule.span ℚ V).smul_mem _ (Submodule.subset_span hv)

end
end MooreGap.Factor
