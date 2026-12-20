import Conjectures.YanPengSharpEstimate

/-! The upper power in Yan and Peng's sparse criterion is sharp
in order, even for connected patterns. -/

namespace YanPengSparsePerfection
open Finset

theorem yan_peng_sparse_optimal (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ F : Finset (Finset (Fin t)), IsUniform r F ∧ Sharp.Connected F ∧
        (F.card:ℝ) ≤ C*(t:ℝ)^((r:ℝ)/(r-1)) ∧
        dval r (t-1) < lagrangianDensity r t F ∧ ¬ IsLagrangianPerfect r t F := by
  refine ⟨(2*(r:ℝ))^r + 1,by positivity,max (r+1) ((2*r)^2),?_⟩
  intro t ht
  obtain ⟨lo,big⟩ := max_le_iff.mp ht
  obtain ⟨U,K,_,_,_,uniform,conn,_,edges,free,gap⟩ := Sharp.counterexample hr lo big
  have high := gap.trans_le (Sharp.density_lower (Sharp.host_uniform _ _ _) free)
  refine ⟨Sharp.pattern r U K,uniform,conn,edges,high,?_⟩
  unfold IsLagrangianPerfect
  rw [lagrangian_complete (by omega : 2 ≤ r) (by omega : 1 ≤ t-1)]
  exact high.ne'

end YanPengSparsePerfection
