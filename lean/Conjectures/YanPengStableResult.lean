import Conjectures.YanPengStableExact
import Conjectures.YanPengVertexFinal

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

open Filter

/-- For sufficiently sparse cores, high minimum degree forces partiteness.
At every sufficiently large order the balanced complete example attains the
maximum, and every maximizer is isomorphic to it. -/
theorem extension_theorem (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ F : Graph (Fin t),
    IsUniform r F → (F.card:ℝ) ≤ c*(t:ℝ)^((r:ℝ)/(r-1)) →
    (∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : Graph V} {U : Finset V}, n₀ ≤ U.card → IsUniform r G → On G U → Free F G →
      MinDegree G U ((r*level r (t-1)-η)*(U.card:ℝ)^(r-1)) → Partite (t-1) G) ∧
    (∀ᶠ n : ℕ in atTop, ExactAt r n F) := by
  obtain ⟨c,hc,n,weighted⟩ := weighted_criterion r hr
  obtain ⟨m,localExt⟩ := local_extensions hr
  refine ⟨min c 1,lt_min hc zero_lt_one,max (r+1) (max n m),?_⟩
  intro t ht F u sparse
  obtain ⟨large,size⟩ := max_le_iff.mp ht
  obtain ⟨hn,hm⟩ := max_le_iff.mp size
  have p : 0 ≤ (t:ℝ)^((r:ℝ)/(r-1)) := by positivity
  have crit : LinkCriterion r t F := weighted t hn F u (sparse.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) p))
  have small := sparse.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) p)
  rw [one_mul] at small
  obtain ⟨ζ,hζ,N,recov,ext⟩ := localExt hm F u small
  obtain ⟨η,hη,k,high⟩ := degree_threshold hr (by omega) crit hζ recov ext
  exact ⟨⟨η,hη,k,high⟩,exact_of_degree hr (by omega) hη high⟩

end
end YanPengSparsePerfection.Turan
