import Conjectures.Erdos1032ScaleBuild
import Conjectures.Erdos1032UpperFinal

/-! Extremal order of the largest minimum degree, given the finite construction. -/

namespace Erdos1032
open Finset
open scoped Classical
noncomputable section

open Filter SimpleGraph Real

theorem order_of_construction (done : Construction) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∃ G : SimpleGraph (Fin n), Erdos917.Critical G 3 ∧ G.minDegree = g n) ∧
      (∀ G : SimpleGraph (Fin n), Erdos917.Critical G 3 → G.minDegree ≤ g n) ∧
      c*(n/log n) ≤ (g n : ℝ) ∧ (g n : ℝ) ≤ 112*(n/log n) := by
  obtain ⟨c,pos,examples⟩ := lower (interval done)
  refine ⟨c,pos,?_⟩
  filter_upwards [examples,eventually_gt_atTop (1 : ℕ)] with n ex big
  have pn : 0 < n := by omega
  let : NeZero n := ⟨pn.ne'⟩
  have hp : 0 < log n := log_pos (by exact_mod_cast big)
  obtain ⟨G,hg,lo⟩ := ex
  have opt := attained hg
  refine ⟨opt,fun _ h => minimum_le h,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    have hv' : G.degree v ≤ g n := hv ▸ minimum_le hg
    exact (lo v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hv') hp.le)
  · obtain ⟨K,hk,eq⟩ := opt
    rw [← mul_div_assoc,le_div_iff₀ hp,← eq]
    exact degree_bound pn K hk _ K.minDegree_le_degree

end
end Erdos1032
