import Conjectures.Erdos1032UpperInduct
import Conjectures.Erdos1032UpperWitness
import Conjectures.Erdos1032UpperLog

namespace Erdos1032
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

/-- The edge-deletion formulation permits isolated vertices. This explicit
bound holds on every nonempty vertex set, including in that case. -/
theorem degree_bound {n : ℕ} (pn : 0 < n) (G : SimpleGraph (Fin n))
    (h : Erdos917.Critical G 3) (d : ℕ) (deg : ∀ x, d ≤ G.degree x) :
    (d:ℝ)*Real.log n ≤ 112*n := by
  let x : Fin n := ⟨0,pn⟩
  have le : d ≤ n := by
    apply (deg x).trans
    rw [← card_neighborFinset_eq_degree]
    exact Upper.at_most _
  apply Upper.log_bound pn le
  intro hd
  obtain ⟨f,e⟩ := Upper.witnesses h
  have no : ¬G.Colorable 3 :=
    (chromaticNumber_eq_iff_colorable_not_colorable.mp h.1).2
  have strong (v) : 2*(d/2) ≤ G.degree v := (show 2*(d/2) ≤ d by omega).trans (deg v)
  have total := (Upper.arcs_lower deg).trans (Upper.count pn no (by omega) strong e)
  rw [mul_comm 30 n,mul_assoc] at total
  exact Nat.le_of_mul_le_mul_left total pn

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), Erdos917.Critical G 3 →
    ∀ d : ℕ, (∀ v, d ≤ G.degree v) → (d:ℝ)*Real.log n ≤ C*n := by
  refine ⟨112,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n pn
  exact degree_bound pn
end
end Erdos1032
