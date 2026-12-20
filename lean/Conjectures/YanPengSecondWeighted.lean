import Conjectures.YanPengSecondEmbed
import Conjectures.YanPengSecondGap

/-! The link criterion with an explicit t⁻² slack, for arbitrary
positive weightings on hosts with at least t vertices. -/

namespace YanPengSparsePerfection

open Finset

def LinkCriterion (r t : ℕ) (F : Finset (Finset (Fin t))) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (x : V → ℝ),
    IsUniform r G → x ∈ simplex V → t ≤ Fintype.card V → (∀ i, 0 < x i) →
    (∀ i, dval r (t-1) - 1/(t:ℝ)^2 ≤ link r G i x) → Embeds F G

theorem ShiftedCriterion.weighted {r t : ℕ} {F : Finset (Finset (Fin t))}
    (h : ShiftedCriterion r t F) (hr : 3 ≤ r) (ht : r*r+2 ≤ t) :
    LinkCriterion r t F := by
  intro V _ _ G x hG hx large full links
  apply h G x hG hx
  · simpa [full] using large
  · exact fun i _ => (dval_slack hr ht).trans (links i)

theorem weighted_criterion (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ F : Finset (Finset (Fin t)),
      IsUniform r F → (F.card:ℝ) ≤ c*(t:ℝ)^((r:ℝ)/(r-1)) → LinkCriterion r t F := by
  obtain ⟨c,hc,criterion⟩ := shifted_criterion r hr
  refine ⟨c,hc,max (4*r) (r*r+2),fun t ht F hF sparse => ?_⟩
  exact ShiftedCriterion.weighted (criterion t ((le_max_left _ _).trans ht) F hF sparse) hr
    ((le_max_right _ _).trans ht)

end YanPengSparsePerfection
