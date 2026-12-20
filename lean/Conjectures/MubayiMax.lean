import Conjectures.MubayiModel

/-! Transfer compactness of the finite weighting simplex to the recursive
feasibility relation. -/

namespace LiuMubayiNonjump.Canopy

/-- Every conditional objective has a maximum on a finite tree.
The coefficient can have either sign. -/
theorem optimum (T : Tree) (κ : ℝ) :
    ∃ t v, Feasible T t v ∧ ∀ x y, Feasible T x y →
      y + κ*x*(1-x) ≤ v + κ*t*(1-t) := by
  obtain ⟨R, h⟩ := model T
  let f := fun w : R.V → ℝ => Pol R.edges w + κ*w R.top*(1 - w R.top)
  have hc : Continuous f := by
    have hp := Pol_continuous R.edges
    unfold f
    fun_prop
  obtain ⟨w,hw,best⟩ := exists_max R.V R.top f hc
  refine ⟨w R.top,Pol R.edges w,h.upper _ hw,fun x y hy => ?_⟩
  obtain ⟨u,hu,eq,le⟩ := h.attain _ _ hy
  rw [← eq]
  exact le_trans (add_le_add le le_rfl) (best u hu)

end LiuMubayiNonjump.Canopy
