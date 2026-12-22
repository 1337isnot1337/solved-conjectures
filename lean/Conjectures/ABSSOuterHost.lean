import Conjectures.ABSSOuterLarge

/-! Taking the complement transfers the large-order packing estimate to a dense host. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

open SimpleGraph Real Filter Equiv

theorem dense_host (done : Nibble) : ∀ᶠ d : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V),
    F.CliqueFree 3 → 2*d^5 ≤ Fintype.card V → F.maxDegree ≤ d →
    (1-((10:ℝ)^13)⁻¹*log d/d)*Fintype.card V ≤ (H.minDegree:ℝ) →
    ∃ f : Perm V, ∀ ⦃x y⦄, F.Adj x y → H.Adj (f x) (f y) := by
  filter_upwards [large_order done,eventually_ge_atTop (1:ℕ)] with d applyAt hd
  intro V _ _ F H free order guest host
  have pos : 0 < 2*d^5 := by positivity
  have := Fintype.card_pos_iff.mp (pos.trans_le order)
  obtain ⟨x,high⟩ := Hᶜ.exists_maximal_degree_vertex
  have low : (Hᶜ.maxDegree:ℝ) ≤ ((10:ℝ)^13)⁻¹*log d/d*Fintype.card V := by
    have bound : Hᶜ.maxDegree + H.minDegree ≤ Fintype.card V := by
      rw [high,degree_compl]
      have a := H.minDegree_le_degree x
      have b := H.degree_lt_card_verts x
      omega
    have c : (Hᶜ.maxDegree:ℝ) + H.minDegree ≤ Fintype.card V := by exact_mod_cast bound
    linarith
  obtain ⟨f,good⟩ := applyAt F Hᶜ free order guest (by convert low using 4)
  refine ⟨f,?_⟩
  intro x y xy
  by_contra h
  exact good xy ((H.compl_adj _ _).mpr ⟨f.injective.ne xy.ne,h⟩)

end
end ABSS
