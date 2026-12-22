import Conjectures.YanPengBalanceDensity
import Conjectures.YanPengBalanceVariance
import Conjectures.YanPengBalanceMissing

namespace YanPengSparsePerfection.Turan
open Finset

/-- High minimum degree forces every crossing coloring to be close
to uniform. Each link then misses few of the complete crossing edges. -/
theorem near_balance {r q : ℕ} (hr : 3 ≤ r) (hq : r ≤ q) {δ : ℝ} (hd : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ {V : Type} [DecidableEq V] {P : Graph V} {W : Finset V}
      (c : V → Fin q), 0 < W.card → On P W → IsUniform r P → Crossing c P →
      MinDegree P W (((r:ℝ)*level r q - ζ)*(W.card:ℝ)^(r-1)) →
      (∀ i, (1/(q:ℝ)-δ)*W.card ≤ ((part c W i).card:ℝ) ∧
        ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+δ)*W.card) ∧
      ∀ x ∈ W, ((star (completeParts r c W) x \ star P x).card:ℝ) ≤ δ*(W.card:ℝ)^(r-1) := by
  obtain ⟨u,hu,hud,hbound⟩ := choose_tolerance hr hq hd
  obtain ⟨z,hz,cent⟩ := centered_of_dense hr hq hu
  let ζ := min z (δ/2)
  have hz' : ζ ≤ z := min_le_left _ _
  refine ⟨ζ,lt_min hz (by positivity),?_⟩
  intro V _ P W c hn hon un cross hmin
  have h₁ := proportions_lower (by omega : 1 ≤ r) c hn hon un cross hmin
  have h₂ := cent _ (proportions_mem c hn) (le_trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hz' (by positivity)) _) h₁)
  have hp : (0:ℝ) < W.card := by positivity
  have up (i : Fin q) : ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+u)*W.card :=
    (div_le_iff₀ hp).mp (h₂ i).2
  refine ⟨fun i => ⟨?_,?_⟩,missing_from_parts hr hbound (min_le_right _ _)
    (sub_completeParts un hon cross) up hmin⟩
  · exact (le_div_iff₀ hp).mp ((sub_le_sub_left hud _).trans (h₂ i).1)
  · exact (up i).trans (mul_le_mul_of_nonneg_right (add_le_add_right hud _) hp.le)

end YanPengSparsePerfection.Turan
