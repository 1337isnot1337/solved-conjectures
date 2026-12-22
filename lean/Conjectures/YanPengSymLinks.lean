import Conjectures.YanPengSymWeights

/-! Positive class proportions transfer a minimum degree hypothesis
to every link of the quotient. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}

  {c : V → Fin q} {H : Graph (Fin q)}

theorem QuotientData.links (h : QuotientData r F G W c H) (ne : W.Nonempty)
    {d : ℝ} (mind : MinDegree G W (d*(W.card:ℝ)^(r-1))) (i : Fin q) :
    ((r-1).factorial:ℝ)*d ≤ link r H i (proportions c W) := by
  obtain ⟨x,hx⟩ := h.used i
  obtain ⟨mx,eq⟩ := mem_filter.mp hx
  have bound := h.star_count x
  rw [eq] at bound
  have size : ∀ D ∈ star H i, (D.erase i).card = r-1 := by
    intro D hd
    obtain ⟨mem,hit⟩ := mem_star.mp hd
    rw [card_erase_of_mem hit,h.uniform D mem]
  change _ ≤ ((r-1).factorial:ℝ) * ∑ D ∈ star H i, ∏ j ∈ D.erase i, proportions c W j
  rw [proportions_sum c W (star H i) (fun D => D.erase i) (r-1) size]
  have pos : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_div_iff₀ (by positivity)).mpr ((mind x mx).trans (by exact_mod_cast bound))

end
end YanPengSparsePerfection.Turan
