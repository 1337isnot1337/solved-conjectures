import Conjectures.CliqueFreePackingSharpGroupBudget
import Conjectures.CliqueFreePackingSharpGroupSpread
import Conjectures.CliqueFreePackingSharpUpdates

/-! Assemble (6)–(9) for the finite dyadic law. A single group outcome
records both the update flag and the value, so the local moment bounds
and the subsequent concentration argument use the same sample space. -/

namespace CliqueFreePacking.Sharp
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g r : ℝ}
    {N : I → Finset I} {x : I → ℝ} {F : Finset (Finset I)}

theorem Multiplier.moments (D : Multiplier S R p α β ε U)
    (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hR : 0 < R) (hu : 1 ≤ U) (hb : 0 ≤ β) (hs : β ≤ 1) (he : 0 ≤ ε) :
    Moments N x (covered F) (groupLaw D.prob) (D.M N x F) (D.markAt F)
      (D.payment N x F) R α β ε U g where
  nn := groupLaw_nonneg D.nn
  total := groupLaw_sum D.total
  bounds i σ := ⟨(D.M_bounds h hu i σ).1,
    (D.M_bounds h hu i σ).2.trans (D.Z_bounds h hu i σ).2⟩
  marks := D.mark_cases h
  unmarked _ hi := D.mark_out hi
  drop := D.payment_nn hx hb
  lower := D.lower h tri hx hr hR hb he
  upper i := (expect_le _ (groupLaw_nonneg D.nn)
    (fun σ => (D.M_bounds h hu i σ).2)).trans_eq (D.Z_mean h i)
  update := D.updated h hu
  pair _ _ := D.pair h tri hx hr hu hb hs
  pressure := D.pressure h tri hx hr hu hb hs
  budget _ _ := D.budget h tri hu
  square := D.square h tri hx hu
  upward i R₀ _ := D.upward h tri hx hr hu hb he i R₀

theorem group_step {m : ℕ} (a : Cutoff α (r^8) U ε m) (sc : GroupScale r R)
    (h : Groups N x (r^5)⁻¹ (r^(1/4:ℝ)) F)
    (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hR : 0 < R) (hb : 0 ≤ β) (hu : β*U ≤ 1) :
    ∃ D : Multiplier (Dyadic.State m) R (r^5)⁻¹ α β ε U,
      Moments N x (covered F) (groupLaw D.prob) (D.M N x F) (D.markAt F)
        (D.payment N x F) R α β ε U (r^(1/4:ℝ)) := by
  have hs := (le_mul_of_one_le_right hb (Dyadic.high_one a)).trans hu
  have he := (pow_nonneg (by linarith only [a.small] : 0 ≤ 1-α/4) m).trans a.atom
  let D := Dyadic.law a hR sc.support hb hs hu
  exact ⟨D,D.moments h tri hx hr hR (Dyadic.high_one a) hb hs he⟩

end
end CliqueFreePacking.Sharp
