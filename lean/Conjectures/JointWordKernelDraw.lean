import Conjectures.JointWordPullSample

/-! Interchange the countable law of the old probes with the split
fraction. The total absolute integral is bounded by the test bound. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P : Type} {k m : ℕ} [NeZero m] {M : ℝ}
    {H : Reading (Fin k) m → ℝ} {z : SlotState P (ZMod m)}

theorem weight_integral [Countable P] {x : P → ℝ} (hx : GoodMass x) {F : P → ℝ → ℝ}
    (hi : ∀ p, Integrable (F p) unitUniform)
    (hb : ∀ p, ∀ᵐ u ∂unitUniform, |F p u| ≤ M) :
    weightMean x (fun p => ∫ u, F p u ∂unitUniform) =
      ∫ u, weightMean x (fun p => F p u) ∂unitUniform := by
  let g := fun p u => x p * F p u
  have hg (p) : Integrable (g p) unitUniform := (hi p).const_mul _
  have hs : Summable (fun p => ∫ u, ‖g p u‖ ∂unitUniform) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun p => ?_) (hx.2.summable.mul_right M)
    have he : (fun u => ‖g p u‖) ≤ᵐ[unitUniform] (fun _ => x p * M) := by
      filter_upwards [hb p] with u hu
      unfold g
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hx.1 p)]
      exact mul_le_mul_of_nonneg_left hu (hx.1 p)
    simpa using integral_mono_ae (hg p).norm (integrable_const _) he
  refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm hg hs)
  refine tsum_congr fun p => ?_
  simp only [integral_const_mul]

theorem pull_pair [Countable P] (e : Option P ≃ P) (p : P × P) (hz : GoodMass z.1)
    (hH : ∀ r, |H r| ≤ M) :
    (∫ u, afterPlay e p (draw H) z u ∂unitUniform) =
      sampleMean z.1 (fun r => pullSample H (recordDraw z (prependHits p r))) := by
  let w := fun r : Fin k → P => recordDraw z (prependHits p r)
  have hi (r) := (fraction_integral hH (w r)).1
  have hb (r) : ∀ᵐ u ∂unitUniform, |atFraction H (w r) u| ≤ M := by
    filter_upwards [unit_interval] with u hu
    exact fraction_bound hH _ (Set.Ico_subset_Icc_self hu)
  refine Eq.trans ?_ (weight_integral (sample_weight hz k) hi hb).symm
  apply integral_congr_ae
  filter_upwards [unit_interval] with u hu
  exact after_draw e p hz hH (Set.Ico_subset_Icc_self hu)


theorem kernel_draw [Countable P] (e : Option P ≃ P) (hz : GoodMass z.1)
    (hM : 0 ≤ M) (hH : ∀ r, |H r| ≤ M) :
    slotKernel e (draw H) z = draw (pullSample H) z := by
  have hb (r : Fin (k+2) → P) :
      |pullSample H (recordDraw z r)| ≤ M := (fraction_integral hH _).2
  have hh := ((draw_regular hM hH).admissible e z hz).2
  refine hh.tsum_prod.trans ?_
  change _ = sampleMean z.1 (fun r => pullSample H (recordDraw z r))
  rw [take_first hz hb]
  refine tsum_congr fun i => ?_
  simp only [take_first hz (H := fun r => pullSample H (recordDraw z (Fin.cons i r)))
      (fun _ => hb _),weightMean,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [slotTerm,pull_pair e _ hz hH,mul_assoc]
  rfl


end
end FerayNonpower.Joint
