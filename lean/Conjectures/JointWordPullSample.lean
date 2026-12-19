import Conjectures.JointWordNextRecord

/-! Pull one marked sampling test back through a move. Average the
new residue and the child choices at fixed split fraction before
integrating that fraction. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P : Type} {k m : ℕ} [NeZero m] {M : ℝ}
    {H : Reading (Fin k) m → ℝ} {z : SlotState P (ZMod m)}

def atFraction (H : Reading (Fin k) m → ℝ) (w : Reading (Fin (k+2)) m) (u : ℝ) :=
  uniformMean fun a => sampleMean (toss u) fun b => H (nextRecord w b a)

def pullSample (H : Reading (Fin k) m → ℝ) (w : Reading (Fin (k+2)) m) :=
  ∫ u, atFraction H w u ∂unitUniform

theorem fraction_meas (H : Reading (Fin k) m → ℝ) (w : Reading (Fin (k+2)) m) :
    Measurable (atFraction H w) := by
  unfold atFraction uniformMean sampleMean weightMean
  simp only [tsum_fintype]
  refine (Finset.measurable_fun_sum _ fun a _ => ?_).div_const _
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul ?_ measurable_const
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  by_cases h : b i
  · simp only [toss,h,ite_true]; exact measurable_id
  simp only [toss,h]
  exact measurable_const.sub measurable_id

theorem fraction_bound (hH : ∀ r, |H r| ≤ M) (w : Reading (Fin (k+2)) m)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : |atFraction H w u| ≤ M :=
  mean_bound fun _ => weight_bound (sample_weight (good_toss hu) _) (fun _ => hH _)

theorem fraction_integral (hH : ∀ r, |H r| ≤ M) (w : Reading (Fin (k+2)) m) :
    Integrable (atFraction H w) unitUniform ∧ |pullSample H w| ≤ M := by
  have hb : ∀ᵐ u ∂unitUniform, ‖atFraction H w u‖ ≤ M := by
    filter_upwards [unit_interval] with u hu
    rw [Real.norm_eq_abs]
    exact fraction_bound hH w (Set.Ico_subset_Icc_self hu)
  refine ⟨Integrable.of_bound (fraction_meas H w).aestronglyMeasurable M hb,?_⟩
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one,pullSample] using norm_integral_le_of_norm_le_const hb

theorem mean_weight {X Y : Type} [Fintype Y] {x : X → ℝ} (hx : GoodMass x)
    {f : Y → X → ℝ} (hf : ∀ a r, |f a r| ≤ M) :
    uniformMean (fun a => weightMean x (f a)) =
      weightMean x (fun r => uniformMean fun a => f a r) := by
  have hs := hasSum_sum (s := univ) (fun a _ => weight_sum hx (hf a))
  have hh := hs.div_const (Fintype.card Y : ℝ)
  symm
  apply HasSum.tsum_eq
  refine hh.congr_fun fun i => ?_
  simp only [uniformMean,← Finset.mul_sum,mul_div_assoc]

theorem after_draw (e : Option P ≃ P) (p : P × P) (hz : GoodMass z.1)
    (hH : ∀ r, |H r| ≤ M) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    afterPlay e p (draw H) z u =
      sampleMean z.1 fun r => atFraction H (recordDraw z (prependHits p r)) u := by
  let F (a : ZMod m) (r : Fin k → P) :=
    sampleMean (toss u) fun b => H (nextRecord (recordDraw z (prependHits p r)) b a)
  have hb (a r) : |F a r| ≤ M :=
    weight_bound (sample_weight (good_toss hu) k) fun _ => hH _
  refine Eq.trans ?_ (mean_weight (sample_weight hz k) hb)
  apply congrArg uniformMean
  funext a
  rw [draw_route e p hz hu a hH]
  refine congrArg (weightMean (fun r : Fin k → P => chance z.1 r)) (funext fun r => ?_)
  refine congrArg (sampleMean (k := k) (toss u)) (funext fun b => ?_)
  exact congrArg H (next_record z p r e a u b).symm


end
end FerayNonpower.Joint
