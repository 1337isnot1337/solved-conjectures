import Conjectures.JointWordWindow

/-! Comparison for any positive period. A window can choose the tested
parts by their masses and use the whole mass sequence in the test. The
stationarity hypothesis concerns this test and its small-mass corrections. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P K G : Type} [Fintype K] [Fintype G] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableSub₂ G] [Countable P]
    (e : Option P ≃ P) (W : Window P K G)
    {μ : Measure (SlotState P G)} [IsProbabilityMeasure μ]
    {i : P} {r : ℕ} {M a : ℝ}

theorem Window.upper (hM : 0 ≤ M) (ha : |a| ≤ 1)
    (hb : ∀ x, GoodMass x → ∀ y, |W.test x y| ≤ M)
    (hc : Measurable W.center) (hl : Measurable W.low)
    (hm : ∀ᵐ z ∂μ, GoodMass z.1) (hi : ∀ᵐ z ∂μ, 0 < z.1 i) (hp : ∀ᵐ z ∂μ, 0 < W.low z.1)
    (hr : 0 < r) (hs : ∀ t : ℝ, 0 < t → PreservesRewards e μ r (W.adjust M t a)) :
    a * (∫ z, W.center z ∂μ) ≤ 0 := by
  have hseed : Measurable (fun z : SlotState P G => z.1 i) :=
    (measurable_pi_apply _).comp measurable_fst
  have hlow : Measurable (fun z : SlotState P G => W.low z.1) := hl.comp measurable_fst
  have hi' : Integrable W.center μ := by
    refine Integrable.of_bound hc.aestronglyMeasurable (2*M) ?_
    filter_upwards [hm] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (hb _ hz _) (mean_bound (hb _ hz))).trans_eq
      (two_mul _).symm)
  have hh := (small_limit hseed hi hM).add (small_limit hlow hp hM)
  rw [zero_add] at hh
  apply ge_of_tendsto' hh
  intro n
  let t := 1 / ((n : ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have hq := stationary_budget e (W.regular hM ha hb hc hl) hm (hs t ht) hr i
    (b := smallCost M t) (small_integrable hseed hM t)
    (by positivity : 0 ≤ 2 * M / (t * t^2)) (fun T => W.adjust_bound hM ht ha hb T)
  unfold Window.adjust at hq
  rw [integral_sub (hi'.const_mul a) (small_integrable hlow hM t),integral_const_mul] at hq
  exact sub_le_iff_le_add.mp hq

/-- The residue vector on the observed slots may be replaced by an
independent uniform vector inside the expectation of this test. -/
theorem Window.uniform (hM : 0 ≤ M)
    (hb : ∀ x, GoodMass x → ∀ y, |W.test x y| ≤ M)
    (hc : Measurable W.center) (hl : Measurable W.low)
    (hm : ∀ᵐ z ∂μ, GoodMass z.1) (hi : ∀ᵐ z ∂μ, 0 < z.1 i) (hp : ∀ᵐ z ∂μ, 0 < W.low z.1)
    (hr : 0 < r) (hs : ∀ a : ℝ, |a| = 1 → ∀ t : ℝ, 0 < t →
      PreservesRewards e μ r (W.adjust M t a)) :
    (∫ z, W.center z ∂μ) = 0 := by
  have hu := W.upper e hM (abs_one.le) hb hc hl hm hi hp hr (hs 1 abs_one)
  have hn : |(-1 : ℝ)| = 1 := by simp
  have hv := W.upper e hM hn.le hb hc hl hm hi hp hr (hs (-1) hn)
  rw [one_mul] at hu
  rw [neg_one_mul] at hv
  exact le_antisymm hu (neg_nonpos.mp hv)

end
end FerayNonpower.Joint
