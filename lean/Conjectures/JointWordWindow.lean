import Conjectures.JointWordBudget

/-! Subtract the cost of a small observed or spare part. For both signs
of the centered test, only a small initial seed and a multiple of the
next expected gain remain on the right. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P K G : Type} [Fintype K] [Fintype G] [AddCommGroup G]

structure Window (P K G : Type) where
  slots : (P → ℝ) → K ↪ P
  spare : (P → ℝ) → P
  low : (P → ℝ) → ℝ
  test : (P → ℝ) → (K → G) → ℝ
  outside : ∀ x, spare x ∉ Set.range (slots x)
  reads : ∀ x, GoodMass x → ∀ k, low x ≤ x (slots x k)
  extra : ∀ x, GoodMass x → low x ≤ x (spare x)

variable (W : Window P K G) {M t a : ℝ}

def Window.center (z : SlotState P G) :=
  W.test z.1 (z.2 ∘ W.slots z.1) - uniformMean (W.test z.1)

def smallCost (M t y : ℝ) := 2 * M * ticket (y < t)

def Window.adjust (M t a : ℝ) (z : SlotState P G) :=
  a * W.center z - smallCost M t (W.low z.1)

theorem Window.adjust_bound (hM : 0 ≤ M) (ht : 0 < t) (ha : |a| ≤ 1)
    (hb : ∀ x, GoodMass x → ∀ y, |W.test x y| ≤ M)
    {A : Type} [Fintype A] [Nonempty A] (T : Trace P A G) :
    T.eval (W.adjust M t a) ≤ smallCost M t T.seed +
      2 * M / (t * t^2) * meanGain T.x T.S := by
  have hx : GoodMass T.x := ⟨T.nonneg,T.total⟩
  have he := T.cluster.observe T.nonneg T.total T.captured
    (W.slots T.x) (W.outside T.x) (W.reads T.x hx) (W.extra T.x hx)
    (W.test T.x) (hb T.x hx) hM ht ht
  have hh : |T.eval W.center| = observedError T.X (W.slots T.x) (W.test T.x) := by
    simp only [Trace.eval,Window.center,mean_sub,mean_const,observedError]
  have hv : a * T.eval W.center ≤ |T.eval W.center| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha)
  have hj : T.eval (W.adjust M t a) = a * T.eval W.center - smallCost M t (W.low T.x) := by
    simp only [Trace.eval,Window.adjust,mean_sub,mean_smul,mean_const]
  rw [hj]
  rw [← hh] at he
  unfold smallCost
  linarith only [he,hv]

theorem small_range (hM : 0 ≤ M) (t y : ℝ) : smallCost M t y ∈ Set.Icc (0 : ℝ) (2*M) := by
  unfold smallCost
  exact ⟨mul_nonneg (by positivity) (ticket_range _).1,
    mul_le_of_le_one_right (by positivity) (ticket_range _).2⟩

theorem small_measurable {Y : Type*} [MeasurableSpace Y] {g : Y → ℝ} (hg : Measurable g)
    (M t : ℝ) : Measurable fun z => smallCost M t (g z) := by
  unfold smallCost ticket
  exact measurable_const.mul (Measurable.ite (measurableSet_lt hg measurable_const)
    measurable_const measurable_const)

section
variable {Y : Type*} [MeasurableSpace Y] {g : Y → ℝ}
    {μ : Measure Y} [IsProbabilityMeasure μ]

theorem small_integrable (hg : Measurable g) (hM : 0 ≤ M) (t : ℝ) :
    Integrable (fun z => smallCost M t (g z)) μ := by
  refine Integrable.of_bound (small_measurable hg M t).aestronglyMeasurable (2*M) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (small_range hM _ _).1]
  exact (small_range hM _ _).2

theorem small_limit (hg : Measurable g) (hp : ∀ᵐ y ∂μ, 0 < g y) (hM : 0 ≤ M) :
    Tendsto (fun n : ℕ => ∫ y, smallCost M (1 / (n+1)) (g y) ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [← integral_zero Y ℝ (μ := μ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 2 * M)
  · exact fun n => (small_measurable hg M _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (small_range hM _ _).1]
    exact (small_range hM _ _).2
  filter_upwards [hp] with y hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (gt_mem_nhds hy)] with n hn
  rw [smallCost,ticket,ite_eq_right hn.not_gt,mul_zero]

end

variable [MeasurableSpace G]

theorem Window.regular (hM : 0 ≤ M) (ha : |a| ≤ 1)
    (hb : ∀ x, GoodMass x → ∀ y, |W.test x y| ≤ M)
    (hc : Measurable W.center) (hl : Measurable W.low) :
    RegularSlot (W.adjust M t a) (4*M) := by
  refine ⟨(measurable_const.mul hc).sub (small_measurable (hl.comp measurable_fst) _ _),
    by positivity,?_⟩
  intro z hz
  have hh : |W.center z| ≤ 2*M :=
    (abs_sub _ _).trans ((add_le_add (hb _ hz _) (mean_bound (hb _ hz))).trans_eq (two_mul _).symm)
  have he : |a * W.center z| ≤ 2*M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hh
  have ht := small_range hM t (W.low z.1)
  unfold Window.adjust
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg ht.1]; linarith only [he,ht.2])

end
end FerayNonpower.Joint
