import Conjectures.JointWordSampleSlots

/-! Pass varying observations of finite samples through weak convergence.
For a closed target set, use the decreasing closures of all late inputs
whose outputs are in that set. Only almost every limit point has to
satisfy the sequential criterion. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {X Y : Type*} {Ω : ℕ → Type*}
    {x : ∀ n, Ω n → X} {y : ∀ n, Ω n → Y}

def lateInputs [TopologicalSpace X] (x : ∀ n, Ω n → X) (y : ∀ n, Ω n → Y)
    (C : Set Y) (k : ℕ) : Set X :=
  closure {z | ∃ n ≥ k, ∃ w, y n w ∈ C ∧ x n w = z}

theorem late_anti [TopologicalSpace X] (C : Set Y) : Antitone (lateInputs x y C) := by
  intro i j hij
  apply closure_mono
  rintro _ ⟨n,hn,w,hw,rfl⟩
  exact ⟨n,hij.trans hn,w,hw,rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

def FollowsAt (x : ∀ n, Ω n → X) (y : ∀ n, Ω n → Y) (F : X → Y) (z : X) :=
  ∀ (d : ℕ → ℕ), Tendsto d atTop atTop → ∀ w : ∀ k, Ω (d k),
    Tendsto (fun k => x (d k) (w k)) atTop (𝓝 z) →
      Tendsto (fun k => y (d k) (w k)) atTop (𝓝 (F z))

theorem FollowsAt.closed [TopologicalSpace.MetrizableSpace X] {C : Set Y} (hc : IsClosed C)
    {F : X → Y} {z : X} (h : FollowsAt x y F z) (hz : z ∈ ⋂ k, lateInputs x y C k) :
    F z ∈ C := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have get (k : ℕ) : ∃ n ≥ k, ∃ w, y n w ∈ C ∧ dist (x n w) z < 1 / ((k : ℝ)+1) := by
    have hh := Set.mem_iInter.mp hz k
    obtain ⟨_,⟨n,hn,w,hw,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hh _ (by positivity :
      (0 : ℝ) < 1 / ((k : ℝ)+1))
    exact ⟨n,hn,w,hw,by rwa [dist_comm]⟩
  choose d hd w hw ht using get
  apply hc.mem_of_tendsto (h d (tendsto_atTop_mono hd tendsto_id) w _) (Eventually.of_forall hw)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (ht n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

variable [MeasurableSpace X] [MeasurableSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem finite_set_mono {V : Type*} [Fintype V] [Nonempty V] {p : V → X} {q : V → Y}
    {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ v, q v ∈ B → p v ∈ A) :
    (finiteLaw q : Measure Y) B ≤ (finiteLaw p : Measure X) A := by
  change ((Fintype.card V : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (q i)) B ≤
    ((Fintype.card V : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (p i)) A
  simp only [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun i _ => ?_
  rw [Measure.dirac_apply' _ hb,Measure.dirac_apply' _ ha]
  by_cases he : q i ∈ B
  · simp [he,h i he]
  simp [he]

variable [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    [TopologicalSpace.MetrizableSpace X] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {μ : ProbabilityMeasure X} {F : X → Y}

theorem follows_law (hw : Tendsto (fun n => finiteLaw (x n)) atTop (𝓝 μ))
    (hF : Measurable F) (he : ∀ᵐ z ∂(μ : Measure X), FollowsAt x y F z) :
    Tendsto (fun n => finiteLaw (y n)) atTop (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hc
  let B := lateInputs x y C
  have hB (k) : IsClosed (B k) := isClosed_closure
  have hl := tendsto_measure_iInter_atTop (μ := (μ : Measure X))
    (fun k => (hB k).measurableSet.nullMeasurableSet) (late_anti C)
    ⟨0,measure_ne_top _ _⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hF hc.measurableSet]
  refine le_trans ?_ (show (μ : Measure X) (⋂ k, B k) ≤ _ from measure_mono_ae ?_)
  · apply ge_of_tendsto' hl
    intro k
    refine le_trans (limsup_le_limsup ?_)
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (hB k))
    filter_upwards [eventually_ge_atTop k] with n hn
    exact finite_set_mono (hB k).measurableSet hc.measurableSet fun v hv =>
      subset_closure ⟨n,hn,v,hv,rfl⟩
  filter_upwards [he] with z hz
  exact fun ha => hz.closed hc ha


end
end FerayNonpower.Joint
