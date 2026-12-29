import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Time averages and equidistribution

Averages over the times `1, …, N`, equidistribution of a sequence for a probability measure,
the character criterion on a finite dimensional torus, and a mapping theorem for maps that are
continuous almost everywhere.
-/

open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction ENNReal

namespace PisotRajchmanNormality

section Avg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average of `a 1, …, a N`. -/
noncomputable def avg (a : ℕ → E) (N : ℕ) : E := (N : ℝ)⁻¹ • ∑ n ∈ Icc 1 N, a n

lemma avg_add (a b : ℕ → E) (N : ℕ) : avg (fun n => a n + b n) N = avg a N + avg b N := by
  simp [avg, sum_add_distrib]

lemma avg_sub (a b : ℕ → E) (N : ℕ) : avg (fun n => a n - b n) N = avg a N - avg b N := by
  simp [avg, sum_sub_distrib, smul_sub]

lemma avg_mul_left (c : ℂ) (a : ℕ → ℂ) (N : ℕ) : avg (fun n => c * a n) N = c * avg a N := by
  simp [avg, ← mul_sum, mul_left_comm]

lemma avg_mono {a b : ℕ → ℝ} {N : ℕ} (h : ∀ n, 1 ≤ n → a n ≤ b n) : avg a N ≤ avg b N := by
  unfold avg
  simp only [smul_eq_mul]
  gcongr with n hn
  exact h n (mem_Icc.1 hn).1

lemma avg_congr {a b : ℕ → E} {N : ℕ} (h : ∀ n, 1 ≤ n → a n = b n) : avg a N = avg b N := by
  unfold avg
  rw [sum_congr rfl fun n hn => h n (mem_Icc.1 hn).1]

lemma norm_avg_le (a : ℕ → E) (N : ℕ) : ‖avg a N‖ ≤ avg (fun n => ‖a n‖) N := by
  unfold avg
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  gcongr
  exact norm_sum_le _ _

lemma avg_const_le {c : ℝ} (hc : 0 ≤ c) (N : ℕ) : avg (fun _ => c) N ≤ c := by
  unfold avg
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simpa using hc
  · simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, smul_eq_mul]
    rw [inv_mul_cancel_left₀ (by positivity)]

lemma norm_avg_le_const {a : ℕ → E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, 1 ≤ n → ‖a n‖ ≤ c) (N : ℕ) :
    ‖avg a N‖ ≤ c :=
  (norm_avg_le a N).trans ((avg_mono h).trans (avg_const_le hc N))

lemma avg_eq_range (a : ℕ → E) (N : ℕ) :
    avg a N = (N : ℝ)⁻¹ • ∑ n ∈ range N, a (n + 1) := by
  unfold avg
  congr 1
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' a 0 N 1]
  rfl

lemma tendsto_avg {a : ℕ → E} {l : E} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (avg a) atTop (𝓝 l) := by
  have := ((tendsto_add_atTop_iff_nat 1).2 h).cesaro_smul
  exact this.congr fun N => (avg_eq_range a N).symm

/-- Averages of two sequences with difference tending to zero have the same limits. -/
lemma tendsto_avg_of_sub {a b : ℕ → E} {l : E} (h : Tendsto (fun n => a n - b n) atTop (𝓝 0))
    (hb : Tendsto (avg b) atTop (𝓝 l)) : Tendsto (avg a) atTop (𝓝 l) := by
  have := (tendsto_avg h).add hb
  rw [zero_add] at this
  exact this.congr fun N => by rw [avg_sub, sub_add_cancel]

/-- Shifting a bounded sequence by a fixed time does not change its averages asymptotically. -/
lemma tendsto_avg_shift_sub {a : ℕ → E} {C : ℝ} (h : ∀ n, ‖a n‖ ≤ C) (k : ℕ) :
    Tendsto (fun N => avg (fun n => a (n + k)) N - avg a N) atTop (𝓝 0) := by
  have key : ∀ N, ‖avg (fun n => a (n + k)) N - avg a N‖ ≤ (2 * k * C) * (N : ℝ)⁻¹ := by
    intro N
    have h1 : ∑ n ∈ range N, a (n + 1 + k) - ∑ n ∈ range N, a (n + 1)
        = ∑ n ∈ range k, a (N + n + 1) - ∑ n ∈ range k, a (n + 1) := by
      have e1 := sum_range_add (fun n => a (n + 1)) N k
      have e2 := sum_range_add (fun n => a (n + 1)) k N
      rw [add_comm k N, e1] at e2
      have e3 : ∑ n ∈ range N, a (n + 1 + k) = ∑ n ∈ range N, a (k + n + 1) :=
        sum_congr rfl fun n _ => by congr 1; ring
      rw [e3, sub_eq_sub_iff_add_eq_add, add_comm (∑ n ∈ range k, a (N + n + 1)), e2, add_comm]
    rw [avg_eq_range, avg_eq_range, ← smul_sub, h1, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_comm]
    gcongr
    calc _ ≤ ‖∑ n ∈ range k, a (N + n + 1)‖ + ‖∑ n ∈ range k, a (n + 1)‖ := norm_sub_le _ _
      _ ≤ k * C + k * C := by
          gcongr
          · exact (norm_sum_le_of_le _ fun n _ => h _).trans (by simp)
          · exact (norm_sum_le_of_le _ fun n _ => h _).trans (by simp)
      _ = _ := by ring
  refine squeeze_zero_norm key ?_
  simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (2 * k * C)

lemma tendsto_avg_shift {a : ℕ → E} {C : ℝ} (h : ∀ n, ‖a n‖ ≤ C) (k : ℕ) {l : E} :
    Tendsto (avg fun n => a (n + k)) atTop (𝓝 l) ↔ Tendsto (avg a) atTop (𝓝 l) := by
  constructor <;> intro H
  · have := H.sub (tendsto_avg_shift_sub h k)
    simpa using this
  · have := H.add (tendsto_avg_shift_sub h k)
    simpa using this

end Avg

section Equi

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- The sequence `x 1, x 2, …` equidistributes for `P`: the time averages of every bounded
continuous function converge to its integral. This is weak convergence of the empirical
probabilities `(1/N) ∑_{n=1}^N δ_{x n}` to `P`. -/
def Equidistributes (x : ℕ → X) (P : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (avg fun n => f (x n)) atTop (𝓝 (∫ y, f y ∂P))

/-- The empirical probability of `x 1, …, x (N+1)`. -/
noncomputable def emp (x : ℕ → X) (N : ℕ) : Measure X :=
  ((N : ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ Icc 1 (N + 1), Measure.dirac (x n)

instance (x : ℕ → X) (N : ℕ) : IsProbabilityMeasure (emp x N) := by
  constructor
  simp only [emp, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, sum_const,
    Nat.card_Icc, add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by simp) (by finiteness)

/-- The empirical probability as an element of the space of probability measures. -/
noncomputable def empP (x : ℕ → X) (N : ℕ) : ProbabilityMeasure X := ⟨emp x N, inferInstance⟩

lemma integral_emp [BorelSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : X → E} (hf : StronglyMeasurable f) (x : ℕ → X) (N : ℕ) :
    ∫ y, f y ∂(emp x N) = avg (fun n => f (x n)) (N + 1) := by
  rw [emp, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac' _ _ hf, avg]
    congr 1
    rw [ENNReal.toReal_inv]
    norm_cast
  · intro i _
    exact (integrable_dirac' hf (by simp : ‖f (x i)‖ₑ < ⊤))

lemma emp_map [BorelSpace X] [BorelSpace Y] {F : X → Y} (hF : Measurable F) (x : ℕ → X) (N : ℕ) :
    (emp x N).map F = emp (fun n => F (x n)) N := by
  rw [emp, emp, ← Measure.mapₗ_apply_of_measurable hF, map_smul, map_sum]
  congr 1
  exact sum_congr rfl fun n _ => by
    rw [Measure.mapₗ_apply_of_measurable hF, Measure.map_dirac' hF]

lemma emp_eq_one [BorelSpace X] {x : ℕ → X} {S : Set X} (hS : MeasurableSet S)
    (h : ∀ n, 1 ≤ n → x n ∈ S) (N : ℕ) : emp x N Sᶜ = 0 := by
  simp only [emp, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  rw [sum_eq_zero, mul_zero]
  intro n hn
  rw [Measure.dirac_apply' _ hS.compl]
  simp [h n (mem_Icc.1 hn).1]

lemma equidistributes_iff [BorelSpace X] {x : ℕ → X} {P : ProbabilityMeasure X} :
    Equidistributes x (P : Measure X) ↔ Tendsto (empP x) atTop (𝓝 P) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun f => ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_congr fun N => ?_
  have : (empP x N : Measure X) = emp x N := rfl
  rw [this, integral_emp f.continuous.stronglyMeasurable]

/-- Mapping theorem: weak convergence passes to the images under a measurable map that is
continuous at almost every point for the limit. -/
lemma tendsto_map_of_ae_continuousAt [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [BorelSpace Y] [HasOuterApproxClosed Y]
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {μs : ι → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto μs L (𝓝 μ)) {F : X → Y} (hF : Measurable F)
    (hc : ∀ᵐ x ∂(μ : Measure X), ContinuousAt F x) :
    Tendsto (fun i => (μs i).map F) L (𝓝 (μ.map F)) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun C hC => ?_
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply hF hC.measurableSet]
  calc L.limsup (fun i => ((μs i : Measure X).map F) C)
      ≤ L.limsup (fun i => (μs i : Measure X) (closure (F ⁻¹' C))) := by
        refine limsup_le_limsup (Eventually.of_forall fun i => ?_)
        rw [Measure.map_apply hF hC.measurableSet]
        exact measure_mono subset_closure
    _ ≤ (μ : Measure X) (closure (F ⁻¹' C)) :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure
    _ ≤ (μ : Measure X) (F ⁻¹' C) := by
        refine measure_mono_ae ?_
        filter_upwards [hc] with x hx hxC
        have : F x ∈ closure C := by
          have h1 : (𝓝 x ⊓ 𝓟 (F ⁻¹' C)).NeBot := mem_closure_iff_clusterPt.1 hxC
          refine mem_closure_of_tendsto (hx.mono_left (inf_le_left : 𝓝 x ⊓ 𝓟 (F ⁻¹' C) ≤ _)) ?_
          exact mem_inf_of_right (mem_principal_self _)
        rwa [hC.closure_eq] at this

lemma Equidistributes.map [BorelSpace X] [HasOuterApproxClosed X]
    [BorelSpace Y] [HasOuterApproxClosed Y] {x : ℕ → X} {P : Measure X} [IsProbabilityMeasure P]
    (h : Equidistributes x P) {F : X → Y} (hF : Measurable F)
    (hc : ∀ᵐ x ∂P, ContinuousAt F x) : Equidistributes (fun n => F (x n)) (P.map F) := by
  have h1 := (equidistributes_iff (P := ⟨P, inferInstance⟩)).1 h
  have h2 := tendsto_map_of_ae_continuousAt h1 hF hc
  have h3 : ∀ N, (empP x N).map F = empP (fun n => F (x n)) N := fun N =>
    Subtype.ext (emp_map hF x N)
  simp only [h3] at h2
  exact equidistributes_iff.2 h2

/-- Equidistribution tested on one bounded measurable function that is continuous at almost
every point. -/
lemma Equidistributes.tendsto_of_ae_continuousAt [BorelSpace X] [HasOuterApproxClosed X]
    {x : ℕ → X} {P : Measure X} [IsProbabilityMeasure P] (h : Equidistributes x P) {F : X → ℝ}
    (hF : Measurable F) (hc : ∀ᵐ x ∂P, ContinuousAt F x) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Tendsto (avg fun n => F (x n)) atTop (𝓝 (∫ y, F y ∂P)) := by
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => max (-C) (min t C)) (by fun_prop) (|C|) (fun t => by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := le_abs_self C
      have h2 := neg_abs_le C
      constructor
      · exact (by linarith : -|C| ≤ -C).trans (le_max_left _ _)
      · exact max_le (by linarith) ((min_le_right _ _).trans h1))
  have hg : ∀ x, g (F x) = F x := fun x => by
    change max (-C) (min (F x) C) = F x
    obtain ⟨h1, h2⟩ := abs_le.1 (hC x)
    rw [min_eq_left h2, max_eq_right h1]
  have := h.map hF hc g
  rw [integral_map hF.aemeasurable g.continuous.aestronglyMeasurable] at this
  simpa only [hg] using this

/-- Complex valued test functions are allowed. -/
lemma Equidistributes.complex [BorelSpace X] {x : ℕ → X} {P : Measure X} [IsProbabilityMeasure P]
    (h : Equidistributes x P) {f : X → ℂ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (avg fun n => f (x n)) atTop (𝓝 (∫ y, f y ∂P)) := by
  have h1 := h (.ofNormedAddCommGroup (fun x => (f x).re) (by fun_prop) C
    fun x => (Complex.abs_re_le_norm _).trans (hC x))
  have h2 := h (.ofNormedAddCommGroup (fun x => (f x).im) (by fun_prop) C
    fun x => (Complex.abs_im_le_norm _).trans (hC x))
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
  have e : ((∫ y, (f y).re ∂P : ℝ) : ℂ) + ((∫ y, (f y).im ∂P : ℝ) : ℂ) * Complex.I
      = ∫ y, f y ∂P := integral_re_add_im hi
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h3
  rw [e] at h3
  refine h3.congr fun N => ?_
  simp only [Function.comp, avg, smul_eq_mul, Complex.real_smul]
  push_cast
  rw [mul_assoc, ← mul_add, sum_mul, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n _ => Complex.re_add_im _

end Equi

section Torus

variable {ι : Type*} [Fintype ι]

lemma volume_eq_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  have := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simpa using this

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  volume_eq_haar ▸ inferInstance

lemma integral_mFourier {k : ι → ℤ} (hk : k ≠ 0) :
    ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier k z = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [integral_fintype_prod_volume_eq_prod (fun i (z : UnitAddCircle) => (fourier (k i) z : ℂ))]
  refine prod_eq_zero (mem_univ i) ?_
  rw [volume_eq_haar]
  have h := integral_add_right_eq_self (μ := AddCircle.haarAddCircle (T := (1 : ℝ)))
    (fun z => (fourier (k i) z : ℂ)) (((1 : ℝ) / 2 / (k i) : ℝ) : UnitAddCircle)
  have h2 : ∀ z : UnitAddCircle, (fourier (k i) (z + (((1 : ℝ) / 2 / (k i) : ℝ) : UnitAddCircle)) : ℂ)
      = -fourier (k i) z := fourier_add_half_inv_index hi one_pos
  simp only [h2, integral_neg] at h
  exact self_eq_neg.1 h.symm

/-- Character criterion on the torus. -/
theorem equidistributes_torus_iff {x : ℕ → UnitAddTorus ι} :
    Equidistributes x volume ↔ ∀ k : ι → ℤ, k ≠ 0 →
      Tendsto (avg fun n => UnitAddTorus.mFourier k (x n)) atTop (𝓝 0) := by
  constructor
  · intro h k hk
    have := h.complex (UnitAddTorus.mFourier k).continuous (C := 1)
      (fun y => ((UnitAddTorus.mFourier k).norm_coe_le_norm y).trans UnitAddTorus.mFourier_norm.le)
    rwa [integral_mFourier hk] at this
  · intro h
    -- the good functions form a closed subspace
    have key : ∀ f : C(UnitAddTorus ι, ℂ),
        Tendsto (avg fun n => f (x n)) atTop (𝓝 (∫ y, f y)) := by
      intro f
      have hf : f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure := by
        rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
      have hint : ∀ g : C(UnitAddTorus ι, ℂ), Integrable (fun y => g y) volume := fun g =>
        Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ (ae_of_all _ g.norm_coe_le_norm)
      have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))),
          Tendsto (avg fun n => g (x n)) atTop (𝓝 (∫ y, g y)) := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨k, rfl⟩ := hg
          by_cases hk : k = 0
          · subst hk
            simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
            simpa using tendsto_avg (tendsto_const_nhds (x := (1 : ℂ)))
          · rw [integral_mFourier hk]; exact h k hk
        | zero => simpa using tendsto_avg (tendsto_const_nhds (x := (0 : ℂ)))
        | add f g _ _ h1 h2 =>
          simp only [ContinuousMap.add_apply]
          rw [integral_add (hint f) (hint g)]
          exact (h1.add h2).congr fun N => (avg_add _ _ N).symm
        | smul c f _ h1 =>
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          rw [integral_const_mul]
          exact (h1.const_mul c).congr fun N => (avg_mul_left _ _ N).symm
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
      refine ⟨N0, fun N hN => ?_⟩
      have h1 : dist (avg (fun n => f (x n)) N) (avg (fun n => g (x n)) N) ≤ dist f g := by
        rw [dist_eq_norm, ← avg_sub]
        exact norm_avg_le_const dist_nonneg (fun n _ => by
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _) N
      have h2 : dist (∫ y, g y) (∫ y, f y) ≤ dist f g := by
        rw [dist_eq_norm, ← integral_sub (hint g) (hint f)]
        refine (norm_integral_le_of_norm_le_const (C := dist f g) (ae_of_all _ fun y => ?_)).trans
          (by simp)
        rw [← dist_eq_norm, dist_comm]; exact ContinuousMap.dist_apply_le_dist _
      have h3 := hN0 N hN
      calc _ ≤ _ := dist_triangle4 _ (avg (fun n => g (x n)) N) (∫ y, g y) _
        _ < _ := by linarith
    intro f
    have h1 := key ⟨fun y => (f y : ℂ), by fun_prop⟩
    simp only [ContinuousMap.coe_mk] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    rw [integral_complex_ofReal] at h2
    refine h2.congr fun N => ?_
    simp [avg, ← Complex.ofReal_sum]

end Torus

end PisotRajchmanNormality
