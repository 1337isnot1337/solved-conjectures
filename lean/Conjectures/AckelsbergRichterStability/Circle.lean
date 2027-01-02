import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Equidistribution and expansion on the circle

* `EquiAlong.open_le`, `EquiAlong.le_closed`, `EquiAlong.arc`: the criterion of Weyl along an
  arbitrary filter, for families of finite sets of multiples of a moving point of the circle.
* `expand_le`, `expand_eq`: the thickening of a closed set by `r` gains at least `2 r` in measure
  below saturation, and equality forces the set into an arc of its own length.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology MeasureTheory

local notation "𝕋" => UnitAddCircle

theorem volume_eq_haar : (volume : Measure 𝕋) = AddCircle.haarAddCircle := by
  have := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simpa using this

instance : IsProbabilityMeasure (volume : Measure 𝕋) := volume_eq_haar ▸ inferInstance

/-- The length of a subset of the circle. -/
noncomputable def len (S : Set 𝕋) : ℝ := (volume S).toReal

theorem len_nonneg (S : Set 𝕋) : 0 ≤ len S := ENNReal.toReal_nonneg

theorem len_mono {S T : Set 𝕋} (h : S ⊆ T) : len S ≤ len T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem len_closedBall (c : 𝕋) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    len (Metric.closedBall c r) = 2 * r := by
  rw [len, AddCircle.volume_closedBall, min_eq_right (by linarith), ENNReal.toReal_ofReal]
  linarith

theorem len_ball (c : 𝕋) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    len (Metric.ball c r) = 2 * r := by
  rw [← len_closedBall c h0 h1, len, len, measure_congr AddCircle.closedBall_ae_eq_ball]

/-- Every point of the circle has a real lift of absolute value equal to its norm. -/
theorem exists_lift (x : 𝕋) : ∃ s : ℝ, (s : 𝕋) = x ∧ |s| = ‖x‖ ∧ |s| ≤ 1 / 2 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨y - round y, ?_, ?_, abs_sub_round y⟩
  · have : ((round y : ℝ) : 𝕋) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round y, by simp⟩
    rw [AddCircle.coe_sub, this, sub_zero]
  · exact (UnitAddCircle.norm_eq (x := y)).symm

theorem norm_coe_of_le {s : ℝ} (h : |s| ≤ 1 / 2) : ‖(s : 𝕋)‖ = |s| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using h)

theorem norm_le_half (x : 𝕋) : ‖x‖ ≤ 1 / 2 := by
  obtain ⟨s, -, h1, h2⟩ := exists_lift x
  rw [← h1]; exact h2

theorem norm_coe_le (s : ℝ) : ‖(s : 𝕋)‖ ≤ |s| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le s 0

theorem dist_half (x : 𝕋) : ‖x - ((1 / 2 : ℝ) : 𝕋)‖ = 1 / 2 - ‖x‖ := by
  obtain ⟨s, rfl, h1, h2⟩ := exists_lift x
  rw [← h1]
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at h2 ⊢
    rw [← AddCircle.coe_sub, norm_coe_of_le (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_neg h] at h2 ⊢
    have h3 : ((s - 1 / 2 : ℝ) : 𝕋) = ((s + 1 / 2 : ℝ) : 𝕋) := by
      rw [show s + 1 / 2 = (s - 1 / 2) + 1 by ring]
      exact (AddCircle.coe_add_period (1 : ℝ) (s - 1 / 2)).symm
    rw [← AddCircle.coe_sub, h3, norm_coe_of_le (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith)]
    ring

/-! ### Equidistribution along a filter -/

variable {ι : Type*}

/-- The average of a function over the points `t • θ`, `t ∈ T`. -/
noncomputable def avgPt (T : Finset ℕ) (θ : 𝕋) (f : 𝕋 → ℂ) : ℂ := (#T : ℂ)⁻¹ * ∑ t ∈ T, f (t • θ)

theorem norm_avgPt_le {T : Finset ℕ} {θ : 𝕋} {f : 𝕋 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C) : ‖avgPt T θ f‖ ≤ C := by
  rw [avgPt, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ t ∈ T, f (t • θ)‖ ≤ #T * C := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_card_nsmul T _ _ fun t _ => h (t • θ)
  rcases Nat.eq_zero_or_pos #T with h0 | h0
  · rw [h0]; simpa using hC
  · rw [inv_mul_le_iff₀ (by exact_mod_cast h0)]; exact h1

/-- The points `t • θ w`, `t ∈ T w`, are equidistributed along `L`, in terms of characters. -/
def EquiAlong (L : Filter ι) (T : ι → Finset ℕ) (θ : ι → 𝕋) : Prop :=
  (∀ᶠ w in L, (T w).Nonempty) ∧
    ∀ k : ℤ, k ≠ 0 → Tendsto (fun w => avgPt (T w) (θ w) (fourier k)) L (𝓝 0)

theorem integral_fourier_eq_zero {k : ℤ} (hk : k ≠ 0) : ∫ z : 𝕋, (fourier k z : ℂ) = 0 := by
  rw [volume_eq_haar]
  have h := integral_add_right_eq_self (μ := AddCircle.haarAddCircle (T := (1 : ℝ)))
    (fun z => (fourier k z : ℂ)) (((1 : ℝ) / 2 / k : ℝ) : 𝕋)
  have h2 : ∀ z : 𝕋, (fourier k (z + (((1 : ℝ) / 2 / k : ℝ) : 𝕋)) : ℂ) = -fourier k z :=
    fourier_add_half_inv_index hk one_pos
  simp only [h2, integral_neg] at h
  exact self_eq_neg.1 h.symm

theorem EquiAlong.tendsto_integral {L : Filter ι} {T : ι → Finset ℕ} {θ : ι → 𝕋}
    (h : EquiAlong L T θ) (f : C(𝕋, ℂ)) :
    Tendsto (fun w => avgPt (T w) (θ w) f) L (𝓝 (∫ z : 𝕋, f z)) := by
  have hint : ∀ g : C(𝕋, ℂ), Integrable g (volume : Measure 𝕋) := fun g =>
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ))),
      Tendsto (fun w => avgPt (T w) (θ w) g) L (𝓝 (∫ z : 𝕋, g z)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      by_cases hk : k = 0
      · subst hk
        have h1 : ∫ z : 𝕋, (fourier 0 z : ℂ) = 1 := by simp
        rw [h1]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h.1] with w hw
        have : (#(T w) : ℂ) ≠ 0 := by exact_mod_cast (card_pos.2 hw).ne'
        simp [avgPt, this]
      · rw [integral_fourier_eq_zero hk]; exact h.2 k hk
    | zero => simpa [avgPt] using tendsto_const_nhds
    | add x y _ _ hx hy =>
      have h1 : ∀ w, avgPt (T w) (θ w) (x + y) = avgPt (T w) (θ w) x + avgPt (T w) (θ w) y := by
        intro w; simp [avgPt, sum_add_distrib, mul_add]
      have h2 : ∫ z : 𝕋, (x + y) z = (∫ z : 𝕋, x z) + ∫ z : 𝕋, y z :=
        integral_add (hint x) (hint y)
      rw [h2]; simp only [ContinuousMap.coe_add, h1]; exact hx.add hy
    | smul a x _ hx =>
      have h1 : ∀ w, avgPt (T w) (θ w) (a • x) = a * avgPt (T w) (θ w) x := by
        intro w; simp [avgPt, ← mul_sum]; ring
      have h2 : ∫ z : 𝕋, (a • x) z = a * ∫ z : 𝕋, x z := integral_const_mul a _
      rw [h2]; simp only [ContinuousMap.coe_smul, h1]; exact hx.const_mul a
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf : f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  have hfg' : ∀ x, ‖(f - g) x‖ ≤ ε / 3 := fun x =>
    ((f - g).norm_coe_le_norm x).trans (by rw [← dist_eq_norm]; exact hfg.le)
  filter_upwards [Metric.tendsto_nhds.1 (hspan g hg) (ε / 3) (by positivity)] with w hw
  have e1 : avgPt (T w) (θ w) f - avgPt (T w) (θ w) g = avgPt (T w) (θ w) (f - g) := by
    simp [avgPt, mul_sub]
  have e2 : (∫ z : 𝕋, g z) - ∫ z : 𝕋, f z = -∫ z : 𝕋, (f - g) z := by
    have : ∫ z : 𝕋, (f - g) z = (∫ z : 𝕋, f z) - ∫ z : 𝕋, g z := integral_sub (hint f) (hint g)
    rw [this]; ring
  have b1 : ‖avgPt (T w) (θ w) f - avgPt (T w) (θ w) g‖ ≤ ε / 3 := by
    rw [e1]; exact norm_avgPt_le (by positivity) hfg'
  have b2 : ‖(∫ z : 𝕋, g z) - ∫ z : 𝕋, f z‖ ≤ ε / 3 := by
    rw [e2, norm_neg]
    simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure 𝕋))
      (Eventually.of_forall hfg')
  rw [dist_eq_norm] at hw ⊢
  have : avgPt (T w) (θ w) f - ∫ z : 𝕋, f z = (avgPt (T w) (θ w) f - avgPt (T w) (θ w) g)
    + (avgPt (T w) (θ w) g - ∫ z : 𝕋, g z) + ((∫ z : 𝕋, g z) - ∫ z : 𝕋, f z) := by ring
  rw [this]
  refine (norm_add₃_le).trans_lt ?_
  linarith

/-- The uniform probability on the points `t • θ`, `t ∈ T` (a point mass if `T` is empty). -/
noncomputable def emp (T : Finset ℕ) (θ : 𝕋) : Measure 𝕋 :=
  if T.Nonempty then (#T : ENNReal)⁻¹ • ∑ t ∈ T, Measure.dirac (t • θ) else Measure.dirac 0

instance (T : Finset ℕ) (θ : 𝕋) : IsProbabilityMeasure (emp T θ) := by
  unfold emp
  split_ifs with h
  · constructor
    have h1 : (#T : ENNReal) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
    simp [Measure.smul_apply, ENNReal.inv_mul_cancel h1 (ENNReal.natCast_ne_top _)]
  · infer_instance

open Classical in
theorem emp_apply {T : Finset ℕ} (hT : T.Nonempty) (θ : 𝕋) {S : Set 𝕋} (hS : MeasurableSet S) :
    (emp T θ S).toReal = #(T.filter fun t => t • θ ∈ S) / #T := by
  rw [emp, ite_eq_left hT, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  rw [sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-- The same measure as a probability measure. -/
noncomputable def empP (T : Finset ℕ) (θ : 𝕋) : ProbabilityMeasure 𝕋 := ⟨emp T θ, inferInstance⟩

/-- The normalized length on the circle as a probability measure. -/
noncomputable def volP : ProbabilityMeasure 𝕋 := ⟨volume, inferInstance⟩

theorem EquiAlong.tendsto_emp {L : Filter ι} {T : ι → Finset ℕ} {θ : ι → 𝕋}
    (h : EquiAlong L T θ) :
    Tendsto (fun w => empP (T w) (θ w)) L (𝓝 volP) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h1 := h.tendsto_integral (⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩)
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have e : (∫ z : 𝕋, ((f z : ℝ) : ℂ)).re = ∫ z : 𝕋, f z := by
    have : ∫ z : 𝕋, ((f z : ℝ) : ℂ) = ((∫ z : 𝕋, f z : ℝ) : ℂ) := integral_complex_ofReal
    rw [this, Complex.ofReal_re]
  change Tendsto _ L (𝓝 (∫ z : 𝕋, ((f z : ℝ) : ℂ)).re) at h2
  change Tendsto _ L (𝓝 (∫ z : 𝕋, f z))
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [h.1] with w hw
  change ((#(T w) : ℂ)⁻¹ * ∑ t ∈ T w, ((f (t • θ w) : ℝ) : ℂ)).re = ∫ z, f z ∂(emp (T w) (θ w))
  rw [emp]
  rw [ite_eq_left hw, integral_smul_measure, integral_finsetSum_measure fun t _ => by
    exact integrable_dirac (by simp)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

open Classical in
/-- Equidistributed points meet an open set at least in proportion to its length. -/
theorem EquiAlong.open_le {L : Filter ι} [L.NeBot] {T : ι → Finset ℕ} {θ : ι → 𝕋}
    (h : EquiAlong L T θ) {O : Set 𝕋} (hO : IsOpen O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in L, (len O - ε) * #(T w) ≤ #((T w).filter fun t => t • θ w ∈ O) := by
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto_emp hO
  rcases lt_or_ge (len O - ε) 0 with h2 | h2
  · exact Eventually.of_forall fun w => (mul_nonpos_of_nonpos_of_nonneg h2.le
      (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  change (volume : Measure 𝕋) O ≤ _ at h1
  have h3 : ENNReal.ofReal (len O - ε) < (volume : Measure 𝕋) O := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal h2 (measure_ne_top _ _)]
    change len O - ε < len O; linarith
  filter_upwards [eventually_lt_of_lt_liminf (h3.trans_le h1), h.1] with w hw hT
  change _ < emp (T w) (θ w) O at hw
  rw [ENNReal.ofReal_lt_iff_lt_toReal h2 (measure_ne_top _ _),
    emp_apply hT _ hO.measurableSet, lt_div_iff₀ (by exact_mod_cast card_pos.2 hT)] at hw
  exact hw.le

open Classical in
/-- Equidistributed points meet a closed set at most in proportion to its length. -/
theorem EquiAlong.le_closed {L : Filter ι} [L.NeBot] {T : ι → Finset ℕ} {θ : ι → 𝕋}
    (h : EquiAlong L T θ) {C : Set 𝕋} (hC : IsClosed C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in L, (#((T w).filter fun t => t • θ w ∈ C) : ℝ) ≤ (len C + ε) * #(T w) := by
  filter_upwards [h.open_le hC.isOpen_compl hε, h.1] with w hw hT
  have h1 : len Cᶜ = 1 - len C := by
    rw [len, len, measure_compl hC.measurableSet (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have h2 := card_filter_add_card_filter_not (s := T w) (fun t => t • θ w ∈ C)
  have h3 : (#((T w).filter fun t => t • θ w ∈ C) : ℝ)
      + #((T w).filter fun t => ¬ t • θ w ∈ C) = #(T w) := by exact_mod_cast h2
  simp only [Set.mem_compl_iff] at hw
  rw [h1] at hw
  linarith

open Classical in
/-- The proportion of equidistributed points in an arc tends to the length of this arc. -/
theorem EquiAlong.arc {L : Filter ι} [L.NeBot] {T : ι → Finset ℕ} {θ : ι → 𝕋}
    (h : EquiAlong L T θ) (c : 𝕋) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    Tendsto (fun w => (#((T w).filter fun t => ‖t • θ w - c‖ ≤ r) : ℝ) / #(T w)) L
      (𝓝 (2 * r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.open_le (Metric.isOpen_ball (x := c) (ε := r)) (half_pos hε),
    h.le_closed (Metric.isClosed_closedBall (x := c) (ε := r)) (half_pos hε), h.1] with w a b hT
  have hT' : (0 : ℝ) < #(T w) := by exact_mod_cast card_pos.2 hT
  rw [len_ball c h0 h1] at a
  rw [len_closedBall c h0 h1] at b
  have a' : (#((T w).filter fun t => t • θ w ∈ Metric.ball c r) : ℝ)
      ≤ #((T w).filter fun t => ‖t • θ w - c‖ ≤ r) := by
    have : (T w).filter (fun t => t • θ w ∈ Metric.ball c r)
        ⊆ (T w).filter fun t => ‖t • θ w - c‖ ≤ r := by
      refine monotone_filter_right _ fun t _ ht => ?_
      rw [Metric.mem_ball, dist_eq_norm] at ht; exact ht.le
    exact_mod_cast card_le_card this
  simp only [Metric.mem_closedBall, dist_eq_norm] at b
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hT']; nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ hT']; nlinarith

/-! ### Expansion -/

/-- A compact set of reals gains at least `2 r` in measure when it is thickened by `r`, and if it
gains no more then it is an interval. -/
theorem real_expand {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    volume K + ENNReal.ofReal (2 * r) ≤ volume (Metric.thickening r K) ∧
      (volume (Metric.thickening r K) ≤ volume K + ENNReal.ofReal (2 * r) →
        ∃ m M : ℝ, m ≤ M ∧ K = Set.Icc m M) := by
  obtain ⟨m, hm, hmin⟩ := hK.exists_isLeast hne
  obtain ⟨M, hM, hmax⟩ := hK.exists_isGreatest hne
  have hmM : m ≤ M := hmin hM
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have e : ENNReal.ofReal (2 * r) = volume (Set.Ioo (m - r) m ∪ Set.Ioo M (M + r)) := by
    rw [measure_union _ measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    · congr 1; ring
    · rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨h2, _⟩; linarith
  have d1 : Disjoint K (Set.Ioo (m - r) m ∪ Set.Ioo M (M + r)) := by
    rw [Set.disjoint_left]
    rintro x hx (h | h)
    · linarith [hmin hx, h.2]
    · linarith [hmax hx, h.1]
  have s1 : Set.Ioo (m - r) m ∪ Set.Ioo M (M + r) ⊆ Metric.thickening r K := by
    rintro x (h | h)
    · exact Metric.mem_thickening_iff.2 ⟨m, hm, by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]⟩
    · exact Metric.mem_thickening_iff.2 ⟨M, hM, by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]⟩
  have hU : MeasurableSet (Set.Ioo (m - r) m ∪ Set.Ioo M (M + r)) :=
    measurableSet_Ioo.union measurableSet_Ioo
  have hsum : volume K + ENNReal.ofReal (2 * r)
      = volume (K ∪ (Set.Ioo (m - r) m ∪ Set.Ioo M (M + r))) := by
    rw [e, measure_union d1 hU]
  constructor
  · rw [hsum]
    exact measure_mono (Set.union_subset (Metric.self_subset_thickening hr K) s1)
  · intro hle
    refine ⟨m, M, hmM, Set.Subset.antisymm (fun x hx => ⟨hmin hx, hmax hx⟩) fun x hx => ?_⟩
    by_contra hxK
    have hK1 : IsCompact (K ∩ Set.Iic x) := hK.inter_right isClosed_Iic
    obtain ⟨a, ha, hamax⟩ := hK1.exists_isGreatest ⟨m, hm, hx.1⟩
    have hax : a < x := lt_of_le_of_ne ha.2 fun h => hxK (h ▸ ha.1)
    have d2 : Disjoint (K ∪ (Set.Ioo (m - r) m ∪ Set.Ioo M (M + r)))
        (Set.Ioo a (min x (a + r))) := by
      rw [Set.disjoint_left]
      rintro y (h | h | h) ⟨h1, h2⟩
      · have := hamax ⟨h, (h2.trans_le (min_le_left _ _)).le⟩
        linarith
      · linarith [hmin ha.1, h.2]
      · linarith [h.1, hx.2, h2.trans_le (min_le_left _ _)]
    have s2 : Set.Ioo a (min x (a + r)) ⊆ Metric.thickening r K := by
      rintro y ⟨h1, h2⟩
      refine Metric.mem_thickening_iff.2 ⟨a, ha.1, ?_⟩
      have := h2.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h3 := measure_mono (μ := volume) (Set.union_subset
      (Set.union_subset (Metric.self_subset_thickening hr K) s1) s2)
    rw [measure_union d2 measurableSet_Ioo, ← hsum, Real.volume_Ioo] at h3
    have h4 := h3.trans hle
    have hfin : volume K + ENNReal.ofReal (2 * r) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hK.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩
    have h5 : ENNReal.ofReal (min x (a + r) - a) ≤ 0 := by
      refine (ENNReal.add_le_add_iff_left hfin).1 ?_
      rwa [add_zero]
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h5
    have : a < min x (a + r) := lt_min hax (by linarith)
    linarith

/-- **Expansion on the circle.** Below saturation a nonempty closed set gains at least `2 r` in
length when it is thickened by `r`, and if it gains no more then it is an arc. -/
theorem expand {D : Set 𝕋} (hD : IsClosed D) (hne : D.Nonempty) {r : ℝ} (hr : 0 < r)
    (h1 : len (Metric.thickening r D) < 1) :
    len D + 2 * r ≤ len (Metric.thickening r D) ∧
      (len (Metric.thickening r D) ≤ len D + 2 * r → ∃ c, D ⊆ Metric.closedBall c (len D / 2)) := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ Metric.thickening r D := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, len, measure_univ] at h1
    simp at h1
  obtain ⟨p', rfl⟩ := QuotientAddGroup.mk_surjective p
  change (p' : 𝕋) ∉ _ at hp
  have hfar : ∀ y : ℝ, (y : 𝕋) ∈ D → ∀ k : ℤ, r ≤ |y - p' - k| := by
    intro y hy k
    by_contra! h
    refine hp (Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩)
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
    refine lt_of_le_of_lt ?_ h
    rw [UnitAddCircle.norm_eq]; exact round_le _ _
  set K : Set ℝ := ((↑) : ℝ → 𝕋) ⁻¹' D ∩ Set.Icc (p' + r) (p' + 1 - r)
  have hKc : IsCompact K :=
    (isCompact_Icc.inter_left (hD.preimage (AddCircle.continuous_mk' 1)))
  have hKeq : ((↑) : ℝ → 𝕋) ⁻¹' D ∩ Set.Ioc p' (p' + 1) = K := by
    ext y
    constructor
    · rintro ⟨h, h2⟩
      have a := hfar y h 0
      have b := hfar y h 1
      push_cast at a b
      rw [sub_zero, abs_of_pos (by linarith [h2.1])] at a
      rw [abs_of_nonpos (by linarith [h2.2])] at b
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h2⟩
      exact ⟨h, by linarith [h2.1], by linarith [h2.2]⟩
  have vD : (volume : Measure 𝕋) D = volume K := by
    rw [AddCircle.add_projection_respects_measure 1 p' hD.measurableSet, ← hKeq]
  have hKne : K.Nonempty := by
    obtain ⟨d, hd⟩ := hne
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective d
    have h3 := toIocMod_mem_Ioc (zero_lt_one' ℝ) p' y
    refine ⟨toIocMod (zero_lt_one' ℝ) p' y, ?_⟩
    rw [← hKeq]
    refine ⟨?_, h3⟩
    have : ((toIocMod (zero_lt_one' ℝ) p' y : ℝ) : 𝕋) = (y : 𝕋) := by
      rw [toIocMod, AddCircle.coe_sub]
      have : ((toIocDiv (zero_lt_one' ℝ) p' y • (1 : ℝ) : ℝ) : 𝕋) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨_, rfl⟩
      rw [this, sub_zero]
    change ((toIocMod (zero_lt_one' ℝ) p' y : ℝ) : 𝕋) ∈ D
    rw [this]; exact hd
  have vT : volume (Metric.thickening r K) ≤ (volume : Measure 𝕋) (Metric.thickening r D) := by
    rw [AddCircle.add_projection_respects_measure 1 p' Metric.isOpen_thickening.measurableSet]
    refine measure_mono fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hy
    rw [Real.dist_eq, abs_lt] at hyz
    refine ⟨Metric.mem_thickening_iff.2 ⟨z, hz.1, ?_⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    change dist (y : 𝕋) (z : 𝕋) < r
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (norm_coe_le _).trans_lt (abs_lt.2 hyz)
  obtain ⟨e1, e2⟩ := real_expand hKc hKne hr
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have e3 : (volume K + ENNReal.ofReal (2 * r)).toReal = len D + 2 * r := by
    rw [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
      len, vD]
  constructor
  · rw [← e3]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (e1.trans vT)
  · intro h
    rw [← e3] at h
    have h4 := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩)).1 h
    obtain ⟨m, M, hmM, hKI⟩ := e2 (vT.trans h4)
    have hl : len D = M - m := by
      rw [len, vD, hKI, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    refine ⟨(((m + M) / 2 : ℝ) : 𝕋), fun d hd => ?_⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective d
    have h3 := toIocMod_mem_Ioc (zero_lt_one' ℝ) p' y
    have h5 : ((toIocMod (zero_lt_one' ℝ) p' y : ℝ) : 𝕋) = (y : 𝕋) := by
      rw [toIocMod, AddCircle.coe_sub]
      have : ((toIocDiv (zero_lt_one' ℝ) p' y • (1 : ℝ) : ℝ) : 𝕋) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨_, rfl⟩
      rw [this, sub_zero]
    have h6 : toIocMod (zero_lt_one' ℝ) p' y ∈ K := by
      rw [← hKeq]; exact ⟨by change _ ∈ D; rw [h5]; exact hd, h3⟩
    rw [hKI] at h6
    change (y : 𝕋) ∈ _
    rw [← h5, Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub, hl]
    refine (norm_coe_le _).trans ?_
    rw [abs_le]; constructor <;> linarith [h6.1, h6.2]

end AckelsbergRichterStability
