import Conjectures.BukhZeroSumSphere.Defs
import Conjectures.BukhZeroSumSphere.Spectral

/-!
# Scores of antipodal pairs

The score of `x` is `1` if both `x` and `-x` belong to the set, `-1` if neither does, and `0`
otherwise. If `y - z = x` for unit vectors and both `x` and `-x` belong to the set, then the sum of
the scores of `y` and `z` is at most minus the difference of their absolute values. The last
theorem is the spectral inequality for the average at inner product `1 / 2`.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable {E : Type*} [NormedAddCommGroup E]

/-- The indicator function of a set. -/
def ind (A : Set E) (x : E) : ℝ := A.indicator 1 x

/-- The indicator of the points whose antipodal pair is contained in the set. -/
def both (A : Set E) (x : E) : ℝ := ind A x * ind A (-x)

/-- The score of the antipodal pair of `x`. -/
def score (A : Set E) (x : E) : ℝ := ind A x + ind A (-x) - 1

variable {A : Set E}

omit [NormedAddCommGroup E] in
theorem ind_cases (A : Set E) (x : E) : (x ∈ A ∧ ind A x = 1) ∨ (x ∉ A ∧ ind A x = 0) := by
  by_cases h : x ∈ A
  · exact Or.inl ⟨h, by simp [ind, h]⟩
  · exact Or.inr ⟨h, by simp [ind, h]⟩

theorem score_neg (x : E) : score A (-x) = score A x := by simp only [score, neg_neg]; ring

theorem both_neg (x : E) : both A (-x) = both A x := by simp only [both, neg_neg]; ring

theorem both_eq (x : E) : both A x = (|score A x| + score A x) / 2 := by
  rcases ind_cases A x with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases ind_cases A (-x) with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    norm_num [both, score, h, h']

theorem both_mul_score (x : E) : both A x * score A x = both A x := by
  rcases ind_cases A x with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases ind_cases A (-x) with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    norm_num [both, score, h, h']

theorem both_mul_self (x : E) : both A x * both A x = both A x := by
  rcases ind_cases A x with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases ind_cases A (-x) with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    norm_num [both, h, h']

theorem score_mul_self (x : E) : score A x * score A x = |score A x| := by
  rcases ind_cases A x with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases ind_cases A (-x) with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    norm_num [score, h, h']

theorem abs_score_le (x : E) : |score A x| ≤ 1 := by
  rcases ind_cases A x with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases ind_cases A (-x) with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    norm_num [score, h, h']

theorem both_nonneg (x : E) : 0 ≤ both A x := by rw [both_eq]; linarith [neg_abs_le (score A x)]

theorem both_le (x : E) : both A x ≤ 1 := by
  rw [both_eq]; linarith [abs_score_le (A := A) x, le_abs_self (score A x)]

theorem abs_both_le (x : E) : |both A x| ≤ 1 := by rw [abs_of_nonneg (both_nonneg x)]; exact both_le x

/-- The pointwise inequality for two points whose difference has both antipodes in the set. -/
theorem both_mul_score_add [MeasurableSpace E] (hA : Free A) {x y z : E} (h : y - z = x) :
    both A x * (score A y + score A z) ≤ -(both A x * |(|score A y| - |score A z|)|) := by
  have h1 : ¬(-x ∈ A ∧ y ∈ A ∧ -z ∈ A) := fun ⟨a, b, c⟩ => hA.free _ a _ b _ c (by rw [← h]; abel)
  have h2 : ¬(x ∈ A ∧ -y ∈ A ∧ z ∈ A) := fun ⟨a, b, c⟩ => hA.free _ a _ b _ c (by rw [← h]; abel)
  rcases ind_cases A x with ⟨m1, e1⟩ | ⟨m1, e1⟩
  swap; · simp [both, e1]
  rcases ind_cases A (-x) with ⟨m2, e2⟩ | ⟨m2, e2⟩
  swap; · simp [both, e2]
  rcases ind_cases A y with ⟨m3, e3⟩ | ⟨m3, e3⟩ <;> rcases ind_cases A (-y) with ⟨m4, e4⟩ | ⟨m4, e4⟩ <;>
    rcases ind_cases A z with ⟨m5, e5⟩ | ⟨m5, e5⟩ <;>
    rcases ind_cases A (-z) with ⟨m6, e6⟩ | ⟨m6, e6⟩ <;>
    first
    | (exfalso; exact h1 ⟨m2, m3, m6⟩)
    | (exfalso; exact h2 ⟨m1, m4, m5⟩)
    | (simp only [both, score, e1, e2, e3, e4, e5, e6]; norm_num)

variable [MeasurableSpace E]

omit [NormedAddCommGroup E] in
theorem measurable_ind (hA : MeasurableSet A) : Measurable (ind A) := measurable_one.indicator hA

variable [BorelSpace E]

theorem measurable_score (hA : MeasurableSet A) : Measurable (score A) :=
  ((measurable_ind hA).add ((measurable_ind hA).comp measurable_neg)).sub measurable_const

theorem measurable_both (hA : MeasurableSet A) : Measurable (both A) :=
  (measurable_ind hA).mul ((measurable_ind hA).comp measurable_neg)

theorem bdd_score (hA : MeasurableSet A) : Bdd (score A) :=
  ⟨measurable_score hA, 1, fun x _ => abs_score_le x⟩

theorem bdd_both (hA : MeasurableSet A) : Bdd (both A) :=
  ⟨measurable_both hA, 1, fun x _ => abs_both_le x⟩

theorem bdd_abs_score (hA : MeasurableSet A) : Bdd fun x => |score A x| :=
  ⟨continuous_abs.measurable.comp (measurable_score hA), 1, fun x _ => by rw [abs_abs]; exact abs_score_le x⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem integral_neg_sph (f : E → ℝ) : ∫ x, f (-x) ∂sph E = ∫ x, f x ∂sph E :=
  integral_act (ofIso (LinearIsometryEquiv.neg ℝ)) f

/-- The mean score is twice the measure minus one. -/
theorem integral_score (hA : MeasurableSet A) : ∫ x, score A x ∂sph E = 2 * (sph E).real A - 1 := by
  have h1 : Integrable (ind A) (sph E) := (integrable_const (1 : ℝ)).indicator hA
  have h2 : Integrable (fun x => ind A (-x)) (sph E) := by
    have : MeasurePreserving (fun x : E => -x) (sph E) (sph E) :=
      mp_sph (ofIso (LinearIsometryEquiv.neg ℝ))
    exact this.integrable_comp_of_integrable h1
  have h3 : ∫ x, ind A x ∂sph E = (sph E).real A := integral_indicator_one hA
  simp only [score]
  have h4 : Integrable (fun x => ind A x + ind A (-x)) (sph E) := h1.add h2
  rw [integral_sub h4 (integrable_const _), integral_add h1 h2, integral_neg_sph, h3]
  simp; ring

theorem integral_abs_score (hA : MeasurableSet A) :
    ∫ x, |score A x| ∂sph E = 2 * ∫ x, both A x ∂sph E - ∫ x, score A x ∂sph E := by
  rw [← integral_const_mul, ← integral_sub ((bdd_both hA).integrable.const_mul _)
    (bdd_score hA).integrable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [both_eq]; ring

theorem exists_inner_eq (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫ = t := by
  obtain ⟨z, hz⟩ := (ae_perp hd (norm_pole E)).exists
  exact ⟨pole E, tilt t (pole E) z, norm_pole E, norm_tilt ht (norm_pole E) hz,
    inner_tilt t (norm_pole E) z⟩

/-- If both antipodes `x` and `-x` belong to the set, then the mean score over the points at inner
product `1 / 2` with `x` is nonpositive. -/
theorem avg_score_nonpos (hA : Free A) {x : E} (hx : both A x = 1) :
    avg (1 / 2) (score A) x ≤ 0 := by
  have hm : Measurable fun z : E => score A (tilt (1 / 2) x z) :=
    (measurable_score hA.meas).comp
      ((measurable_tilt (1 / 2)).comp (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun z : E => score A (tilt (1 / 2) x z)) (sph E) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => abs_score_le _)
  have h1 : ∫ z, score A (tilt (1 / 2) x (-z)) ∂sph E = avg (1 / 2) (score A) x :=
    integral_neg_sph fun z => score A (tilt (1 / 2) x z)
  have hi' : Integrable (fun z : E => score A (tilt (1 / 2) x (-z))) (sph E) :=
    Integrable.of_bound (hm.comp measurable_neg).aestronglyMeasurable 1
      (ae_of_all _ fun z => abs_score_le _)
  have h2 : ∫ z, (score A (tilt (1 / 2) x z) + score A (tilt (1 / 2) x (-z))) ∂sph E ≤ 0 := by
    refine integral_nonpos fun z => ?_
    have hp : perp x (-z) = -perp x z := by
      rw [perp, perp, inner_neg_right, neg_smul, sub_neg_eq_add, ← smul_neg, neg_sub,
        show -z + ⟪x, z⟫ • x = ⟪x, z⟫ • x - z by abel, norm_sub_rev]
    have h3 := both_mul_score_add hA (x := x) (y := tilt (1 / 2) x z)
      (z := -tilt (1 / 2) x (-z)) (by rw [tilt, tilt, hp]; module)
    rw [hx, one_mul, one_mul, score_neg] at h3
    exact h3.trans (neg_nonpos.mpr (abs_nonneg _))
  rw [integral_add hi hi', h1] at h2
  change avg (1 / 2) (score A) x + avg (1 / 2) (score A) x ≤ 0 at h2
  linarith

/-- The mean score at inner product `1 / 2`, integrated over the points with both antipodes in the
set, is nonpositive. -/
theorem inner_both_sop_nonpos (hd : 2 ≤ finrank ℝ E) (hA : Free A) :
    ⟪(bdd_both hA.meas).toL, sop (1 / 2) (bdd_score hA.meas).toL⟫ ≤ 0 := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_inner_eq (E := E) hd (t := 1 / 2) (by norm_num [abs_le])
  have hq' : ‖p - q‖ = 1 := by
    have : ‖p - q‖ ^ 2 = 1 := by rw [norm_sub_sq_real, hp, hq, h]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have h' : ⟪p, p - q⟫ = 1 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp, h]; norm_num
  have h1 := (bdd_both hA.meas).inner_sop (bdd_score hA.meas) hp hq
  have h2 := (bdd_both hA.meas).inner_sop (bdd_score hA.meas) hp hq'
  rw [h] at h1
  rw [h'] at h2
  have hint {r : E} : Integrable (fun g => both A (act g p) * score A (act g r)) (haar E) := by
    refine Integrable.of_bound (C := 1) (((measurable_both hA.meas).comp (measurable_act_left p)).mul
      ((measurable_score hA.meas).comp (measurable_act_left r))).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [norm_mul]
    exact (mul_le_mul (abs_both_le _) (abs_score_le _) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le
  have h3 : ∫ g, both A (act g p) * score A (act g q) + both A (act g p) * score A (act g (p - q))
      ∂haar E ≤ 0 := by
    refine integral_nonpos fun g => ?_
    have h4 := both_mul_score_add hA (x := act g p) (y := act g q) (z := -act g (p - q)) (by simp)
    rw [score_neg] at h4
    have h5 := mul_nonneg (both_nonneg (A := A) (act g p))
      (abs_nonneg (|score A (act g q)| - |score A (act g (p - q))|))
    simp only [Pi.zero_apply]
    linarith
  rw [integral_add hint hint, ← h1, ← h2] at h3
  linarith

/-- An estimate for the bilinear form of an averaging operator on two even functions from bounds
for its eigenvalues in positive even degrees. -/
theorem form_bound (hd : 2 ≤ finrank ℝ E) {t c r : ℝ} (ht : |t| ≤ 1)
    (hq : ∀ j, Even j → 0 < j → |qev (finrank ℝ E - 1) t j - c| ≤ r) {u v : E → ℝ} (hu : Bdd u)
    (hv : Bdd v) (hu' : ∀ x, u (-x) = u x) :
    |⟪hu.toL, sop t hv.toL⟫ - c * ⟪hu.toL, hv.toL⟫ -
        (1 - c) * ((∫ x, u x ∂sph E) * ∫ x, v x ∂sph E)| ≤
      r * (√(‖hu.toL‖ ^ 2 - (∫ x, u x ∂sph E) ^ 2) * √(‖hv.toL‖ ^ 2 - (∫ x, v x ∂sph E) ^ 2)) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hq 2 (by decide) (by norm_num))
  have hone : ‖one E‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_one, integral_congr_ae coe_one]; simp
  have hD0 {f : E → ℝ} (hf : Bdd f) : D 0 hf.toL = (∫ x, f x ∂sph E) • one E := by
    rw [D_zero, integral_congr_ae hf.coe_toL]
  have hN0 {f : E → ℝ} (hf : Bdd f) : ‖D 0 hf.toL‖ ^ 2 = (∫ x, f x ∂sph E) ^ 2 := by
    rw [hD0, norm_smul, mul_pow, hone, mul_one, Real.norm_eq_abs, sq_abs]
  have hI0 : ⟪D 0 hu.toL, D 0 hv.toL⟫ = (∫ x, u x ∂sph E) * ∫ x, v x ∂sph E := by
    rw [hD0, hD0, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hone]
    simp
  have hsum {f : E → ℝ} (hf : Bdd f) (N : ℕ) : ∑ j ∈ Finset.range N, ‖D (j + 1) hf.toL‖ ^ 2 ≤
      ‖hf.toL‖ ^ 2 - (∫ x, f x ∂sph E) ^ 2 := by
    have h1 := ge_of_tendsto (tendsto_sum_sq hf.toL) (eventually_atTop.mpr ⟨N + 1, fun M hM =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun i _ _ =>
        sq_nonneg ‖D i hf.toL‖⟩)
    rw [Finset.sum_range_succ', hN0] at h1
    linarith
  have hlim := (((tendsto_sum_sop hd ht hu.toL hv.toL).sub
    ((tendsto_sum_D hu.toL hv.toL).const_mul c)).sub_const
      ((1 - c) * ((∫ x, u x ∂sph E) * ∫ x, v x ∂sph E))).abs
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 : ∑ j ∈ Finset.range (N + 1), qev (finrank ℝ E - 1) t j * ⟪D j hu.toL, D j hv.toL⟫ -
      c * ∑ j ∈ Finset.range (N + 1), ⟪D j hu.toL, D j hv.toL⟫ -
      (1 - c) * ((∫ x, u x ∂sph E) * ∫ x, v x ∂sph E) = ∑ j ∈ Finset.range N,
        (qev (finrank ℝ E - 1) t (j + 1) - c) * ⟪D (j + 1) hu.toL, D (j + 1) hv.toL⟫ := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hI0]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show qev (finrank ℝ E - 1) t 0 = 1 by simp [qev, mom]]
    ring
  rw [h1]
  calc _ ≤ ∑ j ∈ Finset.range N, r * (‖D (j + 1) hu.toL‖ * ‖D (j + 1) hv.toL‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rcases Nat.even_or_odd (j + 1) with hj | hj
        · rw [abs_mul]
          exact mul_le_mul (hq _ hj (Nat.succ_pos j)) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) hr
        · rw [D_odd hd hu hu' hj]; simp
    _ = r * ∑ j ∈ Finset.range N, ‖D (j + 1) hu.toL‖ * ‖D (j + 1) hv.toL‖ := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_) hr
        exact mul_le_mul (Real.sqrt_le_sqrt (hsum hu N)) (Real.sqrt_le_sqrt (hsum hv N))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The spectral inequality: if the eigenvalues at inner product `1 / 2` in positive even degrees
lie in `[-a, b]`, the mean score `β` satisfies the displayed bound whenever it is positive. -/
theorem spectral_inequality (hd : 2 ≤ finrank ℝ E) (hA : Free A) {a b : ℝ} (hab : 0 < a + b)
    (hq : ∀ j, Even j → 0 < j → qev (finrank ℝ E - 1) (1 / 2) j ∈ Set.Icc (-a) b) {β : ℝ}
    (hβ : β = 2 * (sph E).real A - 1) (hβ0 : 0 < β) :
    (2 * β + (b - a) * (1 - β)) / (a + b) ≤ √2 - √(β * (1 + β)) := by
  have hB := bdd_both hA.meas
  have hS := bdd_score hA.meas
  rw [← integral_score hA.meas] at hβ
  set p := ∫ x, both A x ∂sph E with hp
  have h1 := form_bound hd (t := 1 / 2) (c := (b - a) / 2) (r := (a + b) / 2)
    (by norm_num [abs_le]) (fun j hj hj' => by
      obtain ⟨h1, h2⟩ := hq j hj hj'
      rw [abs_le]; constructor <;> linarith) hB hS both_neg
  have h2 := inner_both_sop_nonpos hd hA
  have h3 : ⟪hB.toL, hS.toL⟫ = p := by rw [hB.inner hS]; simp only [both_mul_score, hp]
  have h4 : ‖hB.toL‖ ^ 2 = p := by
    rw [← real_inner_self_eq_norm_sq, hB.inner hB]; simp only [both_mul_self, hp]
  have h5 : ‖hS.toL‖ ^ 2 = 2 * p - β := by
    rw [← real_inner_self_eq_norm_sq, hS.inner hS]
    simp only [score_mul_self]
    rw [integral_abs_score hA.meas, hβ]
  rw [h3, h4, h5, ← hβ, ← hp] at h1
  have hp1 : p ≤ 1 := by
    have := integral_mono hB.integrable (integrable_const (1 : ℝ)) (fun x => both_le (A := A) x)
    simpa using this
  have hpβ : β ≤ p := by
    have h7 : β ≤ ∫ x, |score A x| ∂sph E := by
      rw [hβ]
      exact integral_mono hS.integrable (bdd_abs_score hA.meas).integrable fun x => le_abs_self _
    rw [integral_abs_score hA.meas, ← hβ] at h7
    linarith
  have hp0 : 0 < p := hβ0.trans_le hpβ
  have hβ1 : β ≤ 1 := hpβ.trans hp1
  set K := β * (1 + β) with hK
  have hK0 : 0 ≤ K := by positivity
  have hK2 : √K ≤ √2 := Real.sqrt_le_sqrt (by nlinarith)
  have h6 : √(p - p ^ 2) * √(2 * p - β - β ^ 2) ≤ p * (√2 - √K) := by
    rw [← Real.sqrt_mul (by nlinarith)]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hp0.le (by linarith), ?_⟩
    have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have e2 := Real.sq_sqrt hK0
    have e3 : (p * (√2 - √K)) ^ 2 - (p - p ^ 2) * (2 * p - β - β ^ 2) = p * (√2 * p - √K) ^ 2 := by
      rw [show 2 * p - β - β ^ 2 = √2 ^ 2 * p - √K ^ 2 by rw [e1, e2, hK]; ring]
      ring
    nlinarith [mul_nonneg hp0.le (sq_nonneg (√2 * p - √K))]
  have h7 := (abs_le.mp h1).1
  have h8 : p * ((2 * β + (b - a) * (1 - β)) / 2) ≤ p * ((a + b) / 2 * (√2 - √K)) := by
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (a + b) / 2 by linarith)
    linarith
  have h9 := le_of_mul_le_mul_left h8 hp0
  rw [div_le_iff₀ hab]
  linarith

end BukhZeroSumSphere
