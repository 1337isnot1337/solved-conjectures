import Conjectures.BukhZeroSumSphere.Frames
import Conjectures.BukhZeroSumSphere.Tail

/-!
# The error of order `log ^ 4 d / d ^ 2`

The weighted inequality on frames, the normalization error and the comparison of eigenvalues are
combined. All constants are explicit but not optimized.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

section Forms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The component of degree two is controlled by an averaging operator with almost nonnegative
eigenvalues. -/
theorem norm_D_two_sq_le (hd : 2 ≤ finrank ℝ E) {t ε q : ℝ} (ht : |t| ≤ 1) (hε : 0 ≤ ε)
    (h1 : ∀ j, -ε ≤ qev (finrank ℝ E - 1) t j) (h2 : q ≤ qev (finrank ℝ E - 1) t 2) (f : L2 E) :
    q * ‖D 2 f‖ ^ 2 ≤ ⟪f, sop t f⟫ + ε * ‖f‖ ^ 2 := by
  refine ge_of_tendsto ((tendsto_sum_sop hd ht f f).add ((tendsto_sum_sq f).const_mul ε))
    (eventually_atTop.mpr ⟨3, fun N hN => ?_⟩)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [real_inner_self_eq_norm_sq, ← add_mul]
  have h3 : ∀ j ∈ Finset.range N, 0 ≤ (qev (finrank ℝ E - 1) t j + ε) * ‖D j f‖ ^ 2 :=
    fun j _ => mul_nonneg (by linarith [h1 j]) (sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum h3 (Finset.mem_range.mpr (show 2 < N by lia)))
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Comparison of the forms of two averaging operators from a comparison of eigenvalues. -/
theorem inner_sop_le (hd : 2 ≤ finrank ℝ E) {b c K ε : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (h : ∀ j, qev (finrank ℝ E - 1) b j ≤ K * qev (finrank ℝ E - 1) c j ^ 2 + ε) (f : L2 E) :
    ⟪f, sop b f⟫ ≤ K * ‖sop c f‖ ^ 2 + ε * ‖f‖ ^ 2 := by
  refine le_of_tendsto_of_tendsto' (tendsto_sum_sop hd hb f f)
    (((tendsto_sum_sq (sop c f)).const_mul K).add ((tendsto_sum_sq f).const_mul ε)) fun N => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [real_inner_self_eq_norm_sq, D_sop hd hc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right (h j) (sq_nonneg ‖D j f‖)]

theorem norm_toL_le {f : E → ℝ} (hf : Bdd f) (h : ∀ x, |f x| ≤ 1) : ‖hf.toL‖ ^ 2 ≤ 1 := by
  rw [← real_inner_self_eq_norm_sq, hf.inner hf]
  have := integral_mono (hf.integrable_mul hf.integrable) (integrable_const (1 : ℝ)) fun x => by
    change f x * f x ≤ 1
    have := abs_le.mp (h x)
    nlinarith
  simpa using this

end Forms

section Means

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Nontrivial (Hyp E)] {A : Set E}
  (hA : MeasurableSet A)
include hA

theorem integrable_mean : Integrable (mean A) (haar E) :=
  Integrable.of_bound (measurable_mean hA).aestronglyMeasurable 1
    (ae_of_all _ fun g => (abs_mean_le g).trans (supp_le hA g))

theorem mean_sq_le (g : O E) :
    mean A g ^ 2 ≤ mean A g ^ 2 / supp A g ∧ mean A g ^ 2 / supp A g ≤ 1 := by
  have h1 := abs_mean_le (A := A) g
  have hs0 : 0 ≤ supp A g := (abs_nonneg _).trans h1
  have hs1 := supp_le hA g
  have h2 : mean A g ^ 2 ≤ supp A g ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · have h3 : mean A g = 0 := abs_nonpos_iff.mp (h1.trans h0.ge)
    simp [h3]
  · refine ⟨(le_div_iff₀ h0).mpr (mul_le_of_le_one_right (sq_nonneg _) hs1), ?_⟩
    rw [div_le_one h0]
    nlinarith

theorem integrable_mean_sq : Integrable (fun g => mean A g ^ 2) (haar E) ∧
    Integrable (fun g => mean A g ^ 2 / supp A g) (haar E) := by
  refine ⟨Integrable.of_bound ((measurable_mean hA).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun g => ?_), Integrable.of_bound (((measurable_mean hA).pow_const 2).div
      (measurable_supp hA)).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mean_sq_le hA g).1.trans (mean_sq_le hA g).2
  · rw [Real.norm_eq_abs, abs_of_nonneg ((sq_nonneg _).trans (mean_sq_le hA g).1)]
    exact (mean_sq_le hA g).2

/-- Replacing the ratio by the quotient of the means in the weighted inequality on frames gives the
mean score plus the normalized mean square. -/
theorem integral_quotient : ∫ g, ∫ v, (|gf A g v| + gf A g v) * (mean A g / supp A g)
    ∂sph (Hyp E) ∂haar E =
      ∫ x, score A x ∂sph E + ∫ g, mean A g ^ 2 / supp A g ∂haar E := by
  have h1 (g : O E) : ∫ v, (|gf A g v| + gf A g v) * (mean A g / supp A g) ∂sph (Hyp E) =
      mean A g + mean A g ^ 2 / supp A g := by
    rw [integral_mul_const, integral_add (bdd_abs_gf hA g).integrable (bdd_gf hA g).integrable]
    change (supp A g + mean A g) * (mean A g / supp A g) = _
    rcases eq_or_ne (supp A g) 0 with h0 | h0
    · have : mean A g = 0 := abs_nonpos_iff.mp (by rw [← h0]; exact abs_mean_le g)
      simp [h0, this]
    · field_simp
  simp only [h1]
  rw [integral_add (integrable_mean hA) (integrable_mean_sq hA).2, integral_mean hA]

end Means

/-- The inequality for one first vector: the weighted mean of the ratio is at least the mean plus
the normalized mean square, up to twice the normalization error. -/
theorem weighted_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ finrank ℝ E) {g : E → ℝ} (hg : Bdd g) (hf : Bdd fun x => |g x|) :
    (∫ y, g y ∂sph E) + (∫ y, g y ∂sph E) ^ 2 / (∫ y, |g y| ∂sph E) -
      2 * ∫ x, |g x| * |ratio g x - (∫ y, g y ∂sph E) / ∫ y, |g y| ∂sph E| ∂sph E ≤
      ∫ x, (|g x| + g x) * ratio g x ∂sph E := by
  set a := ∫ y, g y ∂sph E with ha
  set s := ∫ y, |g y| ∂sph E with hs
  have has : |a| ≤ s := abs_integral_le_integral_abs
  have hR := hg.ratio hd hf
  have hE : Bdd fun x => |ratio g x - a / s| := by
    obtain ⟨hm, C, hC⟩ := hR
    exact ⟨continuous_abs.measurable.comp (hm.sub_const _), C + |a / s|, fun x hx => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (by linarith [hC x hx])⟩
  have i1 := hf.integrable_mul hE.integrable
  have i3 : Integrable (fun x => |g x| + g x) (sph E) := hf.integrable.add hg.integrable
  have i2 := (hf.integrable_mul hR.integrable).add (hg.integrable_mul hR.integrable)
  have h1 : ∫ x, ((a / s) * (|g x| + g x) - 2 * (|g x| * |ratio g x - a / s|)) ∂sph E ≤
      ∫ x, (|g x| + g x) * ratio g x ∂sph E := by
    refine integral_mono ((i3.const_mul _).sub (i1.const_mul 2))
      (i2.congr (ae_of_all _ fun x => ?_)) fun x => ?_
    · simp only [Pi.add_apply]; ring
    · have h2 := neg_abs_le (ratio g x - a / s)
      have h3 := le_abs_self (g x)
      have h4 := neg_abs_le (g x)
      have h5 := abs_nonneg (ratio g x - a / s)
      change (a / s) * (|g x| + g x) - 2 * (|g x| * |ratio g x - a / s|) ≤
        (|g x| + g x) * ratio g x
      nlinarith [mul_nonneg (show 0 ≤ |g x| + g x by linarith)
        (show 0 ≤ ratio g x - a / s + |ratio g x - a / s| by linarith),
        mul_nonneg (show 0 ≤ |g x| - g x by linarith) h5]
  refine le_trans (le_of_eq ?_) h1
  rw [integral_sub (i3.const_mul _) (i1.const_mul 2),
    integral_const_mul, integral_const_mul, integral_add hf.integrable hg.integrable, ← ha, ← hs]
  rcases eq_or_ne s 0 with h0 | h0
  · have : a = 0 := abs_nonpos_iff.mp (by rw [← h0]; exact has)
    simp [h0, this]
  · field_simp

theorem young {η x y : ℝ} (hη : 0 < η) : x * y ≤ η * y ^ 2 + x ^ 2 / (4 * η) := by
  have : η * y ^ 2 + x ^ 2 / (4 * η) - x * y = (2 * η * y - x) ^ 2 / (4 * η) := by
    field_simp; ring
  have h2 : 0 ≤ (2 * η * y - x) ^ 2 / (4 * η) := by positivity
  linarith

/-- Integration of the estimate for one first vector. -/
theorem averaged_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b Q J : Ω → ℝ} {K ε c₀ : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (ia : Integrable a μ)
    (ib : Integrable b μ) (iQ : Integrable Q μ) (iJ : Integrable J μ)
    (h : ∀ ω, a ω + 3 / 4 * b ω ≤ J ω + 1 / (4 * K) * (Q ω + ε) + c₀) (hJ : ∫ ω, J ω ∂μ ≤ 0)
    (hQ : ∫ ω, Q ω ∂μ ≤ K * ∫ ω, b ω ∂μ + ε) (hb : 0 ≤ ∫ ω, b ω ∂μ) :
    ∫ ω, a ω ∂μ ≤ ε + c₀ := by
  have i1 : Integrable (fun ω => 1 / (4 * K) * (Q ω + ε)) μ :=
    (iQ.add (integrable_const ε)).const_mul _
  have i2 : Integrable (fun ω => J ω + 1 / (4 * K) * (Q ω + ε)) μ := iJ.add i1
  have i3 : Integrable (fun ω => 3 / 4 * b ω) μ := ib.const_mul _
  have h1 := integral_mono (ia.add i3) (i2.add (integrable_const c₀)) h
  rw [integral_add' ia i3, integral_const_mul, integral_add' i2 (integrable_const c₀),
    integral_add iJ i1, integral_const_mul, integral_add iQ (integrable_const ε)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  set B := ∫ ω, b ω ∂μ
  have h3 : 1 / (4 * K) * (∫ ω, Q ω ∂μ + ε) ≤ 1 / 4 * B + ε := by
    calc _ ≤ 1 / (4 * K) * (K * B + ε + ε) := by gcongr
      _ = 1 / 4 * B + ε * (1 / (2 * K)) := by field_simp; ring
      _ ≤ _ := by
          have : 1 / (2 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith
  linarith

theorem constant_le {L d : ℝ} (hL : 3 ≤ L) (hd : 5900 ≤ d) :
    5 / d ^ 10 + (94 ^ 2 * 4 * L ^ 2 / (d - 2) ^ 2 +
      94 ^ 2 * 8 * (6 * Real.exp 31) * L ^ 4 / (d - 2) ^ 2 + 320000000 * L ^ 4 / (d - 2) ^ 2) ≤
      10 ^ 10 * Real.exp 31 * L ^ 4 / d ^ 2 := by
  have hexp : 1 ≤ Real.exp 31 := Real.one_le_exp (by norm_num)
  have hL2 : 9 ≤ L ^ 2 := by nlinarith
  have hLL : L ^ 2 ≤ L ^ 4 := by nlinarith
  have e1 : L ^ 4 ≤ Real.exp 31 * L ^ 4 := le_mul_of_one_le_left (by positivity) hexp
  have hm : 0 < d - 2 := by linarith
  have hm2 : 1 / (d - 2) ^ 2 ≤ 2 / d ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd10 : 5 / d ^ 10 ≤ 5 * (1 / d ^ 2) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  set X := Real.exp 31 * L ^ 4
  refine (add_le_add hd10 le_rfl).trans ?_
  calc _ = 5 * (1 / d ^ 2) + (94 ^ 2 * 4 * L ^ 2 + 94 ^ 2 * 48 * X + 320000000 * L ^ 4) *
        (1 / (d - 2) ^ 2) := by simp only [X]; ring
    _ ≤ (5 * X) * (1 / d ^ 2) + ((94 ^ 2 * 4 + 94 ^ 2 * 48 + 320000000) * X) * (2 / d ^ 2) := by
        gcongr <;> linarith
    _ = (5 + 2 * (94 ^ 2 * 4 + 94 ^ 2 * 48 + 320000000)) * (X / d ^ 2) := by ring
    _ ≤ 10 ^ 10 * (X / d ^ 2) := by gcongr; norm_num
    _ = _ := by simp only [X]; ring

/-- A function of the first vector that bounds the squared norm of the component of degree two and
whose mean is controlled by the mean square of `mean A`. -/
theorem exists_majorant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (hE : finrank ℝ E = d) (hL : 3 ≤ Real.log d) (hd : 1442 * Real.log d ^ 4 ≤ (d : ℝ) - 2)
    [Nontrivial (Hyp E)] {A : Set E} (hA : MeasurableSet A) :
    ∃ Q : O E → ℝ, Integrable Q (haar E) ∧
      (∀ g, ‖D 2 (bdd_gf hA g).toL‖ ^ 2 ≤ 2 * Real.log d ^ 2 * (Q g + 5 / (d : ℝ) ^ 10)) ∧
      ∫ g, Q g ∂haar E ≤ 6 * Real.exp 31 * ∫ g, mean A g ^ 2 ∂haar E + 5 / (d : ℝ) ^ 10 := by
  set L := Real.log d with hLdef
  have hL0 : 0 < L := by linarith
  have hd1 : (2 : ℝ) < d := by nlinarith [show 0 < L ^ 4 by positivity]
  have hd2 : 2 < d := by exact_mod_cast hd1
  have hF : finrank ℝ (Hyp E) = d - 1 := by
    have := finrank_perp (norm_pole E)
    lia
  have hdF : 2 ≤ finrank ℝ (Hyp E) := by lia
  have hdE : 2 ≤ finrank ℝ E := by lia
  have hm : finrank ℝ (Hyp E) - 1 = d - 2 := by lia
  have hcast : ((d - 2 : ℕ) : ℝ) = d - 2 := by push_cast [show 2 ≤ d by lia]; ring
  have hcast1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by push_cast [show 1 ≤ d by lia]; ring
  set r := 1 / L with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL
  have hrabs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbabs : |(1 + r) / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  set ε := 5 / (d : ℝ) ^ 10 with hε
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨q1, q2⟩ := qev_small_inner hL hd hcast.ge
  obtain ⟨hQi, hQ⟩ := integral_inner_sop hdF hA hrabs
  refine ⟨fun g => ⟪(bdd_gf hA g).toL, sop r (bdd_gf hA g).toL⟫, hQi, fun g => ?_, ?_⟩
  · have h1 := norm_D_two_sq_le (q := r ^ 2 / 2) hdF hrabs hε0 (by rw [hm]; exact q1)
      (by rw [hm]; exact q2) (bdd_gf hA g).toL
    have h2 := norm_toL_le (bdd_gf hA g) fun v => abs_score_le _
    have h3 := h1.trans (add_le_add le_rfl (mul_le_of_le_one_right hε0 h2))
    calc _ = 2 * L ^ 2 * (r ^ 2 / 2 * ‖D 2 (bdd_gf hA g).toL‖ ^ 2) := by
          rw [hr]; field_simp
      _ ≤ _ := by gcongr
  · rw [integral_mean_sq hdE hA]
    refine hQ.le.trans
      ((inner_sop_le hdE hbabs abs_sqrt_two_inv (K := 6 * Real.exp 31) (ε := ε) ?_ _).trans ?_)
    · rw [hE]
      exact qev_compare hL hd (by rw [hcast1]; linarith)
    · exact add_le_add le_rfl (mul_le_of_le_one_right hε0
        (norm_toL_le (bdd_score hA) fun x => abs_score_le _))

/-- The mean over the first vector of the squared norm of the component of degree two. The mean is
written as a lower Lebesgue integral. -/
theorem lintegral_D_two_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (hE : finrank ℝ E = d) (hL : 3 ≤ Real.log d) (hd : 1442 * Real.log d ^ 4 ≤ (d : ℝ) - 2)
    [Nontrivial (Hyp E)] {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ g, ENNReal.ofReal (‖D 2 (bdd_gf hA g).toL‖ ^ 2) ∂haar E ≤
      ENNReal.ofReal (20 * Real.exp 31 * Real.log d ^ 2 *
        (∫ g, mean A g ^ 2 / supp A g ∂haar E + 1 / (d : ℝ) ^ 10)) := by
  obtain ⟨Q, hQi, hG, hQ⟩ := exists_majorant hE hL hd hA
  have iQ : Integrable (fun g => 2 * Real.log d ^ 2 * (Q g + 5 / (d : ℝ) ^ 10)) (haar E) :=
    (hQi.add (integrable_const _)).const_mul _
  refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hG g)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal iQ
    (ae_of_all _ fun g => (sq_nonneg _).trans (hG g))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_add hQi (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have h1 := integral_mono (integrable_mean_sq hA).1 (integrable_mean_sq hA).2
    fun g => (mean_sq_le hA g).1
  have h2 : 0 ≤ ∫ g, mean A g ^ 2 / supp A g ∂haar E :=
    integral_nonneg fun g => (sq_nonneg _).trans (mean_sq_le hA g).1
  set B := ∫ g, mean A g ^ 2 / supp A g ∂haar E
  have h3 : 1 ≤ Real.exp 31 := Real.one_le_exp (by norm_num)
  have h4 : 0 ≤ 1 / (d : ℝ) ^ 10 := by positivity
  calc _ ≤ 2 * Real.log d ^ 2 *
        (6 * Real.exp 31 * B + 5 / (d : ℝ) ^ 10 + 5 / (d : ℝ) ^ 10) := by
        gcongr
        exact hQ.trans (by gcongr)
    _ = Real.log d ^ 2 * (12 * (Real.exp 31 * B) + 20 * (1 * (1 / (d : ℝ) ^ 10))) := by ring
    _ ≤ Real.log d ^ 2 * (20 * (Real.exp 31 * B) + 20 * (Real.exp 31 * (1 / (d : ℝ) ^ 10))) := by
        gcongr
        norm_num
    _ = _ := by ring

/-- The bound for the mean score with an explicit constant, in large dimensions. -/
theorem integral_score_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (hE : finrank ℝ E = d) (hL : 3 ≤ Real.log d) (hd : 1442 * Real.log d ^ 4 ≤ (d : ℝ) - 2)
    {A : Set E} (hA : Free A) :
    ∫ x, score A x ∂sph E ≤ 10 ^ 10 * Real.exp 31 * Real.log d ^ 4 / d ^ 2 := by
  set L := Real.log d with hLdef
  have hL0 : 0 < L := by linarith
  have hL2 : 9 ≤ L ^ 2 := by nlinarith
  have hL4 : 81 ≤ L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 9)]
  have hd1 : (5900 : ℝ) ≤ d := by linarith
  have hd2 : 5900 ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  have hF : finrank ℝ (Hyp E) = d - 1 := by
    have := finrank_perp (norm_pole E)
    lia
  have hdF : 2 ≤ finrank ℝ (Hyp E) := by lia
  have hdE : 2 ≤ finrank ℝ E := by lia
  have : Nontrivial (Hyp E) := nontrivial_of_finrank_pos (R := ℝ) (by lia)
  have hm : finrank ℝ (Hyp E) - 1 = d - 2 := by lia
  have hcast : ((d - 2 : ℕ) : ℝ) = d - 2 := by push_cast [show 2 ≤ d by lia]; ring
  set ε := 5 / (d : ℝ) ^ 10 with hε
  have hε0 : 0 ≤ ε := by positivity
  set K := 6 * Real.exp 31 with hK
  have hK1 : 6 ≤ K := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 31 by norm_num)
    linarith
  set m : ℝ := ((d - 2 : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hcast]; linarith
  obtain ⟨Q, hQi, hG, hQ2⟩ := exists_majorant hE hL hd hA.meas
  -- the inequality for one first vector
  let J : O E → ℝ := fun g => ∫ v, (|gf A g v| + gf A g v) * ratio (gf A g) v ∂sph (Hyp E)
  have hs0 (g : O E) : 0 ≤ supp A g := integral_nonneg fun v => abs_nonneg _
  have hs1 (g : O E) : supp A g ≤ 1 := supp_le hA.meas g
  have hpt (g : O E) : mean A g + 3 / 4 * (mean A g ^ 2 / supp A g) ≤
      J g + 1 / (4 * K) * (Q g + ε) + (94 ^ 2 * 4 * L ^ 2 / m ^ 2 +
        94 ^ 2 * 8 * K * L ^ 4 / m ^ 2 + 320000000 * L ^ 4 / m ^ 2) := by
    have h1 := weighted_lower hdF (bdd_gf hA.meas g) (bdd_abs_gf hA.meas g)
    have h2 := normalization_error hdF (bdd_gf hA.meas g) (fun v => abs_score_le _)
      (fun v => score_mul_self _) (show 1 ≤ L by linarith) hm (by
        rw [hLdef, Real.exp_log hd0]; linarith)
    change mean A g + mean A g ^ 2 / supp A g - 2 * _ ≤ J g at h1
    change _ ≤ 94 * L / m * (‖D 2 (bdd_gf hA.meas g).toL‖ + |mean A g| / √(supp A g)) +
      160000000 * L ^ 4 / m ^ 2 at h2
    set G := ‖D 2 (bdd_gf hA.meas g).toL‖ with hGdef
    have h3 : (|mean A g| / √(supp A g)) ^ 2 = mean A g ^ 2 / supp A g := by
      rw [div_pow, sq_abs, Real.sq_sqrt (hs0 g)]
    have y1 := young (η := 1 / 4) (x := 2 * (94 * L / m)) (y := |mean A g| / √(supp A g))
      (by norm_num)
    have y2 := young (η := 1 / (8 * K * L ^ 2)) (x := 2 * (94 * L / m)) (y := G) (by positivity)
    rw [h3] at y1
    have e1 : (2 * (94 * L / m)) ^ 2 / (4 * (1 / 4)) = 94 ^ 2 * 4 * L ^ 2 / m ^ 2 := by
      field_simp; ring
    have e2 : (2 * (94 * L / m)) ^ 2 / (4 * (1 / (8 * K * L ^ 2))) =
        94 ^ 2 * 8 * K * L ^ 4 / m ^ 2 := by field_simp; ring
    have e3 : 1 / (8 * K * L ^ 2) * G ^ 2 ≤ 1 / (4 * K) * (Q g + ε) := by
      calc _ ≤ 1 / (8 * K * L ^ 2) * (2 * L ^ 2 * (Q g + ε)) := by gcongr; exact hG g
        _ = _ := by field_simp; ring
    have e4 : 2 * (160000000 * L ^ 4 / m ^ 2) = 320000000 * L ^ 4 / m ^ 2 := by ring
    rw [e1] at y1
    rw [e2] at y2
    linarith
  -- averaging over the first vector
  have ia := integrable_mean hA.meas
  have hB1 := mean_sq_le hA.meas
  obtain ⟨ia2, iB⟩ := integrable_mean_sq hA.meas
  have iJ : Integrable J (haar E) := integrable_weighted hA.meas
  have hJ : ∫ g, J g ∂haar E ≤ 0 := integral_ratio_nonpos hA
  have hBi := integral_mono ia2 iB fun g => (hB1 g).1
  have h4 := averaged_le (by linarith) hε0 ia iB hQi iJ hpt hJ
    (hQ2.trans (add_le_add (mul_le_mul_of_nonneg_left hBi (by linarith)) le_rfl))
    (integral_nonneg fun g => (sq_nonneg _).trans (hB1 g).1)
  rw [integral_mean hA.meas] at h4
  refine h4.trans ?_
  rw [hcast]
  exact constant_le hL hd1

/-- The bound for the density in large dimensions. -/
theorem maxDensity_le_of_large {d : ℕ} (hL : 3 ≤ Real.log d)
    (hd : 1442 * Real.log d ^ 4 ≤ (d : ℝ) - 2) :
    maxDensity d ≤ 1 / 2 + 10 ^ 10 * Real.exp 31 * Real.log d ^ 4 / d ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by nlinarith [show 0 ≤ Real.log d ^ 4 by positivity]
  have hd2 : 1 ≤ d := by exact_mod_cast hd1
  have := nontrivial_eu hd2
  refine maxDensity_le hd2 fun A hA => ?_
  have h1 := integral_score_le (E := Eu d) finrank_euclideanSpace_fin hL hd hA
  rw [integral_score hA.meas] at h1
  have h2 : 0 ≤ 10 ^ 10 * Real.exp 31 * Real.log d ^ 4 / (d : ℝ) ^ 2 := by positivity
  linarith

end BukhZeroSumSphere
