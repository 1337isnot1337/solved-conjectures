import Conjectures.BukhZeroSumSphere.Quad
import Conjectures.BukhZeroSumSphere.Scalars

/-!
# The normalization error

For a function `g` with values in `{-1, 0, 1}` on a sphere, the quotient of the averages of `g` and
`|g|` over the perpendicular spheres is compared with the quotient of their means. The error is
controlled by the component of `g` of degree two.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

theorem qev_zero_inner_le {m : ℕ} (hm : 0 < m) (j : ℕ) : |qev m 0 (j + 3)| ≤ 3 / (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrec (i : ℕ) : qev m 0 (i + 2) = -((i + 1) / (i + m)) * qev m 0 i := by
    rw [qev_succ_succ hm]; ring
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 =>
      rw [zero_add, show 3 = 1 + 2 by rfl, hrec, qev_one, mul_zero, abs_zero]; positivity
    | 1 =>
      rw [show 1 + 3 = 2 + 2 by rfl, hrec, qev_two hm, abs_mul, abs_neg,
        abs_of_nonneg (by positivity)]
      have h1 : |(0 : ℝ) ^ 2 - (1 - 0 ^ 2) / (m : ℝ)| = 1 / (m : ℝ) := by
        rw [show (0 : ℝ) ^ 2 - (1 - 0 ^ 2) / m = -(1 / m) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [h1]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    | j + 2 =>
      rw [show j + 2 + 3 = j + 3 + 2 by ring, hrec, abs_mul, abs_neg,
        abs_of_nonneg (by positivity)]
      have h2 : (((j + 3 : ℕ) : ℝ) + 1) / ((j + 3 : ℕ) + m) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (ih j (by lia))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem D_D (i j : ℕ) (f : L2 E) : D j (D i f) = if j = i then D i f else 0 := by
  have hm {k : ℕ} {x : L2 E} (hx : x ∈ V E k) : (V E k).starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  have ho {k : ℕ} (hk : k ≤ i) : (V E k).starProjection (D i f) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (V E k).zero_mem (by
      rw [sub_zero, Submodule.mem_orthogonal]
      exact fun u hu => inner_D (V_mono hk hu) f)
  split_ifs with h
  · subst h
    rw [D, hm (D_mem j f), ho le_rfl, sub_zero]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [D, ho (by lia), ho h.le, sub_zero]
    · rw [D, hm (V_mono (by lia) (D_mem i f)), hm (V_mono (by lia) (D_mem i f)), sub_self]

theorem D_add (j : ℕ) (f g : L2 E) : D j (f + g) = D j f + D j g := by
  simp only [D, map_add]; abel

theorem D_smul (j : ℕ) (c : ℝ) (f : L2 E) : D j (c • f) = c • D j f := by
  simp only [D, map_smul, smul_sub]

/-- The part of the perpendicular average beyond degree two. -/
def resid (f : L2 E) : L2 E := sop 0 f + (-1 : ℝ) • D 0 f + (1 / (finrank ℝ E - 1 : ℕ) : ℝ) • D 2 f

theorem norm_resid_le (hd : 2 ≤ finrank ℝ E) (f : L2 E) :
    ‖resid f‖ ≤ 3 / ((finrank ℝ E - 1 : ℕ) : ℝ) ^ 2 * ‖f‖ := by
  set m := finrank ℝ E - 1 with hm
  have hm0 : 0 < m := by lia
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
  have h1 (j : ℕ) : ‖D j (resid f)‖ ≤ 3 / (m : ℝ) ^ 2 * ‖D j f‖ := by
    have h2 : D j (resid f) = qev m 0 j • D j f + (-1 : ℝ) • (if j = 0 then D 0 f else 0) +
        (1 / m : ℝ) • (if j = 2 then D 2 f else 0) := by
      rw [resid, D_add, D_add, D_smul, D_smul, D_D, D_D, D_sop hd (by simp)]
    match j with
    | 0 =>
      rw [h2, qev_zero]
      simp only [ite_true, one_smul, neg_smul, OfNat.zero_ne_ofNat, ite_false, smul_zero, add_zero,
        add_neg_cancel, norm_zero]
      positivity
    | 1 =>
      rw [h2, qev_one]; simp only [one_ne_zero, ite_false, OfNat.one_ne_ofNat, zero_smul, smul_zero,
        add_zero, norm_zero]
      positivity
    | 2 =>
      rw [h2, qev_two hm0]
      have : ((0 : ℝ) ^ 2 - (1 - 0 ^ 2) / m) = -(1 / m) := by ring
      rw [this]
      simp only [OfNat.ofNat_ne_zero, ite_false, smul_zero, add_zero, ite_true, neg_smul,
        neg_add_cancel, norm_zero]
      positivity
    | j + 3 =>
      rw [h2]
      have e1 : j + 3 ≠ 0 := by lia
      have e2 : j + 3 ≠ 2 := by lia
      simp only [e1, e2, ite_false, smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (qev_zero_inner_le hm0 j) (norm_nonneg _)
  have h3 : ‖resid f‖ ^ 2 ≤ (3 / (m : ℝ) ^ 2 * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine le_of_tendsto_of_tendsto' (tendsto_sum_sq (resid f))
      ((tendsto_sum_sq f).const_mul _) fun N => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h3

theorem D_two_mem (f : L2 E) : D 2 f ∈ V E 3 := D_mem 2 f

omit [BorelSpace E] in
theorem integrable_sq (Q : L2 E) : Integrable (fun x => Q x ^ 2) (sph E) :=
  (Lp.memLp Q).integrable_sq

omit [BorelSpace E] in
theorem integral_sq (Q : L2 E) : ∫ x, Q x ^ 2 ∂sph E = ‖Q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [inner_real]; ring

theorem integrable_abs (Q : L2 E) : Integrable (fun x => |Q x|) (sph E) :=
  ((Lp.memLp Q).integrable (by norm_num)).abs

theorem Bdd.integrable_mul {f u : E → ℝ} (hf : Bdd f) (hu : Integrable u (sph E)) :
    Integrable (fun x => f x * u x) (sph E) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hu.bdd_mul hm.aestronglyMeasurable (ae_norm.mono fun x hx => hC x hx)

section Weighted

variable {f : E → ℝ} (hf : Bdd f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {L : ℝ} (hL : 1 ≤ L)
  (hs : Real.exp (-(3 * L)) ≤ ∫ x, f x ∂sph E)
include hf hf0 hf1 hL hs

/-- The weighted mean square of an element of degree two, for a weight whose mean is not too small. -/
theorem weighted_sq (u : L2 E) : ∫ x, f x * D 2 u x ^ 2 ∂sph E ≤
    2200 * L ^ 2 * (∫ x, f x ∂sph E) * ‖D 2 u‖ ^ 2 := by
  set Q := D 2 u with hQ
  set s := ∫ x, f x ∂sph E with hsdef
  obtain ⟨h1, h2⟩ := integral_exp_degree_two (D_two_mem u) (fun v hv => inner_D hv u)
  rw [← hQ] at h1 h2
  by_cases h0 : ‖Q‖ = 0
  · have h3 : ∫ x, f x * Q x ^ 2 ∂sph E = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (sph E)] with x hx
      rw [norm_eq_zero.mp h0, hx]; simp
    rw [h3, h0]; simp
  have hQ0 : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have key (t : ℝ) (ht : 0 ≤ t) : t ^ 2 ≤ 64 * L ^ 2 + 8 * Real.exp (-(3 * L)) * Real.exp t := by
    rcases le_or_gt t (8 * L) with h | h
    · have := pow_le_pow_left₀ ht h 2
      have h3 : 0 ≤ 8 * Real.exp (-(3 * L)) * Real.exp t := by positivity
      nlinarith
    · have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 2 by positivity)
      have h4 : Real.exp (t / 2) ≤ Real.exp (-(3 * L)) * Real.exp t := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith
      nlinarith [sq_nonneg L]
  have h3 (x : E) : f x * Q x ^ 2 ≤ 25 * ‖Q‖ ^ 2 * (64 * L ^ 2 * f x +
      8 * Real.exp (-(3 * L)) * Real.exp (|Q x| / (5 * ‖Q‖))) := by
    have h4 := key (|Q x| / (5 * ‖Q‖)) (by positivity)
    have h5 : Q x ^ 2 = 25 * ‖Q‖ ^ 2 * (|Q x| / (5 * ‖Q‖)) ^ 2 := by
      rw [div_pow, sq_abs]; field_simp; norm_num
    rw [h5]
    have h6 : f x * (|Q x| / (5 * ‖Q‖)) ^ 2 ≤ 64 * L ^ 2 * f x +
        8 * Real.exp (-(3 * L)) * Real.exp (|Q x| / (5 * ‖Q‖)) := by
      have h7 := mul_le_mul_of_nonneg_left h4 (hf0 x)
      have h8 : f x * (8 * Real.exp (-(3 * L)) * Real.exp (|Q x| / (5 * ‖Q‖))) ≤
          8 * Real.exp (-(3 * L)) * Real.exp (|Q x| / (5 * ‖Q‖)) :=
        mul_le_of_le_one_left (by positivity) (hf1 x)
      linarith
    calc _ = 25 * ‖Q‖ ^ 2 * (f x * (|Q x| / (5 * ‖Q‖)) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h9 : ∫ x, f x * Q x ^ 2 ∂sph E ≤ 25 * ‖Q‖ ^ 2 * (64 * L ^ 2 * s +
      8 * Real.exp (-(3 * L)) * 3) := by
    refine (integral_mono (hf.integrable_mul (integrable_sq Q))
      (((hf.integrable.const_mul _).add (h1.const_mul _)).const_mul _) h3).trans ?_
    rw [integral_const_mul, integral_add' (hf.integrable.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul]
    gcongr
  refine h9.trans ?_
  have hs0 : 0 ≤ s := (Real.exp_pos _).le.trans hs
  have h10 : 64 * L ^ 2 * s + 8 * Real.exp (-(3 * L)) * 3 ≤ 88 * L ^ 2 * s := by
    nlinarith [mul_nonneg hs0 (show 0 ≤ L ^ 2 - 1 by nlinarith)]
  calc _ ≤ 25 * ‖Q‖ ^ 2 * (88 * L ^ 2 * s) := by gcongr
    _ = _ := by ring

/-- The weighted mean of the absolute value of an element of degree two. -/
theorem weighted_abs (u : L2 E) : ∫ x, f x * |D 2 u x| ∂sph E ≤
    47 * L * (∫ x, f x ∂sph E) * ‖D 2 u‖ := by
  have h1 := weighted_sq hf hf0 hf1 hL hs u
  set Q := D 2 u with hQ
  set s := ∫ x, f x ∂sph E with hsdef
  by_cases h0 : ‖Q‖ = 0
  · have h3 : ∫ x, f x * |Q x| ∂sph E = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (sph E)] with x hx
      rw [norm_eq_zero.mp h0, hx]; simp
    rw [h3, h0]; simp
  have hQ0 : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hs0 : 0 ≤ s := (Real.exp_pos _).le.trans hs
  set l := 47 * L * ‖Q‖ with hl
  have hl0 : 0 < l := by positivity
  have h2 (x : E) : f x * |Q x| ≤ 1 / (2 * l) * (f x * Q x ^ 2) + l / 2 * f x := by
    have h3 : |Q x| ≤ 1 / (2 * l) * Q x ^ 2 + l / 2 := by
      rw [← sq_abs (Q x)]
      have : 1 / (2 * l) * |Q x| ^ 2 + l / 2 - |Q x| = 1 / (2 * l) * (|Q x| - l) ^ 2 := by
        field_simp; ring
      nlinarith [show 0 ≤ 1 / (2 * l) * (|Q x| - l) ^ 2 by positivity]
    calc _ ≤ f x * (1 / (2 * l) * Q x ^ 2 + l / 2) := mul_le_mul_of_nonneg_left h3 (hf0 x)
      _ = _ := by ring
  have h4 := integral_mono (hf.integrable_mul (integrable_abs Q))
    (((hf.integrable_mul (integrable_sq Q)).const_mul (1 / (2 * l))).add
      (hf.integrable.const_mul (l / 2))) h2
  rw [integral_add' ((hf.integrable_mul (integrable_sq Q)).const_mul _)
      (hf.integrable.const_mul _), integral_const_mul, integral_const_mul, ← hsdef] at h4
  refine h4.trans ?_
  have h5 : 1 / (2 * l) * ∫ x, f x * Q x ^ 2 ∂sph E ≤ l / 2 * s := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    refine h1.trans ?_
    rw [hl]
    nlinarith [show 0 ≤ L ^ 2 * s * ‖Q‖ ^ 2 by positivity]
  calc _ ≤ l / 2 * s + l / 2 * s := by linarith
    _ = _ := by rw [hl]; ring

/-- The component of degree two of a function with values in `[0, 1]` is controlled by its mean. -/
theorem norm_D_two_le :
    ‖D 2 hf.toL‖ ≤ 47 * L * ∫ x, f x ∂sph E := by
  have h1 := weighted_abs hf hf0 hf1 hL hs hf.toL
  set Q := D 2 hf.toL with hQ
  set s := ∫ x, f x ∂sph E with hsdef
  have h2 : ‖Q‖ ^ 2 = ⟪hf.toL, Q⟫ := by
    have h3 : ⟪hf.toL - D 2 hf.toL, D 2 hf.toL⟫ = 0 := by
      have h4 := tendsto_sum_D (hf.toL - D 2 hf.toL) (D 2 hf.toL)
      have h5 : ∀ j, ⟪D j (hf.toL - D 2 hf.toL), D j (D 2 hf.toL)⟫ = 0 := fun j => by
        rw [show hf.toL - D 2 hf.toL = hf.toL + (-1 : ℝ) • D 2 hf.toL by module, D_add, D_smul,
          D_D]
        split_ifs with h
        · subst h; simp
        · simp
      simp only [h5, Finset.sum_const_zero] at h4
      exact tendsto_nhds_unique h4 tendsto_const_nhds
    rw [inner_sub_left, sub_eq_zero] at h3
    rw [hQ, h3, real_inner_self_eq_norm_sq]
  have h6 : ⟪hf.toL, Q⟫ ≤ ∫ x, f x * |Q x| ∂sph E := by
    rw [L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (hf.integrable_mul (integrable_abs Q)) ?_
    filter_upwards [hf.coe_toL] with x hx
    rw [hx, inner_real]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hf0 x)
  have h7 : ‖Q‖ * ‖Q‖ ≤ 47 * L * s * ‖Q‖ := by rw [← sq, h2]; exact h6.trans h1
  rcases eq_or_lt_of_le (norm_nonneg Q) with h | h
  · rw [← h]; exact mul_nonneg (by positivity) ((Real.exp_pos _).le.trans hs)
  · exact le_of_mul_le_mul_right h7 h

end Weighted

/-- The quotient of the perpendicular averages of `g` and `|g|`. -/
def ratio (g : E → ℝ) (x : E) : ℝ := avg 0 g x / avg 0 (fun y => |g y|) x

omit [BorelSpace E] in
theorem abs_ratio_le (g : E → ℝ) (x : E) : |ratio g x| ≤ 1 := by
  rw [ratio, abs_div]
  have h1 : 0 ≤ avg 0 (fun y => |g y|) x := integral_nonneg fun z => abs_nonneg _
  rw [abs_of_nonneg h1]
  exact div_le_one_of_le₀ (abs_integral_le_integral_abs) h1

theorem Bdd.ratio (hd : 2 ≤ finrank ℝ E) {g : E → ℝ} (hg : Bdd g) (hg' : Bdd fun y => |g y|) :
    Bdd (ratio g) :=
  ⟨(hg.avg hd (by simp)).1.div (hg'.avg hd (by simp)).1, 1, fun x _ => abs_ratio_le g x⟩

theorem ratio_pointwise {H W a s P J G J' m : ℝ} (hs : 0 < s) (hm : 0 < m) (hHW : |H / W| ≤ 1)
    (has : |a / s| ≤ 1) (hH : H = J' + a - 1 / m * G) (hW : W = J + s - 1 / m * P) :
    |H / W - a / s| ≤ 2 / (m * s) * |G| + 2 / s * |J'| + 2 * |a| / (m * s ^ 2) * |P| +
      2 * |a| / s ^ 2 * |J| + 32 / (m ^ 2 * s ^ 2) * P ^ 2 + 8 / s * |J| := by
  have n1 : 0 ≤ 2 / (m * s) * |G| := by positivity
  have n2 : 0 ≤ 2 / s * |J'| := by positivity
  have n3 : 0 ≤ 2 * |a| / (m * s ^ 2) * |P| := by positivity
  have n4 : 0 ≤ 2 * |a| / s ^ 2 * |J| := by positivity
  have n5 : 0 ≤ 32 / (m ^ 2 * s ^ 2) * P ^ 2 := by positivity
  have n6 : 0 ≤ 8 / s * |J| := by positivity
  have h2 : |H / W - a / s| ≤ 2 := (abs_sub _ _).trans (by linarith)
  rcases lt_or_ge (s / 4) (|P| / m) with h | hP
  · have h3 : 2 ≤ 32 / (m ^ 2 * s ^ 2) * P ^ 2 := by
      rw [lt_div_iff₀ hm] at h
      have h4 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
      rw [sq_abs] at h4
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases lt_or_ge (s / 4) |J| with h | hJ
  · have h3 : 2 ≤ 8 / s * |J| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
    linarith
  have hΔ : |s - W| ≤ |P| / m + |J| := by
    rw [hW, show s - (J + s - 1 / m * P) = P / m + -J by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_of_pos hm]
  have hW2 : s / 2 ≤ W := by linarith [(abs_le.mp hΔ).2]
  have hW0 : 0 < W := by linarith
  have hδ : |H - a| ≤ |G| / m + |J'| := by
    rw [hH, show J' + a - 1 / m * G - a = -(G / m) + J' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_of_pos hm]
  have h5 : H / W - a / s = (H - a) / W + a * (s - W) / (W * s) := by field_simp; ring
  have h6 : |H / W - a / s| ≤ 2 / s * |H - a| + 2 / s ^ 2 * (|a| * |s - W|) := by
    rw [h5]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hW0, div_mul_eq_mul_div, div_le_div_iff₀ hW0 hs]
      nlinarith [abs_nonneg (H - a)]
    · rw [abs_div, abs_mul, abs_of_pos (mul_pos hW0 hs), div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ |a| * |s - W| * s := by positivity
      nlinarith
  have h7 : 2 / s * |H - a| ≤ 2 / (m * s) * |G| + 2 / s * |J'| := by
    calc _ ≤ 2 / s * (|G| / m + |J'|) := by gcongr
      _ = _ := by field_simp
  have h8 : 2 / s ^ 2 * (|a| * |s - W|) ≤ 2 * |a| / (m * s ^ 2) * |P| + 2 * |a| / s ^ 2 * |J| := by
    calc _ ≤ 2 / s ^ 2 * (|a| * (|P| / m + |J|)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- The error made on replacing the quotient of the averages by the quotient of the means. -/
theorem normalization_error (hd : 2 ≤ finrank ℝ E) {g : E → ℝ} (hg : Bdd g)
    (hg1 : ∀ x, |g x| ≤ 1) (hg2 : ∀ x, g x * g x = |g x|) {L : ℝ} (hL : 1 ≤ L) {m : ℕ}
    (hm : finrank ℝ E - 1 = m) (hmL : (m : ℝ) ≤ Real.exp L) :
    ∫ x, |g x| * |ratio g x - (∫ y, g y ∂sph E) / ∫ y, |g y| ∂sph E| ∂sph E ≤
      94 * L / m * (‖D 2 hg.toL‖ + |∫ y, g y ∂sph E| / √(∫ y, |g y| ∂sph E)) +
        160000000 * L ^ 4 / (m : ℝ) ^ 2 := by
  have hf : Bdd fun x => |g x| := ⟨continuous_abs.measurable.comp hg.1, 1, fun x _ => by
    rw [abs_abs]; exact hg1 x⟩
  have hf0 (x : E) : 0 ≤ |g x| := abs_nonneg _
  have hf2 (x : E) : |g x| * |g x| = |g x| := by rw [← abs_mul, hg2, abs_abs]
  set a := ∫ y, g y ∂sph E with ha
  set s := ∫ y, |g y| ∂sph E with hs
  have hs0 : 0 ≤ s := integral_nonneg hf0
  have hs1 : s ≤ 1 := by
    have := integral_mono hf.integrable (integrable_const (1 : ℝ)) hg1
    simpa using this
  have has : |a| ≤ s := abs_integral_le_integral_abs
  have has' : |a / s| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hs0]; exact div_le_one_of_le₀ has hs0
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by lia
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by lia
    exact_mod_cast this
  have hR := hg.ratio hd hf
  have hE : Bdd fun x => |ratio g x - a / s| :=
    ⟨continuous_abs.measurable.comp (hR.1.sub_const _), 2, fun x _ => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (by linarith [abs_ratio_le g x])⟩
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hfirst : 0 ≤ 94 * L / m * (‖D 2 hg.toL‖ + |a| / √s) := by positivity
  rcases lt_or_ge s (Real.exp (-(3 * L))) with hsmall | hbig
  · -- a very small support
    have h1 : ∫ x, |g x| * |ratio g x - a / s| ∂sph E ≤ 2 * s := by
      rw [hs, ← integral_const_mul]
      refine integral_mono (hf.integrable_mul hE.integrable) (hf.integrable.const_mul _) fun x => ?_
      have : |ratio g x - a / s| ≤ 2 := (abs_sub _ _).trans (by linarith [abs_ratio_le g x])
      nlinarith [hf0 x]
    have h2 : Real.exp (-(3 * L)) ≤ 1 / (m : ℝ) ^ 2 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (m : ℝ) ^ 2 ≤ Real.exp L ^ 2 := by gcongr
        _ = Real.exp (2 * L) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := by rw [Real.exp_le_exp]; linarith
    have h3 : 2 * (1 / (m : ℝ) ^ 2) ≤ 160000000 * L ^ 4 / (m : ℝ) ^ 2 := by
      rw [mul_one_div]; gcongr; linarith
    linarith
  have hspos : 0 < s := (Real.exp_pos _).trans_le hbig
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs0
  have hsq0 : 0 < √s := Real.sqrt_pos.mpr hspos
  -- the averages in terms of components
  have hrep {u : E → ℝ} (hu : Bdd u) : ∀ᵐ x ∂sph E, avg 0 u x =
      resid hu.toL x + ∫ y, u y ∂sph E - 1 / m * D 2 hu.toL x := by
    have h1 : (hu.avg hd (t := 0) (by simp)).toL =
        resid hu.toL + (∫ y, u y ∂sph E) • one E - (1 / m : ℝ) • D 2 hu.toL := by
      rw [← hu.sop hd (by simp), resid, D_zero, integral_congr_ae hu.coe_toL, hm]
      module
    have h2 := (hu.avg hd (t := 0) (by simp)).coe_toL
    rw [h1] at h2
    filter_upwards [h2, Lp.coeFn_sub (resid hu.toL + (∫ y, u y ∂sph E) • one E)
      ((1 / m : ℝ) • D 2 hu.toL), Lp.coeFn_add (resid hu.toL) ((∫ y, u y ∂sph E) • one E),
      Lp.coeFn_smul (∫ y, u y ∂sph E) (one E), Lp.coeFn_smul (1 / m : ℝ) (D 2 hu.toL),
      coe_one (E := E)] with x e1 e2 e3 e4 e5 e6
    rw [← e1, e2, Pi.sub_apply, e3, Pi.add_apply, e4, e5, Pi.smul_apply, Pi.smul_apply, e6]
    simp
  set G := D 2 hg.toL with hG
  set P := D 2 hf.toL with hP
  set J' := resid hg.toL with hJ'
  set J := resid hf.toL with hJ
  have hnf : ‖hf.toL‖ ^ 2 = s := by
    rw [← real_inner_self_eq_norm_sq, hf.inner hf]; simp only [hf2, hs]
  have hng : ‖hg.toL‖ ^ 2 = s := by
    rw [← real_inner_self_eq_norm_sq, hg.inner hg]; simp only [hg2, hs]
  have hres {u : L2 E} (hu : ‖u‖ ^ 2 = s) : ∫ x, |g x| * |resid u x| ∂sph E ≤ 3 / (m : ℝ) ^ 2 * s := by
    have h1 := norm_resid_le hd u
    rw [hm] at h1
    set μ := 3 / (m : ℝ) ^ 2 with hμ
    have hμ0 : 0 < μ := by positivity
    have h2 : ‖resid u‖ ^ 2 ≤ μ ^ 2 * s := by
      rw [← hu, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 (x : E) : |g x| * |resid u x| ≤ μ / 2 * |g x| + 1 / (2 * μ) * resid u x ^ 2 := by
      have h4 : μ / 2 * (|g x| * |g x|) + 1 / (2 * μ) * |resid u x| ^ 2 - |g x| * |resid u x| =
          1 / (2 * μ) * (μ * |g x| - |resid u x|) ^ 2 := by field_simp; ring
      rw [hf2, sq_abs] at h4
      nlinarith [show 0 ≤ 1 / (2 * μ) * (μ * |g x| - |resid u x|) ^ 2 by positivity]
    have h5 := integral_mono (hf.integrable_mul (integrable_abs _))
      ((hf.integrable.const_mul (μ / 2)).add ((integrable_sq (resid u)).const_mul (1 / (2 * μ)))) h3
    rw [integral_add' (hf.integrable.const_mul _) ((integrable_sq _).const_mul _),
      integral_const_mul, integral_const_mul, integral_sq, ← hs] at h5
    have h6 : 1 / (2 * μ) * ‖resid u‖ ^ 2 ≤ μ / 2 * s := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq (by ring))
    linarith
  have w1 := weighted_abs hf hf0 hg1 hL hbig hg.toL
  have w2 := weighted_abs hf hf0 hg1 hL hbig hf.toL
  have w3 := weighted_sq hf hf0 hg1 hL hbig hf.toL
  have w4 := norm_D_two_le hf hf0 hg1 hL hbig
  have w5 := hres hng
  have w6 := hres hnf
  rw [← hG, ← hs] at w1
  rw [← hP, ← hs] at w2 w3 w4
  rw [← hJ'] at w5
  rw [← hJ] at w6
  have w7 : ‖P‖ ≤ √s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hnf]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_D_le 2 _) 2
  have hpt : ∀ᵐ x ∂sph E, |g x| * |ratio g x - a / s| ≤
      2 / (m * s) * (|g x| * |G x|) + 2 / s * (|g x| * |J' x|) +
      2 * |a| / (m * s ^ 2) * (|g x| * |P x|) + 2 * |a| / s ^ 2 * (|g x| * |J x|) +
      32 / (m ^ 2 * s ^ 2) * (|g x| * P x ^ 2) + 8 / s * (|g x| * |J x|) := by
    filter_upwards [hrep hg, hrep hf] with x h1 h2
    have := mul_le_mul_of_nonneg_left (ratio_pointwise hspos hm0 (abs_ratio_le g x) has' h1 h2)
      (hf0 x)
    refine (le_of_eq rfl).trans (this.trans (le_of_eq (by ring)))
  have i1 := hf.integrable_mul (integrable_abs G)
  have i2 := hf.integrable_mul (integrable_abs J')
  have i3 := hf.integrable_mul (integrable_abs P)
  have i4 := hf.integrable_mul (integrable_abs J)
  have i5 := hf.integrable_mul (integrable_sq P)
  have h1 := integral_mono_ae (hf.integrable_mul hE.integrable)
    (((((((i1.const_mul (2 / (m * s))).add (i2.const_mul (2 / s))).add
      (i3.const_mul (2 * |a| / (m * s ^ 2)))).add (i4.const_mul (2 * |a| / s ^ 2))).add
      (i5.const_mul (32 / (m ^ 2 * s ^ 2)))).add (i4.const_mul (8 / s)))) hpt
  refine h1.trans ?_
  have j1 := i1.const_mul (2 / (m * s))
  have j2 := i2.const_mul (2 / s)
  have j3 := i3.const_mul (2 * |a| / (m * s ^ 2))
  have j4 := i4.const_mul (2 * |a| / s ^ 2)
  have j5 := i5.const_mul (32 / (m ^ 2 * s ^ 2))
  have j6 := i4.const_mul (8 / s)
  rw [integral_add' ((((j1.add j2).add j3).add j4).add j5) j6,
    integral_add' (((j1.add j2).add j3).add j4) j5, integral_add' ((j1.add j2).add j3) j4,
    integral_add' (j1.add j2) j3, integral_add' j1 j2]
  simp only [integral_const_mul]
  have t1 : 2 / (m * s) * ∫ x, |g x| * |G x| ∂sph E ≤ 94 * L / m * ‖G‖ := by
    calc _ ≤ 2 / (m * s) * (47 * L * s * ‖G‖) := by gcongr
      _ = _ := by field_simp; ring
  have t2 : 2 / s * ∫ x, |g x| * |J' x| ∂sph E ≤ 6 / (m : ℝ) ^ 2 := by
    calc _ ≤ 2 / s * (3 / (m : ℝ) ^ 2 * s) := by gcongr
      _ = _ := by field_simp; ring
  have t3 : 2 * |a| / (m * s ^ 2) * ∫ x, |g x| * |P x| ∂sph E ≤ 94 * L / m * (|a| / √s) := by
    calc _ ≤ 2 * |a| / (m * s ^ 2) * (47 * L * s * √s) := by
          gcongr; exact w2.trans (by gcongr)
      _ = 94 * L / m * (|a| * √s / s) := by field_simp; ring
      _ = _ := by
          congr 1
          rw [div_eq_div_iff hspos.ne' hsq0.ne', mul_assoc, ← sq, hsq]
  have t4 : 2 * |a| / s ^ 2 * ∫ x, |g x| * |J x| ∂sph E ≤ 6 / (m : ℝ) ^ 2 := by
    calc _ ≤ 2 * s / s ^ 2 * (3 / (m : ℝ) ^ 2 * s) := by gcongr
      _ = _ := by field_simp; ring
  have t5 : 32 / (m ^ 2 * s ^ 2) * ∫ x, |g x| * P x ^ 2 ∂sph E ≤
      155513600 * L ^ 4 / (m : ℝ) ^ 2 := by
    calc _ ≤ 32 / (m ^ 2 * s ^ 2) * (2200 * L ^ 2 * s * (47 * L * s) ^ 2) := by
          gcongr; exact w3.trans (by gcongr)
      _ = 155513600 * L ^ 4 / (m : ℝ) ^ 2 * s := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1
  have t6 : 8 / s * ∫ x, |g x| * |J x| ∂sph E ≤ 24 / (m : ℝ) ^ 2 := by
    calc _ ≤ 8 / s * (3 / (m : ℝ) ^ 2 * s) := by gcongr
      _ = _ := by field_simp; ring
  have t7 : 6 / (m : ℝ) ^ 2 + 6 / (m : ℝ) ^ 2 + 155513600 * L ^ 4 / (m : ℝ) ^ 2 +
      24 / (m : ℝ) ^ 2 ≤ 160000000 * L ^ 4 / (m : ℝ) ^ 2 := by
    rw [← add_div, ← add_div, ← add_div]; gcongr; linarith
  rw [mul_add]
  linarith

end BukhZeroSumSphere
