import Conjectures.BukhZeroSumSphere.Normal
import Conjectures.BukhZeroSumSphere.Score

/-!
# The weighted inequality on frames

A random isometry `g` carries a fixed unit vector `e` to the first vector `u` of a frame, and the
unit vectors `v` perpendicular to `e` to those perpendicular to `u`. The function `gf A g` is the
score of `(u - v) / √2` as a function of the second vector. Exchanging the first two vectors of a
frame shows that the ratio of its perpendicular averages has nonpositive weighted mean, and
averaging over isometries expresses the means of `gf A g` through operators on the original sphere.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ratio_add_nonpos {H₁ H₂ W₁ W₂ : ℝ} (h1 : |H₁| ≤ W₁) (h2 : |H₂| ≤ W₂)
    (h : H₁ + H₂ ≤ -|W₁ - W₂|) : H₁ / W₁ + H₂ / W₂ ≤ 0 := by
  wlog hW : W₁ ≤ W₂ generalizing H₁ H₂ W₁ W₂
  · rw [add_comm]
    exact this h2 h1 (by rwa [add_comm, abs_sub_comm]) (le_of_not_ge hW)
  have hW1 : 0 ≤ W₁ := (abs_nonneg _).trans h1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hW)] at h
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  rcases eq_or_lt_of_le hW1 with h0 | h0
  · rw [← h0, div_zero, zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hW1.trans hW)
  · have hW2 : 0 < W₂ := h0.trans_le hW
    rw [div_add_div _ _ h0.ne' hW2.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hW)]

/-- The normalized difference of two perpendicular unit vectors. -/
def dir (u v : E) : E := (√2)⁻¹ • (u - v)

theorem sqrt_two_inv_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem inner_dir {u v w : E} (hu : ‖u‖ = 1) (hv : ⟪u, v⟫ = 0) (hw : ⟪u, w⟫ = 0) :
    ⟪dir u v, dir u w⟫ = (1 + ⟪v, w⟫) / 2 := by
  rw [dir, dir, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hu, hw, real_inner_comm, hv]
  have := sqrt_two_inv_sq
  simp only [RCLike.conj_to_real]
  linear_combination (1 + ⟪v, w⟫) * this

theorem norm_dir {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) : ‖dir u v‖ = 1 := by
  have h1 := inner_dir hu h h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by rw [h1]; norm_num)

variable [FiniteDimensional ℝ E]

theorem act_dir (g : O E) (u v : E) : act g (dir u v) = dir (act g u) (act g v) := by
  simp only [dir, act_smul, act_sub]

/-- An isometry that exchanges two unit vectors and fixes the vectors perpendicular to both. -/
theorem exists_swap {u v : E} (h : ‖u‖ = ‖v‖) : ∃ τ : O E, act τ u = v ∧ act τ v = u ∧
    ∀ x, ⟪u, x⟫ = 0 → ⟪v, x⟫ = 0 → act τ x = x := by
  refine ⟨ofIso (Submodule.reflection (ℝ ∙ (u - v))ᗮ), ?_, ?_, fun x hx hx' => ?_⟩
  · rw [act_ofIso]; exact Submodule.reflection_sub h
  · have h1 := congrArg (Submodule.reflection (ℝ ∙ (u - v))ᗮ) (Submodule.reflection_sub h)
    rw [Submodule.reflection_reflection] at h1
    rw [act_ofIso]; exact h1.symm
  · rw [act_ofIso]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hx, hx', sub_self]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The hyperplane perpendicular to the fixed unit vector. -/
abbrev Hyp := (ℝ ∙ pole E)ᗮ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_hyp (v : Hyp E) : ⟪pole E, (v : E)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2

/-- The score of `(u - v) / √2` as a function of the second vector of a frame. -/
def gf (A : Set E) (g : O E) (v : Hyp E) : ℝ := score A (act g (dir (pole E) v))

variable {A : Set E}

theorem measurable_gf (hA : MeasurableSet A) : Measurable fun y : O E × Hyp E => gf A y.1 y.2 := by
  refine (measurable_score hA).comp (measurable_act.comp (measurable_fst.prodMk ?_))
  exact ((measurable_const.sub (measurable_subtype_coe.comp measurable_snd)).const_smul _)

theorem bdd_gf (hA : MeasurableSet A) (g : O E) : Bdd (gf A g) :=
  ⟨(measurable_gf hA).comp (measurable_const.prodMk measurable_id), 1, fun _ _ => abs_score_le _⟩

theorem bdd_abs_gf (hA : MeasurableSet A) (g : O E) : Bdd fun v => |gf A g v| :=
  ⟨continuous_abs.measurable.comp (bdd_gf hA g).1, 1, fun _ _ => by
    rw [abs_abs]; exact abs_score_le _⟩

theorem tilt_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v z : F) :
    tilt 0 v z = perp v z := by simp [tilt]

variable [Nontrivial (Hyp E)]

theorem measurable_avg_gf (hA : MeasurableSet A) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun y : O E × Hyp E => avg 0 (fun v => φ (gf A y.1 v)) y.2 := by
  have h : Measurable fun y : (O E × Hyp E) × Hyp E => φ (gf A y.1.1 (tilt 0 y.1.2 y.2)) :=
    hφ.comp ((measurable_gf hA).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_tilt 0).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_ratio_gf (hA : MeasurableSet A) :
    Measurable fun y : O E × Hyp E => ratio (gf A y.1) y.2 :=
  (measurable_avg_gf hA measurable_id).div (measurable_avg_gf hA continuous_abs.measurable)

omit [BorelSpace E] in
/-- The averages for the frame with the first two vectors exchanged. -/
theorem avg_swap (g : O E) (v : Hyp E) (φ : ℝ → ℝ) (τ : O E)
    (hτ : act τ (pole E) = v) (hτ' : ∀ x, ⟪pole E, x⟫ = 0 → ⟪(v : E), x⟫ = 0 → act τ x = x)
    (hv : ‖v‖ = 1) :
    avg 0 (fun w => φ (gf A (g * τ) w)) v =
      ∫ z, φ (score A (act g (dir (v : E) (perp v z : Hyp E)))) ∂sph (Hyp E) := by
  rw [avg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [gf, tilt_zero, act_mul]
  rw [act_dir τ, hτ, hτ' _ (inner_hyp _)]
  rw [← Submodule.coe_inner]; exact inner_perp hv z

/-- The ratios of the averages for a frame and for the frame with the first two vectors exchanged
have nonpositive sum when both antipodes of the difference belong to the set. -/
theorem both_mul_ratio_add (hA : Free A) (g : O E) {v : Hyp E} (hv : ‖v‖ = 1) (τ : O E)
    (hτ : act τ (pole E) = v) (hτ' : ∀ x, ⟪pole E, x⟫ = 0 → ⟪(v : E), x⟫ = 0 → act τ x = x) :
    both A (act g (dir (pole E) v)) * (ratio (gf A g) v + ratio (gf A (g * τ)) v) ≤ 0 := by
  set B := both A (act g (dir (pole E) v)) with hB
  have hBB : B * B = B := both_mul_self _
  rcases eq_or_ne B 0 with h0 | h0
  · rw [h0, zero_mul]
  have hB1 : B = 1 := mul_right_cancel₀ h0 (by rw [hBB, one_mul])
  rw [hB1, one_mul]
  have m1 : Measurable fun z : Hyp E => score A (act g (dir (pole E) (perp v z : Hyp E))) := by
    have : Measurable fun z : Hyp E => gf A g (perp v z) :=
      (bdd_gf hA.meas g).1.comp (measurable_perp.comp (measurable_const.prodMk measurable_id))
    exact this
  have m2 : Measurable fun z : Hyp E => score A (act g (dir (v : E) (perp v z : Hyp E))) := by
    refine (measurable_score hA.meas).comp ((measurable_act_right g).comp ?_)
    exact (measurable_const.sub (measurable_subtype_coe.comp
      (measurable_perp.comp (measurable_const.prodMk measurable_id)))).const_smul _
  have i1 : Integrable (fun z : Hyp E => score A (act g (dir (pole E) (perp v z : Hyp E))))
      (sph (Hyp E)) := Integrable.of_bound m1.aestronglyMeasurable 1
        (ae_of_all _ fun z => abs_score_le _)
  have i2 : Integrable (fun z : Hyp E => score A (act g (dir (v : E) (perp v z : Hyp E))))
      (sph (Hyp E)) := Integrable.of_bound m2.aestronglyMeasurable 1
        (ae_of_all _ fun z => abs_score_le _)
  have e1 : avg 0 (gf A g) v =
      ∫ z, score A (act g (dir (pole E) (perp v z : Hyp E))) ∂sph (Hyp E) := by
    simp only [avg, tilt_zero, gf]
  have e2 : avg 0 (fun w => |gf A g w|) v =
      ∫ z, |score A (act g (dir (pole E) (perp v z : Hyp E)))| ∂sph (Hyp E) := by
    simp only [avg, tilt_zero, gf]
  have e3 := avg_swap (A := A) g v id τ hτ hτ' hv
  have e4 := avg_swap (A := A) g v (fun x => |x|) τ hτ hτ' hv
  simp only [id_eq] at e3
  refine ratio_add_nonpos abs_integral_le_integral_abs abs_integral_le_integral_abs ?_
  change avg 0 (gf A g) v + avg 0 (gf A (g * τ)) v ≤ -|avg 0 (fun w => |gf A g w|) v -
    avg 0 (fun w => |gf A (g * τ) w|) v|
  rw [e1, e2, e3, e4, ← integral_add i1 i2, ← integral_sub i1.abs i2.abs, ← sub_nonpos,
    sub_neg_eq_add]
  have h3 : |∫ z, (|score A (act g (dir (pole E) (perp v z : Hyp E)))| -
      |score A (act g (dir (v : E) (perp v z : Hyp E)))|) ∂sph (Hyp E)| ≤
      ∫ z, |(|score A (act g (dir (pole E) (perp v z : Hyp E)))| -
        |score A (act g (dir (v : E) (perp v z : Hyp E)))|)| ∂sph (Hyp E) :=
    abs_integral_le_integral_abs
  have h4 : ∫ z, (score A (act g (dir (pole E) (perp v z : Hyp E))) +
      score A (act g (dir (v : E) (perp v z : Hyp E)))) ∂sph (Hyp E) ≤
      ∫ z, -|(|score A (act g (dir (pole E) (perp v z : Hyp E)))| -
        |score A (act g (dir (v : E) (perp v z : Hyp E)))|)| ∂sph (Hyp E) := by
    refine integral_mono (i1.add i2) (i1.abs.sub i2.abs).abs.neg fun z => ?_
    have h5 := both_mul_score_add hA (x := act g (dir (pole E) v))
      (y := act g (dir (pole E) (perp v z : Hyp E))) (z := act g (dir (v : E) (perp v z : Hyp E)))
      (by rw [← act_sub, dir, dir, dir, ← smul_sub, sub_sub_sub_cancel_right])
    rw [← hB, hB1, one_mul, one_mul] at h5
    exact h5
  rw [integral_neg] at h4
  linarith

omit [Nontrivial (Hyp E)] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- Averaging over the right multiplication by a fixed isometry. -/
theorem integral_mul_nonpos {B R : O E → ℝ} (hB : Measurable B) (hR : Measurable R)
    (hB1 : ∀ g, |B g| ≤ 1) (hR1 : ∀ g, |R g| ≤ 1) (τ : O E) (hBτ : ∀ g, B (g * τ) = B g)
    (h : ∀ g, B g * (R g + R (g * τ)) ≤ 0) : ∫ g, B g * R g ∂haar E ≤ 0 := by
  have hi {T : O E → ℝ} (hT : Measurable T) (hT1 : ∀ g, |T g| ≤ 1) :
      Integrable (fun g => B g * T g) (haar E) := by
    refine Integrable.of_bound (hB.mul hT).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hB1 g) (hT1 g) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have h4 : ∫ g, B g * R (g * τ) ∂haar E = ∫ g, B g * R g ∂haar E := by
    rw [← integral_right τ fun g => B g * R g]
    simp only [hBτ]
  have h5 : ∫ g, (B g * R g + B g * R (g * τ)) ∂haar E ≤ 0 :=
    integral_nonpos fun g => by rw [← mul_add]; exact h g
  have h6 : Integrable (fun g => B g * R (g * τ)) (haar E) :=
    hi (T := fun g => R (g * τ)) (hR.comp (measurable_mul_const τ)) fun g => hR1 _
  rw [integral_add (hi hR hR1) h6, h4] at h5
  linarith

theorem measurable_ratio_gf_left (hA : MeasurableSet A) (v : Hyp E) :
    Measurable fun g : O E => ratio (gf A g) v := by
  have h : Measurable (Function.uncurry fun (g : O E) (w : Hyp E) => ratio (gf A g) w) :=
    measurable_ratio_gf hA
  exact h.comp (g := fun y => Function.uncurry (fun (g : O E) (w : Hyp E) => ratio (gf A g) w) y)
    (f := fun g : O E => (g, v)) measurable_prodMk_right

/-- For a fixed second vector the weighted mean of the ratio over all isometries is nonpositive. -/
theorem integral_ratio_nonpos_aux (hA : Free A) {v : Hyp E} (hv : ‖v‖ = 1) :
    ∫ g, (|gf A g v| + gf A g v) * ratio (gf A g) v ∂haar E ≤ 0 := by
  have hv' : ‖(v : E)‖ = 1 := hv
  obtain ⟨τ, h1, h2, h3⟩ := exists_swap (u := pole E) (v := (v : E)) (by rw [norm_pole, hv'])
  have hBτ (g : O E) : both A (act (g * τ) (dir (pole E) v)) = both A (act g (dir (pole E) v)) := by
    rw [act_mul, act_dir τ, h1, h2, ← both_neg]
    congr 1
    rw [← act_neg, dir, dir, ← smul_neg, neg_sub]
  have hrw (g : O E) : (|gf A g v| + gf A g v) * ratio (gf A g) v =
      2 * (both A (act g (dir (pole E) v)) * ratio (gf A g) v) := by
    rw [both_eq, gf]; ring
  have hBm : Measurable fun g : O E => both A (act g (dir (pole E) v)) :=
    (measurable_both hA.meas).comp (measurable_act_left _)
  have h5 := integral_mul_nonpos hBm (measurable_ratio_gf_left hA.meas v) (fun _ => abs_both_le _)
    (fun g => abs_ratio_le (gf A g) v) τ hBτ (fun g => both_mul_ratio_add hA g hv τ h1 h3)
  rw [integral_congr_ae (ae_of_all _ hrw), integral_const_mul]
  linarith

theorem integrable_weighted_prod (hA : MeasurableSet A) :
    Integrable (fun y : O E × Hyp E => (|gf A y.1 y.2| + gf A y.1 y.2) * ratio (gf A y.1) y.2)
      ((haar E).prod (sph (Hyp E))) := by
  have hm : Measurable fun y : O E × Hyp E =>
      (|gf A y.1 y.2| + gf A y.1 y.2) * ratio (gf A y.1) y.2 :=
    ((continuous_abs.measurable.comp (measurable_gf hA)).add (measurable_gf hA)).mul
      (measurable_ratio_gf hA)
  refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun y => ?_)
  have h1 : |(|gf A y.1 y.2| + gf A y.1 y.2)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    have : |gf A y.1 y.2| ≤ 1 := abs_score_le _
    rw [abs_abs]; linarith
  rw [norm_mul]
  exact (mul_le_mul h1 (abs_ratio_le (gf A y.1) y.2) (abs_nonneg _) (by norm_num)).trans
    (mul_one 2).le

theorem integrable_weighted (hA : MeasurableSet A) : Integrable (fun g => ∫ v,
    (|gf A g v| + gf A g v) * ratio (gf A g) v ∂sph (Hyp E)) (haar E) :=
  (integrable_weighted_prod hA).integral_prod_left

/-- The weighted mean of the ratio over all frames is nonpositive. -/
theorem integral_ratio_nonpos (hA : Free A) :
    ∫ g, ∫ v, (|gf A g v| + gf A g v) * ratio (gf A g) v ∂sph (Hyp E) ∂haar E ≤ 0 := by
  rw [integral_integral_swap (integrable_weighted_prod hA.meas)]
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_norm (E := Hyp E)] with v hv
  exact integral_ratio_nonpos_aux hA hv

/-- The mean of the score over the second vector of the frame. -/
def mean (A : Set E) (g : O E) : ℝ := ∫ v, gf A g v ∂sph (Hyp E)

/-- The proportion of nonzero scores. -/
def supp (A : Set E) (g : O E) : ℝ := ∫ v, |gf A g v| ∂sph (Hyp E)

theorem measurable_mean (hA : MeasurableSet A) : Measurable (mean A) :=
  (measurable_gf hA).stronglyMeasurable.integral_prod_right.measurable

theorem measurable_supp (hA : MeasurableSet A) : Measurable (supp A) := by
  have h : Measurable (Function.uncurry fun g v => |gf A g v|) :=
    continuous_abs.measurable.comp (measurable_gf hA)
  exact h.stronglyMeasurable.integral_prod_right.measurable

omit [BorelSpace E] in
theorem abs_mean_le (g : O E) : |mean A g| ≤ supp A g := abs_integral_le_integral_abs

theorem supp_le (hA : MeasurableSet A) (g : O E) : supp A g ≤ 1 := by
  have := integral_mono (bdd_abs_gf hA g).integrable (integrable_const (1 : ℝ))
    fun v => abs_score_le _
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  exact this

/-- The mean over all frames is the mean score. -/
theorem integral_mean (hA : MeasurableSet A) : ∫ g, mean A g ∂haar E = ∫ x, score A x ∂sph E := by
  simp only [mean]
  rw [integral_integral_swap (Integrable.of_bound (measurable_gf hA).aestronglyMeasurable 1
    (ae_of_all _ fun y => abs_score_le _))]
  have h : ∀ᵐ v ∂sph (Hyp E), ∫ g, gf A g v ∂haar E = ∫ x, score A x ∂sph E := by
    filter_upwards [ae_norm (E := Hyp E)] with v hv
    exact (integral_sph (norm_dir (norm_pole E) hv (inner_hyp v))
      (measurable_score hA).aestronglyMeasurable).symm
  rw [integral_congr_ae h]; simp

/-- The mean over the second vector is an average on the original sphere. -/
theorem mean_eq (hd : 2 ≤ finrank ℝ E) (hA : MeasurableSet A) (g : O E) :
    mean A g = avg (√2)⁻¹ (score A) (act g (pole E)) := by
  have hc : √(1 - (√2)⁻¹ ^ 2) = (√2)⁻¹ := by
    rw [sqrt_two_inv_sq, show (1 : ℝ) - 1 / 2 = (√2)⁻¹ ^ 2 by rw [sqrt_two_inv_sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [avg_act, mean, ← integral_neg_sph]
  have h1 (v : Hyp E) : gf A g (-v) = score A (act g ((√2)⁻¹ • (pole E + v))) := by
    simp [gf, dir]
  simp only [h1]
  have hmp := mp_perpIn hd (norm_pole E)
  have h2 : Measurable fun v : Hyp E => score A (act g ((√2)⁻¹ • (pole E + v))) :=
    (measurable_score hA).comp ((measurable_act_right g).comp
      ((measurable_const.add measurable_subtype_coe).const_smul _))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable h2.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [tilt]
  rw [hc, coe_perpIn (norm_pole E), smul_add]

theorem abs_sqrt_two_inv : |((√2)⁻¹ : ℝ)| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.mpr ?_
  rw [← sq, sqrt_two_inv_sq]; norm_num

/-- The mean square over the second vector is the squared norm of an average. -/
theorem integral_mean_sq (hd : 2 ≤ finrank ℝ E) (hA : MeasurableSet A) :
    ∫ g, mean A g ^ 2 ∂haar E = ‖sop (√2)⁻¹ (bdd_score hA).toL‖ ^ 2 := by
  have hB := (bdd_score hA).avg hd abs_sqrt_two_inv
  rw [(bdd_score hA).sop hd abs_sqrt_two_inv, ← real_inner_self_eq_norm_sq, hB.inner hB]
  have h := integral_sph (φ := fun x => avg (√2)⁻¹ (score A) x * avg (√2)⁻¹ (score A) x)
    (norm_pole E) (hB.1.mul hB.1).aestronglyMeasurable
  rw [h]
  simp only [mean_eq hd hA, sq]

/-- The transfer of an averaging operator on the perpendicular spheres to the original sphere. -/
theorem integral_inner_sop (hd : 2 ≤ finrank ℝ (Hyp E)) (hA : MeasurableSet A) {r : ℝ}
    (hr : |r| ≤ 1) :
    Integrable (fun g => ⟪(bdd_gf hA g).toL, sop r (bdd_gf hA g).toL⟫) (haar E) ∧
    ∫ g, ⟪(bdd_gf hA g).toL, sop r (bdd_gf hA g).toL⟫ ∂haar E =
      ⟪(bdd_score hA).toL, sop ((1 + r) / 2) (bdd_score hA).toL⟫ := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_inner_eq (E := Hyp E) hd hr
  have h1 (g : O E) : ⟪(bdd_gf hA g).toL, sop r (bdd_gf hA g).toL⟫ =
      ∫ k, gf A g (act k p) * gf A g (act k q) ∂haar (Hyp E) := by
    rw [← hpq, (bdd_gf hA g).inner_sop (bdd_gf hA g) hp hq]
  have hm (w : Hyp E) : Measurable fun y : O E × O (Hyp E) => gf A y.1 (act y.2 w) :=
    (measurable_gf hA).comp (measurable_fst.prodMk ((measurable_act_left w).comp measurable_snd))
  have hi : Integrable (fun y : O E × O (Hyp E) => gf A y.1 (act y.2 p) * gf A y.1 (act y.2 q))
      ((haar E).prod (haar (Hyp E))) := by
    refine Integrable.of_bound ((hm p).mul (hm q)).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact (mul_le_mul (abs_score_le _) (abs_score_le _) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le
  simp only [h1]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have h2 (k : O (Hyp E)) : ∫ g, gf A g (act k p) * gf A g (act k q) ∂haar E =
      ⟪(bdd_score hA).toL, sop ((1 + r) / 2) (bdd_score hA).toL⟫ := by
    have e1 : ⟪dir (pole E) (act k p : Hyp E), dir (pole E) (act k q : Hyp E)⟫ = (1 + r) / 2 := by
      rw [inner_dir (norm_pole E) (inner_hyp _) (inner_hyp _), ← Submodule.coe_inner, inner_act, hpq]
    rw [← e1, (bdd_score hA).inner_sop (bdd_score hA)
      (norm_dir (norm_pole E) (by change ‖act k p‖ = 1; rw [norm_act, hp]) (inner_hyp _))
      (norm_dir (norm_pole E) (by change ‖act k q‖ = 1; rw [norm_act, hq]) (inner_hyp _))]
    rfl
  simp [h2]

end BukhZeroSumSphere
