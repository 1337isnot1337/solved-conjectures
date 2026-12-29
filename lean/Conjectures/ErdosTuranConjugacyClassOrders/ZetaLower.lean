import Conjectures.ErdosTuranConjugacyClassOrders.ZetaStrip
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# A lower bound for the zeta function near the line `Re s = 1`

The inequality `|ζ(1+x)^3 ζ(1+x+iy)^4 ζ(1+x+2iy)| ≥ 1` and the growth bounds of the previous file
give a region to the left of `Re s = 1` in which `(s - 1) ζ(s)` has no zeros, together with a bound
for `-ζ'/ζ - ζ` there.
-/

open Filter Topology

namespace ErdosTuranConjugacyClassOrders

/-- The weight `(1 + |y|)^(1/80)`. -/
noncomputable def wt (y : ℝ) : ℝ := (1 + |y|) ^ (1 / 80 : ℝ)

lemma one_le_wt (y : ℝ) : 1 ≤ wt y :=
  Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)

lemma wt_le {y y' : ℝ} {k : ℝ} (hk : 1 ≤ k) (h : 1 + |y'| ≤ k * (1 + |y|)) :
    wt y' ≤ k * wt y := by
  have h0 := abs_nonneg y
  have h0' := abs_nonneg y'
  unfold wt
  calc (1 + |y'|) ^ (1 / 80 : ℝ) ≤ (k * (1 + |y|)) ^ (1 / 80 : ℝ) := by gcongr
    _ = k ^ (1 / 80 : ℝ) * (1 + |y|) ^ (1 / 80 : ℝ) := Real.mul_rpow (by linarith) (by linarith)
    _ ≤ _ := by
      gcongr
      conv_rhs => rw [← Real.rpow_one k]
      exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

lemma zetaE_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 - 1 / 160 ≤ s.re → s.re ≤ 3 →
    ‖zetaE s‖ ≤ C * ((1 + |s.im|) * wt s.im) := by
  obtain ⟨K, hK, h⟩ := zetaE_growth (θ := 1 / 80) (by norm_num) (by norm_num)
  refine ⟨4 + 16 * K, by linarith, fun s h1 h2 => ?_⟩
  have h0 := abs_nonneg s.im
  have hw := one_le_wt s.im
  have hs : ‖s‖ ≤ 4 * (1 + |s.im|) := (Complex.norm_le_abs_re_add_abs_im s).trans (by
    rw [abs_of_nonneg (by linarith)]; linarith)
  have hs1 : ‖s - 1‖ ≤ 4 * (1 + |s.im|) := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    have : |s.re - 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith)
  have h3 : ‖s‖ ^ (1 / 80 : ℝ) ≤ 4 * wt s.im := by
    have := wt_le (y := s.im) (y' := 4 * (1 + |s.im|) - 1) (k := 4) (by norm_num) (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    refine le_trans ?_ this
    unfold wt
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 4 * (1 + |s.im|) - 1)]
    gcongr
    linarith
  have h4 := h s (by linarith)
  calc ‖zetaE s‖ = ‖(zetaE s - s) + s‖ := by rw [sub_add_cancel]
    _ ≤ K * (‖s - 1‖ * ‖s‖ ^ (1 / 80 : ℝ)) + ‖s‖ := (norm_add_le _ _).trans (by gcongr)
    _ ≤ K * (4 * (1 + |s.im|) * (4 * wt s.im)) + 4 * (1 + |s.im|) * wt s.im := by
        gcongr
        exact hs.trans (le_mul_of_one_le_right (by positivity) hw)
    _ = _ := by ring

lemma zetaE_deriv_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 - 1 / 320 ≤ s.re → s.re ≤ 2 →
    ‖deriv zetaE s‖ ≤ C * ((1 + |s.im|) * wt s.im) := by
  obtain ⟨C, hC, h⟩ := zetaE_le
  refine ⟨C * 1280, by linarith, fun s h1 h2 => ?_⟩
  have h0 := abs_nonneg s.im
  have hw := one_le_wt s.im
  have hr : (0 : ℝ) < 1 / 320 := by norm_num
  have hcl : ∀ z ∈ Metric.closedBall s (1 / 320), 1 - 1 / 160 ≤ z.re ∧ z.re ≤ 3 ∧
      |z.im| ≤ |s.im| + 1 := fun z hz => by
    have hz' : ‖z - s‖ ≤ 1 / 320 := by simpa [dist_eq_norm] using hz
    have h3 := abs_le.1 ((Complex.abs_re_le_norm (z - s)).trans hz')
    have h4 := (Complex.abs_im_le_norm (z - s)).trans hz'
    rw [Complex.sub_re] at h3
    rw [Complex.sub_im] at h4
    refine ⟨by linarith, by linarith, ?_⟩
    have := abs_sub_abs_le_abs_sub z.im s.im
    linarith
  have hd : DiffContOnCl ℂ zetaE (Metric.ball s (1 / 320)) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball _ hr.ne'] at hz
    exact (zetaE_differentiableAt (by linarith [(hcl z hz).1])).differentiableWithinAt
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (C := C * (2 * (1 + |s.im|) * (2 * wt s.im))) fun z hz => ?_).trans (le_of_eq (by ring))
  obtain ⟨h3, h4, h5⟩ := hcl z (Metric.sphere_subset_closedBall hz)
  refine (h z h3 h4).trans ?_
  have := wt_le (y := s.im) (y' := z.im) (k := 2) (by norm_num) (by linarith)
  have hwz := one_le_wt z.im
  gcongr
  · linarith

lemma zetaE_one : zetaE 1 = 1 := by simp [zetaE, zetaTerm]

lemma zetaE_eq' {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) : zetaE s = (s - 1) * riemannZeta s := by
  have hc : ContinuousAt (fun z => zetaE z - (z - 1) * riemannZeta z) s :=
    (zetaE_differentiableAt (by linarith)).continuousAt.sub
      ((by fun_prop : ContinuousAt (fun z : ℂ => z - 1) s).mul
        (differentiableAt_riemannZeta h1).continuousAt)
  have ht : Tendsto (fun x : ℝ => s + x) (𝓝[>] 0) (𝓝 s) := by
    have : Tendsto (fun x : ℝ => s + x) (𝓝 0) (𝓝 (s + (0 : ℝ))) := by
      apply Continuous.tendsto; fun_prop
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 := hc.tendsto.comp ht
  have h3 : Tendsto (fun x : ℝ => (0 : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (zetaE s - (s - 1) * riemannZeta s)) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : 1 < (s + (x : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [Set.mem_Ioi.1 hx]
    simp [zetaE_eq this]
  exact sub_eq_zero.1 (tendsto_nhds_unique h3 tendsto_const_nhds)

lemma zetaE_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : zetaE s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [zetaE_one]; exact one_ne_zero
  · rw [zetaE_eq' hs h1]
    exact mul_ne_zero (sub_ne_zero.2 h1) (riemannZeta_ne_zero_of_one_le_re hs)

lemma three_four_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + x)‖ ^ 3 * ‖riemannZeta (1 + x + Complex.I * y)‖ ^ 4 *
      ‖riemannZeta (1 + x + 2 * Complex.I * y)‖ := by
  have := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
  rw [DirichletCharacter.LFunctionTrivChar] at this
  simpa [DirichletCharacter.LFunction_modOne_eq] using this

/-- The 3-4-1 inequality for `zetaE`. -/
lemma zetaE_fourth : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
    c * (s.re - 1) ^ 3 / wt s.im ≤ (‖zetaE s‖ / (1 + |s.im|)) ^ 4 := by
  obtain ⟨C, hC, h⟩ := zetaE_le
  refine ⟨1 / (64 * C ^ 4), by positivity, fun s h1 h2 h3 => ?_⟩
  set x := s.re - 1 with hx
  set y := s.im
  have hx0 : 0 < x := by linarith
  have hw := one_le_wt y
  have h341 := three_four_one hx0 y
  have e1 : (1 + x + Complex.I * y : ℂ) = s := by
    apply Complex.ext <;> simp [hx, y]
  have hz1 : ‖riemannZeta (1 + x)‖ ≤ C / x := by
    have h4 := h (1 + x : ℂ) (by simp; linarith) (by simp; linarith)
    rw [zetaE_eq (by simp [hx0])] at h4
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero, abs_zero,
      wt, Real.one_rpow, mul_one] at h4
    rw [le_div_iff₀ hx0]; linarith
  have hz2 : ‖riemannZeta (1 + x + 2 * Complex.I * y)‖ ≤ 4 * C * wt y := by
    set z : ℂ := 1 + x + 2 * Complex.I * y with hz
    have zre : z.re = 1 + x := by simp [hz]
    have zim : z.im = 2 * y := by simp [hz]
    have h4 := h z (by linarith) (by linarith)
    rw [zetaE_eq (by linarith), norm_mul, zim] at h4
    have h5 : 1 + |y| ≤ ‖z - 1‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm (z - 1))
      rw [Complex.sub_im, zim, Complex.one_im, sub_zero, abs_mul, abs_two]
      linarith
    have h6 : |2 * y| = 2 * |y| := by rw [abs_mul, abs_two]
    have h7 := wt_le (y := y) (y' := 2 * y) (k := 2) (by norm_num) (by rw [h6]; linarith)
    have hw2 := one_le_wt (2 * y)
    have h8 : (1 + |y|) * ‖riemannZeta z‖ ≤ (1 + |y|) * (4 * C * wt y) :=
      calc (1 + |y|) * ‖riemannZeta z‖ ≤ ‖z - 1‖ * ‖riemannZeta z‖ := by gcongr
        _ ≤ C * ((1 + |2 * y|) * wt (2 * y)) := h4
        _ ≤ C * (2 * (1 + |y|) * (2 * wt y)) := by
          gcongr; linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left h8 (by positivity)
  have hz3 : ‖riemannZeta s‖ ≤ 2 * (‖zetaE s‖ / (1 + |y|)) := by
    rw [zetaE_eq h1, norm_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h5 : |y| ≤ ‖s - 1‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm (s - 1))
      simp [y]
    nlinarith [norm_nonneg (riemannZeta s)]
  rw [e1] at h341
  set e := ‖zetaE s‖ / (1 + |y|)
  have he : 0 ≤ e := by positivity
  have h9 : 1 ≤ (C / x) ^ 3 * (2 * e) ^ 4 * (4 * C * wt y) := h341.trans (by gcongr)
  have h10 : (C / x) ^ 3 * (2 * e) ^ 4 * (4 * C * wt y) =
      (64 * C ^ 4 * wt y / x ^ 3) * e ^ 4 := by field_simp; ring
  rw [h10, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h9
  rw [div_le_iff₀ (by positivity), one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- A lower bound for `zetaE` in a region to the left of `Re s = 1`. -/
lemma zetaE_lower : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 320 ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ,
    1 - κ / wt s.im ^ 5 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      c * (1 + |s.im|) / wt s.im ^ 4 ≤ ‖zetaE s‖ := by
  obtain ⟨c, hc, h4⟩ := zetaE_fourth
  obtain ⟨C, hC, hd⟩ := zetaE_deriv_le
  set c1 := min c 1 with hc1
  have hc1p : 0 < c1 := lt_min hc one_pos
  have hc14 : c1 ^ 4 ≤ c := (pow_le_of_le_one hc1p.le (min_le_right _ _) (by norm_num)).trans
    (min_le_left _ _)
  set k := min (c1 / (4 * C)) (1 / 320) with hk
  have hkp : 0 < k := lt_min (by positivity) (by norm_num)
  have hk1 : k ≤ 1 / 320 := min_le_right _ _
  have hk2 : 2 * C * k ≤ c1 / 2 := by
    have : k ≤ c1 / (4 * C) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hk4 : k ^ 4 ≤ 1 / 320 := (pow_le_of_le_one hkp.le (by linarith) (by norm_num)).trans hk1
  refine ⟨k ^ 4, by positivity, hk4, c1 * k ^ 3 / 2, by positivity, fun s h1 h2 h3 => ?_⟩
  set w := wt s.im
  have hw : 1 ≤ w := one_le_wt _
  have hw0 : 0 < w := by linarith
  set x := k ^ 4 / w ^ 5 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 320 := (div_le_self (by positivity) (one_le_pow₀ hw)).trans hk4
  let s' : ℂ := ⟨max s.re (1 + x), s.im⟩
  have hs' : ‖zetaE s' - zetaE s‖ ≤ C * ((1 + |s.im|) * w) * ‖s' - s‖ := by
    let U : Set ℂ := {z | 1 - 1 / 320 ≤ z.re} ∩ {z | z.re ≤ 2} ∩ {z | z.im = s.im}
    have hU : Convex ℝ U :=
      ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
        (convex_hyperplane Complex.imLm.isLinear s.im)
    refine hU.norm_image_sub_le_of_norm_deriv_le (fun z hz => zetaE_differentiableAt (by
      have : 1 - 1 / 320 ≤ z.re := hz.1.1
      linarith)) (fun z hz => ?_) (x := s) (y := s') ?_ ?_
    · have := hd z hz.1.1 hz.1.2
      rwa [show z.im = s.im from hz.2] at this
    · exact ⟨⟨by change _ ≤ s.re; linarith, h2⟩, rfl⟩
    · refine ⟨⟨?_, max_le h2 (by linarith)⟩, rfl⟩
      change _ ≤ max s.re (1 + x)
      exact le_trans (by linarith) (le_max_right _ _)
  have hdist : ‖s' - s‖ ≤ 2 * x := by
    have : s' - s = ((max s.re (1 + x) - s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s']
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [le_max_left s.re (1 + x)])]
    rcases max_cases s.re (1 + x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hre : 1 + x ≤ s'.re := le_max_right _ _
  have h5 := h4 s' (by linarith) (max_le h2 (by linarith)) h3
  have h6 : c1 * k ^ 3 / w ^ 4 ≤ ‖zetaE s'‖ / (1 + |s.im|) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (le_trans ?_ h5)
    have h7 : c1 ^ 4 * x ^ 3 / w ≤ c * (s'.re - 1) ^ 3 / wt s'.im := by
      change _ ≤ c * (s'.re - 1) ^ 3 / w
      gcongr
      linarith
    refine (le_of_eq ?_).trans h7
    rw [hx]; field_simp
  rw [le_div_iff₀ (by positivity)] at h6
  have h8 : ‖zetaE s'‖ ≤ ‖zetaE s‖ + ‖zetaE s' - zetaE s‖ := by
    simpa using norm_add_le (zetaE s) (zetaE s' - zetaE s)
  have h9 : C * ((1 + |s.im|) * w) * ‖s' - s‖ ≤ c1 / 2 * k ^ 3 / w ^ 4 * (1 + |s.im|) :=
    calc C * ((1 + |s.im|) * w) * ‖s' - s‖ ≤ C * ((1 + |s.im|) * w) * (2 * x) := by gcongr
      _ = 2 * C * k * k ^ 3 / w ^ 4 * (1 + |s.im|) := by rw [hx]; field_simp
      _ ≤ _ := by gcongr
  have h10 : c1 * k ^ 3 / 2 * (1 + |s.im|) / w ^ 4 =
      c1 * k ^ 3 / w ^ 4 * (1 + |s.im|) - c1 / 2 * k ^ 3 / w ^ 4 * (1 + |s.im|) := by ring
  linarith

end ErdosTuranConjugacyClassOrders
