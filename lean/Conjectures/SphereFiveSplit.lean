import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A sign function that agrees at two nearby moving points is constant

Suppose a measurable function with values `1` and `-1` agrees almost everywhere along two
curves `P n > Q n` that both tend to `M`, at a distance of order `ε n`, with derivatives that
differ by `O(ε n)`. Then its composition with `M` is constant almost everywhere.
-/

open MeasureTheory Set Topology Filter

namespace SphereFive

variable {H : ℝ → ℝ}

theorem sign_abs (h1 : ∀ x, H x = 1 ∨ H x = -1) (x : ℝ) : |H x| = 1 := by
  rcases h1 x with h | h <;> simp [h]

theorem sign_locInt (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1) :
    LocallyIntegrable H volume :=
  (locallyIntegrable_const (1:ℝ)).mono hm.aestronglyMeasurable
    (ae_of_all _ fun x => by simp [sign_abs h1])

theorem sign_intOn (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1) (a b : ℝ) :
    IntegrableOn H (Icc a b) volume := (sign_locInt hm h1).integrableOn_isCompact isCompact_Icc

/-- Change of variables along an increasing curve. -/
theorem integral_curve (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1) {a c : ℝ} (hac : a ≤ c)
    {P P' : ℝ → ℝ} (hP : ∀ t ∈ Icc a c, HasDerivAt P (P' t) t) (h0 : ∀ t ∈ Icc a c, 0 < P' t) :
    IntegrableOn (fun t => P' t*H (P t)) (Icc a c) volume ∧ P a ≤ P c ∧
      ∫ t in Icc a c, P' t*H (P t) = ∫ x in Icc (P a) (P c), H x := by
  have hc : ContinuousOn P (Icc a c) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn P (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a c) hc fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hP t (Ioo_subset_Icc_self ht)).deriv]
    exact h0 t (Ioo_subset_Icc_self ht)
  have him : P '' Icc a c = Icc (P a) (P c) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hac hc)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hac) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.mpr hac) ht.2⟩
  have hd : ∀ t ∈ Icc a c, HasDerivWithinAt P (P' t) (Icc a c) t :=
    fun t ht => (hP t ht).hasDerivWithinAt
  have e : ∀ t ∈ Icc a c, |P' t| • H (P t) = P' t*H (P t) := fun t ht => by
    rw [abs_of_pos (h0 t ht), smul_eq_mul]
  refine ⟨?_, hmono.monotoneOn (left_mem_Icc.mpr hac) (right_mem_Icc.mpr hac) hac, ?_⟩
  · have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
      hmono.injOn H).mp (by rw [him]; exact sign_intOn hm h1 _ _)
    exact h2.congr_fun e measurableSet_Icc
  · rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hmono.injOn H]
    exact (setIntegral_congr_fun measurableSet_Icc e).symm

theorem integral_split (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in Icc a c, H x = (∫ x in Icc a b, H x)+∫ x in Icc b c, H x := by
  simp only [integral_Icc_eq_integral_Ioc]
  have i (u v : ℝ) (huv : u ≤ v) : IntervalIntegrable H volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (sign_intOn hm h1 u v)
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (hab.trans hbc),
    intervalIntegral.integral_add_adjacent_intervals (i a b hab) (i b c hbc)]

/-- The averages at two times differ by little. -/
theorem averages_close (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1) {a c δ : ℝ}
    (hac : a ≤ c) {P Q P' Q' : ℝ → ℝ} (hP : ∀ t ∈ Icc a c, HasDerivAt P (P' t) t)
    (hQ : ∀ t ∈ Icc a c, HasDerivAt Q (Q' t) t) (hP0 : ∀ t ∈ Icc a c, 0 < P' t)
    (hQ0 : ∀ t ∈ Icc a c, 0 < Q' t) (hPQ : ∀ t ∈ Icc a c, Q t ≤ P t)
    (hd : ∀ t ∈ Icc a c, |P' t-Q' t| ≤ δ)
    (he : ∀ᵐ t, t ∈ Icc a c → H (P t) = H (Q t)) :
    |(∫ x in Icc (Q c) (P c), H x)-∫ x in Icc (Q a) (P a), H x| ≤ δ*(c-a) := by
  obtain ⟨iP, mP, eP⟩ := integral_curve hm h1 hac hP hP0
  obtain ⟨iQ, mQ, eQ⟩ := integral_curve hm h1 hac hQ hQ0
  have ha := hPQ a (left_mem_Icc.mpr hac)
  have hc := hPQ c (right_mem_Icc.mpr hac)
  have s1 := integral_split hm h1 mQ hc
  have s2 := integral_split hm h1 ha mP
  have e1 : (∫ x in Icc (Q c) (P c), H x)-∫ x in Icc (Q a) (P a), H x =
      ∫ t in Icc a c, (P' t*H (P t)-Q' t*H (Q t)) := by
    rw [integral_sub iP iQ, eP, eQ]; linarith
  rw [e1]
  have h2 : ∀ᵐ t ∂volume.restrict (Icc a c), ‖P' t*H (P t)-Q' t*H (Q t)‖ ≤ δ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [he] with t ht hi
    rw [← ht hi, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sign_abs h1, mul_one]
    exact hd t hi
  have h3 := norm_setIntegral_le_of_norm_le_const_ae' (s := Icc a c) (μ := volume) (C := δ)
    measure_Icc_lt_top ((ae_restrict_iff' measurableSet_Icc).mp h2)
  rw [Real.norm_eq_abs] at h3
  simpa [Measure.real, hac] using h3

/-- Local constancy of a two-valued function on a dense set gives constancy. -/
theorem const_of_local {f : ℝ → ℝ} {a c r : ℝ} (hac : a < c) (hr : 0 < r)
    (h1 : ∀ x, f x = 1 ∨ f x = -1)
    {G : Set ℝ} (hG : ∀ᵐ t, t ∈ G)
    (hloc : ∀ x ∈ G ∩ Icc a c, ∀ y ∈ G ∩ Icc a c, x ≤ y → y-x < r → f x = f y) :
    ∃ σ, ∀ x ∈ G ∩ Icc a c, f x = σ := by
  have hloc' : ∀ x ∈ G ∩ Icc a c, ∀ y ∈ G ∩ Icc a c, |x-y| < r → f x = f y := by
    intro x hx y hy h
    rcases le_total x y with h2 | h2
    · exact hloc x hx y hy h2 (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h; exact h)
    · exact (hloc y hy x hx h2 (by rw [abs_of_nonneg (by linarith)] at h; exact h)).symm
  have hdense (t : ℝ) (ht : t ∈ Icc a c) : ∃ x ∈ G ∩ Icc a c, |x-t| < r/2 := by
    obtain ⟨u, v, huv, hs⟩ : ∃ u v, u < v ∧ Ioo u v ⊆ Icc a c ∩ {x | |x-t| < r/2} := by
      rcases lt_or_ge t c with h | h
      · refine ⟨t, min c (t+r/2), lt_min h (by linarith), fun x hx => ⟨⟨ht.1.trans hx.1.le,
          hx.2.le.trans (min_le_left _ _)⟩, ?_⟩⟩
        have := hx.2.trans_le (min_le_right _ _)
        rw [mem_ofPred_eq, abs_of_nonneg (by linarith [hx.1])]; linarith
      · refine ⟨max a (t-r/2), t, max_lt (hac.trans_le h) (by linarith), fun x hx =>
          ⟨⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans ht.2⟩, ?_⟩⟩
        have := (le_max_right _ _).trans_lt hx.1
        rw [mem_ofPred_eq, abs_of_nonpos (by linarith [hx.2])]; linarith
    have h3 : (Ioo u v ∩ G).Nonempty := by
      by_contra h
      have h4 : Ioo u v ⊆ Gᶜ := fun x hx hg => h ⟨x, hx, hg⟩
      have h5 := measure_mono_null h4 hG
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h5
      linarith
    obtain ⟨x, hx, hg⟩ := h3
    exact ⟨x, ⟨hg, (hs hx).1⟩, (hs hx).2⟩
  let S (σ : ℝ) : Set ℝ := {t | ∃ x ∈ G ∩ Icc a c, |x-t| < r/2 ∧ f x = σ}
  have hS (σ : ℝ) : IsOpen (S σ) := by
    have : S σ = ⋃ x ∈ {x | x ∈ G ∩ Icc a c ∧ f x = σ}, Metric.ball x (r/2) := by
      ext t; simp only [S, mem_ofPred_eq, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop]
      constructor
      · rintro ⟨x, hx, h2, h3⟩; exact ⟨x, ⟨hx, h3⟩, by rwa [abs_sub_comm]⟩
      · rintro ⟨x, ⟨hx, h3⟩, h2⟩; exact ⟨x, hx, by rwa [abs_sub_comm], h3⟩
    rw [this]; exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx1⟩ := hcon 1
  obtain ⟨y, hy, hy1⟩ := hcon (-1)
  have hx2 := (h1 x).resolve_left hx1
  have hy2 := (h1 y).resolve_right hy1
  obtain ⟨t, -, ⟨u, hu, hu1, hu2⟩, v, hv, hv1, hv2⟩ := isPreconnected_Icc (a := a) (b := c)
    (S 1) (S (-1)) (hS 1) (hS (-1))
    (fun t ht => by
      obtain ⟨x, hx, h2⟩ := hdense t ht
      rcases h1 x with h | h
      · exact Or.inl ⟨x, hx, h2, h⟩
      · exact Or.inr ⟨x, hx, h2, h⟩)
    ⟨y, hy.2, y, hy, by simpa using half_pos hr, hy2⟩
    ⟨x, hx.2, x, hx, by simpa using half_pos hr, hx2⟩
  have h3 : |u-v| < r := by
    rw [abs_lt] at *; constructor <;> linarith [hu1.1, hu1.2, hv1.1, hv1.2]
  have h4 := hloc' u hu v hv h3
  rw [hu2, hv2] at h4
  norm_num at h4

theorem split_const (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1) {a c κ Λ : ℝ}
    (hac : a < c) (hκ : 0 < κ) (hΛ : 0 < Λ) {M : ℝ → ℝ}
    (hM : ∀ N : Set ℝ, volume N = 0 → ∀ᵐ t, t ∈ Icc a c → M t ∉ N)
    {P Q P' Q' : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 < ε n)
    (hP : ∀ n, ∀ t ∈ Icc a c, HasDerivAt (P n) (P' n t) t)
    (hQ : ∀ n, ∀ t ∈ Icc a c, HasDerivAt (Q n) (Q' n t) t)
    (hP0 : ∀ n, ∀ t ∈ Icc a c, 0 < P' n t) (hQ0 : ∀ n, ∀ t ∈ Icc a c, 0 < Q' n t)
    (hd : ∀ n, ∀ t ∈ Icc a c, |P' n t-Q' n t| ≤ 2*Λ*ε n)
    (hlow : ∀ n, ∀ t ∈ Icc a c, 2*κ*ε n ≤ P n t-Q n t)
    (hup : ∀ n, ∀ t ∈ Icc a c, P n t-Q n t ≤ 2*Λ*ε n)
    (hp : ∀ n, ∀ t ∈ Icc a c, |(P n t+Q n t)/2-M t| ≤ Λ*ε n)
    (he : ∀ n, ∀ᵐ t, t ∈ Icc a c → H (P n t) = H (Q n t)) :
    ∃ σ, ∀ᵐ t, t ∈ Icc a c → H (M t) = σ := by
  have hL : ∀ᵐ x, ∀ w δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ j in atTop, x ∈ Metric.closedBall (w j) (Λ/κ*δ j)) →
      Tendsto (fun j => ⨍ y in Metric.closedBall (w j) (δ j), H y) atTop (𝓝 (H x)) :=
    (IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure ℝ)
      (sign_locInt hm h1) (Λ/κ)).mono fun x hx w δ => hx w δ
  have hav : ∀ᵐ t, t ∈ Icc a c → Tendsto (fun n =>
      (∫ x in Icc (Q n t) (P n t), H x)/(P n t-Q n t)) atTop (𝓝 (H (M t))) := by
    filter_upwards [hM _ hL] with t ht hi
    have h2 := by_contra fun h => ht hi h
    have hw (n : ℕ) : 0 < (P n t-Q n t)/2 := by
      have := hlow n t hi; have := mul_pos hκ (hε0 n); linarith
    have h3 : Tendsto (fun n => (P n t-Q n t)/2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (hw n).le) (fun n => ?_)
        (by simpa using hε.const_mul Λ), Eventually.of_forall fun n => hw n⟩
      have := hup n t hi; linarith
    have h4 := h2 (fun n => (P n t+Q n t)/2) (fun n => (P n t-Q n t)/2) h3
      (Eventually.of_forall fun n => by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
        refine (hp n t hi).trans ?_
        have := hlow n t hi
        calc Λ*ε n = Λ/κ*(κ*ε n) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine h4.congr fun n => ?_
    have h5 := hw n
    rw [Real.closedBall_eq_Icc, setAverage_eq, Measure.real, Real.volume_Icc,
      show (P n t+Q n t)/2-(P n t-Q n t)/2 = Q n t by ring,
      show (P n t+Q n t)/2+(P n t-Q n t)/2 = P n t by ring,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  refine (const_of_local (f := fun t => H (M t)) hac (div_pos hκ hΛ) (fun x => h1 _) hav
    ?_).imp fun σ hσ => ?_
  · rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩ hxy hr
    have hx := hx hxi
    have hy := hy hyi
    by_contra hne
    have hsub : Icc x y ⊆ Icc a c := Icc_subset_Icc hxi.1 hyi.2
    have key (n : ℕ) := averages_close hm h1 hxy (fun t ht => hP n t (hsub ht))
      (fun t ht => hQ n t (hsub ht)) (fun t ht => hP0 n t (hsub ht))
      (fun t ht => hQ0 n t (hsub ht))
      (fun t ht => by
        have := hlow n t (hsub ht); have := mul_pos hκ (hε0 n); linarith)
      (fun t ht => hd n t (hsub ht))
      ((he n).mono fun t ht hi => ht (hsub hi))
    have hΛr : Λ*(y-x) < κ := by rwa [lt_div_iff₀ hΛ, mul_comm] at hr
    obtain ⟨n, hnx, hny⟩ := ((hx.eventually (Metric.ball_mem_nhds _ (half_pos one_pos))).and
      (hy.eventually (Metric.ball_mem_nhds _ (half_pos one_pos)))).exists
    rw [Real.dist_eq] at hnx hny
    have hwx := hlow n x hxi
    have hwy := hlow n y hyi
    have hκε := mul_pos hκ (hε0 n)
    have hk := key n
    set Ix := ∫ u in Icc (Q n x) (P n x), H u
    set Iy := ∫ u in Icc (Q n y) (P n y), H u
    have ex : Ix = Ix/(P n x-Q n x)*(P n x-Q n x) :=
      (div_mul_cancel₀ _ (by linarith)).symm
    have ey : Iy = Iy/(P n y-Q n y)*(P n y-Q n y) :=
      (div_mul_cancel₀ _ (by linarith)).symm
    set qx := Ix/(P n x-Q n x)
    set qy := Iy/(P n y-Q n y)
    have hb : 2*Λ*ε n*(y-x) < 2*κ*ε n := by nlinarith [mul_lt_mul_of_pos_right hΛr (hε0 n)]
    rw [abs_lt] at hnx hny
    have hk2 := (abs_le.mp hk)
    rcases h1 (M x) with e1 | e1 <;> rcases h1 (M y) with e2 | e2 <;>
      rw [e1] at hnx hne <;> rw [e2] at hny hne
    · exact hne rfl
    · have h6 : 1/2*(P n x-Q n x) ≤ Ix := by
        rw [ex]; exact mul_le_mul_of_nonneg_right (by linarith [hnx.1]) (by linarith)
      have h7 : Iy ≤ -(1/2)*(P n y-Q n y) := by
        rw [ey]; exact mul_le_mul_of_nonneg_right (by linarith [hny.2]) (by linarith)
      linarith [hk2.1]
    · have h6 : Ix ≤ -(1/2)*(P n x-Q n x) := by
        rw [ex]; exact mul_le_mul_of_nonneg_right (by linarith [hnx.2]) (by linarith)
      have h7 : 1/2*(P n y-Q n y) ≤ Iy := by
        rw [ey]; exact mul_le_mul_of_nonneg_right (by linarith [hny.1]) (by linarith)
      linarith [hk2.2]
    · exact hne rfl
  · filter_upwards [hav] with t ht hi
    exact hσ t ⟨ht, hi⟩

end SphereFive
