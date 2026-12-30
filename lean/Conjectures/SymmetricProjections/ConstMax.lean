import Conjectures.SymmetricProjections.Eigen

/-!
# The operator is scalar where the maximum is constant

This file proves Proposition 6 of the written proof (`Data.const_scalar`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
lemma ut_lip {u v : E} (h : ON u v) (t s : ℝ) : ‖ut u v t - ut u v s‖ ≤ |t - s| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  have e : ‖ut u v t - ut u v s‖ ^ 2 = 2 - 2 * Real.cos (t - s) := by
    rw [ut, ut, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, h.hu, h.hv, h.huv,
      real_inner_comm u v]
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq t + Real.sin_sq_add_cos_sq s
  rw [e, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t - s)]

omit [MeasurableSpace E] [BorelSpace E] in
lemma rot_lip' {u v : E} (h : ON u v) (t s : ℝ) {x : E} (hx : ⟪u, x⟫ = 0) :
    ‖rot u v t x - rot u v s x‖ ≤ |t - s| * ‖x‖ := by
  have := rot_lip h s (t - s) hx
  rwa [add_sub_cancel] at this

omit [MeasurableSpace E] [BorelSpace E] in
/-- The first-order expansion of the quadratic form of a differentiable family of operators along
the rotation. -/
lemma form_expand {u v : E} (h : ON u v) {Cf : ℝ → E →L[ℝ] E} {C' : E →L[ℝ] E}
    (hd : HasDerivAt Cf C' 0) (h0 : Cf 0 u = 0) (h1 : ⟪Cf 0 v, u⟫ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, ⟪u, y⟫ = 0 →
      |⟪Cf t (rot u v t v), rot u v t y⟫ - ⟪Cf 0 v, y⟫ - t * ⟪C' v, y⟫| ≤ ε * |t| * ‖y‖ := by
  set w : ℝ → E := fun t => Real.cos t • Cf t v - Real.sin t • Cf t u
  have hv' : HasDerivAt (fun t => Cf t v) (C' v) 0 := by
    simpa using hd.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hu' : HasDerivAt (fun t => Cf t u) (C' u) 0 := by
    simpa using hd.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have hw : HasDerivAt w (C' v) 0 := by
    have h2 : HasDerivAt w _ 0 :=
      ((Real.hasDerivAt_cos 0).smul hv').sub ((Real.hasDerivAt_sin 0).smul hu')
    exact h2.congr_deriv (by simp [h0])
  have hw0 : w 0 = Cf 0 v := by simp [w]
  set V : ℝ → E := fun t => w t - (Real.sin t * ⟪w t, u⟫) • v + ((Real.cos t - 1) * ⟪w t, v⟫) • v
  have hV : HasDerivAt V (C' v) 0 := by
    have a1 : HasDerivAt (fun t => ⟪w t, u⟫) ⟪C' v, u⟫ 0 := by
      simpa using hw.inner ℝ (hasDerivAt_const (0 : ℝ) u)
    have a2 : HasDerivAt (fun t => ⟪w t, v⟫) ⟪C' v, v⟫ 0 := by
      simpa using hw.inner ℝ (hasDerivAt_const (0 : ℝ) v)
    have b1 := ((Real.hasDerivAt_sin 0).mul a1).smul_const v
    have b2 := (((Real.hasDerivAt_cos 0).sub_const 1).mul a2).smul_const v
    have h3 : HasDerivAt V _ 0 := (hw.sub b1).add b2
    exact h3.congr_deriv (by simp [hw0, h1])
  have hV0 : V 0 = Cf 0 v := by simp [V, hw0]
  have hVi : ∀ t y, ⟪u, y⟫ = 0 → ⟪Cf t (rot u v t v), rot u v t y⟫ = ⟪V t, y⟫ := by
    intro t y hy
    rw [rot_v h, rot_orth h t hy]
    simp only [V, w, map_sub, map_smul, inner_sub_left, inner_add_left, inner_sub_right,
      inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have h2 := (hasDerivAt_iff_isLittleO.1 hV).def hε
  filter_upwards [h2] with t ht y hy
  rw [hVi t y hy, ← hV0]
  simp only [sub_zero, Real.norm_eq_abs] at ht
  have e : ⟪V t, y⟫ - ⟪V 0, y⟫ - t * ⟪C' v, y⟫ = ⟪V t - V 0 - t • C' v, y⟫ := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, conj_trivial]
  rw [e]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma comp_curve [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {f' : E →L[ℝ] F} {c : ℝ → E} {c' : E} (h : HasFDerivAt f f' (c 0)) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun t => f (c t)) (f' c') 0 :=
  h.comp_hasDerivAt 0 hc

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

/-- The set of unit vectors `u` for which `Cop q u` is scalar is closed. -/
lemma scal_closed {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    (h : ∀ δ > 0, ∃ u : E, ‖u‖ = 1 ∧ ‖u - u₀‖ < δ ∧ Scal (Cop q u) u) : Scal (Cop q u₀) u₀ := by
  obtain ⟨L, hL0, hL⟩ := hd.Cop_lip
  choose! f hf1 hf2 hf3 using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto f atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hC : Tendsto (fun n => Cop q (f n)) atTop (𝓝 (Cop q u₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => L * ‖f n - u₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul L
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hL _ _ (hf1 n) hu₀) h1
  intro a b
  have hP : ∀ a, Tendsto (fun n => P (f n) a) atTop (𝓝 (P u₀ a)) := fun a =>
    ((continuous_P₂.comp (continuous_id.prodMk continuous_const)).tendsto u₀).comp hlim
  have hq : ∀ a, Tendsto (fun n => ⟪Cop q (f n) (P (f n) a), P (f n) a⟫) atTop
      (𝓝 ⟪Cop q u₀ (P u₀ a), P u₀ a⟫) := fun a =>
    (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto _).comp
      (hC.prodMk_nhds (hP a))).inner (hP a)
  exact tendsto_nhds_unique (((hq a).mul ((hP b).norm.pow 2)).congr fun n => hf3 n a b)
    ((hq b).mul ((hP a).norm.pow 2))

lemma maxPt_eigen (hE : 3 ≤ Module.finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {ε e₀ : ℝ} (hε : 0 < ε)
    (hconst : ∀ u', ‖u'‖ = 1 → ‖u' - u‖ < ε → ∀ x, MaxPt g u' x → Gf g u' x = e₀) {x : E}
    (hx : MaxPt g u x) : Cop q u x = (-⟪q x, u⟫) • x := by
  have key : ∀ v, ON u v → ⟪⟪q x, u⟫ • x + Cop q u x, v⟫ = 0 := by
    intro v h
    have h1 := hd.touch hE h hx (ψ := fun _ => e₀) (ψ' := 0)
      (hconst u hu (by simpa using hε) x hx).symm (hasDerivAt_const _ _) (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht x' hx'
        refine (hconst _ (ut_norm h t) ?_ x' hx').le
        have := ut_lip h t 0
        rw [ut_zero, sub_zero] at this
        exact this.trans_lt (by simpa using ht))
    linarith
  have h0 : ⟪q x, u⟫ • x + Cop q u x = 0 := by
    set w := ⟪q x, u⟫ • x + Cop q u x with hw
    have hwu : ⟪u, w⟫ = 0 := by
      rw [hw, inner_add_right, inner_smul_right, hx.hux, hd.Cop_orth hu]; ring
    by_contra hw0
    have h1 := key (‖w‖⁻¹ • w) ⟨hu, norm_normalize hw0, by rw [inner_smul_right, hwu, mul_zero]⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have := norm_pos_iff.2 hw0
    have : 0 < ‖w‖⁻¹ * ‖w‖ ^ 2 := by positivity
    linarith
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h0

/-- The quadratic form of `Cop` along a rotation. -/
lemma form_near {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ u u' : E, ‖u‖ = 1 → ‖u'‖ = 1 → ‖Cop q u - Cop q u'‖ ≤ L * ‖u - u'‖) {u v : E}
    (h : ON u v) {t : ℝ} {y : E} (hy : ⟪u, y⟫ = 0) (hy1 : ‖y‖ = 1) :
    |⟪Cop q (ut u v t) (rot u v t y), rot u v t y⟫ - ⟪Cop q u y, y⟫| ≤
      (L + 2 * ‖Cop q u‖) * |t| := by
  set z := rot u v t y with hz
  have hz1 : ‖z‖ = 1 := by rw [hz, Q_norm, hy1]
  have h1 : ‖Cop q (ut u v t) - Cop q u‖ ≤ L * |t| := by
    refine (hL _ _ (ut_norm h t) h.hu).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    have := ut_lip h t 0
    rwa [ut_zero, sub_zero] at this
  have h2 : ‖z - y‖ ≤ |t| := by
    have := rot_lip' h t 0 hy
    rwa [rot_zero h, sub_zero, hy1, mul_one] at this
  have e : ⟪Cop q (ut u v t) z, z⟫ - ⟪Cop q u y, y⟫ =
      ⟪(Cop q (ut u v t) - Cop q u) z, z⟫ + ⟪Cop q u (z - y), z⟫ + ⟪Cop q u y, z - y⟫ := by
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  have b1 := (abs_real_inner_le_norm ((Cop q (ut u v t) - Cop q u) z) z).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ z) (norm_nonneg _))
  have b2 := (abs_real_inner_le_norm (Cop q u (z - y)) z).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have b3 := (abs_real_inner_le_norm (Cop q u y) (z - y)).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  rw [hz1, mul_one, mul_one] at b1
  rw [hz1, mul_one] at b2
  rw [hy1, mul_one] at b3
  have b4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (Cop q u))
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The normal derivative of `g` at two nearby points of two nearby equators. -/
lemma normal_near {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖q x‖ ≤ M) {u v : E} (h : ON u v) {t τ η : ℝ}
    (hτ : τ ∈ Icc 0 t) {y z : E} (huy : ⟪u, y⟫ = 0) (hy1 : ‖y‖ = 1) (hz2 : z ≠ 0)
    (hzy : ‖z - y‖ ≤ η * t) :
    |⟪q (rot u v τ z), ut u v τ⟫ - ⟪q (rot u v t y), ut u v t⟫| ≤ (6 * r * (η + 1) + M) * t := by
  have hr := hd.r0
  set x := rot u v t y with hxy
  have hx1 : ‖x‖ = 1 := by rw [hxy, Q_norm, hy1]
  have e : ⟪q (rot u v τ z), ut u v τ⟫ - ⟪q x, ut u v t⟫ =
      -⟪q x - q (rot u v τ z), ut u v τ⟫ - ⟪q x, ut u v t - ut u v τ⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx1]; exact one_ne_zero
  have hz0 : rot u v τ z ≠ 0 := by rw [← norm_ne_zero_iff, Q_norm]; exact norm_ne_zero_iff.2 hz2
  have i1 := abs_real_inner_le_norm (q x - q (rot u v τ z)) (ut u v τ)
  rw [ut_norm h, mul_one] at i1
  have i2 := hd.q_lip hx0 hz0
  rw [hx1, div_one] at i2
  have i3 : ‖x - rot u v τ z‖ ≤ (η + 1) * t := by
    have e : x - rot u v τ z = (rot u v t y - rot u v τ y) + rot u v τ (y - z) := by
      rw [map_sub, sub_add_sub_cancel]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Q_norm, norm_sub_rev y z]
    have := rot_lip' h t τ huy
    rw [hy1, mul_one, abs_of_nonneg (by linarith [hτ.2])] at this
    linarith [hτ.1]
  have i4 := abs_real_inner_le_norm (q x) (ut u v t - ut u v τ)
  have i5 : ‖ut u v t - ut u v τ‖ ≤ t := by
    have := ut_lip h t τ
    rw [abs_of_nonneg (by linarith [hτ.2])] at this
    linarith [hτ.1]
  have i6 := mul_le_mul (hM x) i5 (norm_nonneg _) hM0
  have i7 := mul_le_mul_of_nonneg_left i3 (by linarith : 0 ≤ 6 * r)
  linarith

omit hd [MeasurableSpace E] [BorelSpace E] in
/-- The arithmetic in the bound for the derivative along the rotation. -/
lemma arith_bound {a b c d l l' m n t τ η z A1 A2 A3 B : ℝ}
    (h6 : -(c * η / 24 * τ * z) ≤ m - l' * (a - η * t) - τ * (b - η * t * d))
    (h2 : c * η / 24 * τ * z ≤ 3 / 2 * (c * η / 24) * t)
    (h7 : -((A2 + η) * A3 * t * t) ≤ (a - η * t) * (n + l))
    (h8 : τ * (η * t * d) ≤ η * B * t * t) (h9 : t * b ≤ τ * b)
    (h10 : (l - l') * a - t * b ≤ c * η / 24 * t)
    (h11 : (c - A1 * t) * (η * t) ≤ (l - l') * (η * t))
    (h12 : ((A2 + η) * A3 + η * B + A1 * η) * t * t ≤ c * η / 8 * t)
    (h13 : 0 ≤ c * η * t) :
    -((a - η * t) * n) - m ≤ -(3 / 4 * c * η * t) := by
  linarith

omit hd [MeasurableSpace E] [BorelSpace E] in
lemma arith_final {e₀ r z p a b c η t : ℝ} (h0 : a ≤ e₀ * z) (h1 : e₀ * p - r * (z - p) ≤ b)
    (hmv : b - a ≤ -(3 / 4 * c * η * t) * (t - 0))
    (h3 : (e₀ + r) * (z - p) ≤ (e₀ + r) * ((η * t) ^ 2 / 2))
    (h4 : (e₀ + r) * η * (η * t ^ 2) ≤ c * (η * t ^ 2)) (h5 : 0 < c * η * t ^ 2) : False := by
  linarith

/-- The statement at a point of differentiability. -/
lemma diff_scalar (hE : 3 ≤ Module.finrank ℝ E) (irr : ∀ u : E, ‖u‖ = 1 → Irr (Gam g u) u)
    {u : E} (hu : ‖u‖ = 1) {ε₀ e₀ : ℝ} (hε₀ : 0 < ε₀)
    (hconst : ∀ u', ‖u'‖ = 1 → ‖u' - u‖ < ε₀ → ∀ x, MaxPt g u' x → Gf g u' x = e₀)
    (hdiff : ∀ v, ON u v → ∃ C', HasDerivAt (fun t => Cop q (ut u v t)) C' 0) :
    Scal (Cop q u) u := by
  by_contra hns
  have symm := hd.Cop_symm
  obtain ⟨x₀, v, l, l', hll, hx₀, hux₀, hCx₀, hl, h, hCv⟩ :=
    exists_two hE (symm u) hu (hd.Cop_self hu) hns
  obtain ⟨C', hC'⟩ := hdiff v h
  obtain ⟨L, hL0, hL⟩ := hd.Cop_lip
  obtain ⟨M, hM0, hM⟩ := hd.q_bdd
  have hr := hd.r0
  have he₀ : 0 ≤ e₀ := by
    obtain ⟨x, hx⟩ := hd.exists_maxPt hE u
    rw [← hconst u hu (by simpa using hε₀) x hx]
    exact hd.maxPt_nonneg hx
  set c := l - l' with hc
  have hc0 : 0 < c := sub_pos.2 hll
  set η := c / (e₀ + r + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : (e₀ + r) * η ≤ c := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- the expansion of the operator
  set N0 := ‖Cop q u‖
  have hN0 : 0 ≤ N0 := norm_nonneg _
  have near := fun (t : ℝ) (y : E) => hd.form_near hL0 hL h (t := t) (y := y)
  set A1 := L + 2 * N0 with hA1
  have hA1' : 0 ≤ A1 := by positivity
  -- small constants
  set ε := c * η / 24 with hε
  have hε' : 0 < ε := by positivity
  set B := ‖C' v‖
  have hB : 0 ≤ B := norm_nonneg _
  set A2 := 2 / c * (B + ε) with hA2
  have hA2' : 0 ≤ A2 := by positivity
  set A3 := 6 * r * (η + 1) + M with hA3
  have hA3' : 0 ≤ A3 := by positivity
  set A4 := (A2 + η) * A3 + η * B + A1 * η with hA4
  have hA4' : 0 ≤ A4 := by positivity
  have hform := form_expand h (Cf := fun t => Cop q (ut u v t)) hC'
    (by simp only [ut_zero]; exact hd.Cop_self hu)
    (by simp only [ut_zero]; rw [real_inner_comm]; exact hd.Cop_orth hu _) hε'
  obtain ⟨ρ, hρ, hρ2⟩ := Metric.eventually_nhds_iff.1 hform
  simp only [ut_zero, dist_zero_right, Real.norm_eq_abs] at hρ2
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < ρ ∧ t < ε₀ ∧ A1 * t ≤ c / 2 ∧ η * t ≤ 1 / 2 ∧
      A4 * t ≤ c * η / 8 := by
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ρ ∧ t < ε₀ ∧ A1 * t ≤ c / 2 ∧ η * t ≤ 1 / 2 ∧
        A4 * t ≤ c * η / 8 := by
      have lt1 : ∀ a b : ℝ, 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ≤ b := fun a b hb => by
        have : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 0) := by
          have : Continuous fun t : ℝ => a * t := by fun_prop
          simpa using this.tendsto 0
        exact ((this.eventually_lt_const hb).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
      have lt2 : ∀ b : ℝ, 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, t < b := fun b hb =>
        (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
      exact (lt2 _ hρ).and ((lt2 _ hε₀).and ((lt1 _ _ (by positivity)).and
        ((lt1 _ _ (by positivity)).and (lt1 _ _ (by positivity)))))
    obtain ⟨t, ht, ht0⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨t, ht0, ht⟩
  obtain ⟨htρ, htε, ht1, ht2, ht3⟩ := ht
  have habs : |t| = t := abs_of_pos ht0
  -- the rotated equator
  set u₁ := ut u v t with hu₁
  have hu₁1 : ‖u₁‖ = 1 := ut_norm h t
  have hu₁u : ‖u₁ - u‖ ≤ t := by
    have := ut_lip h t 0
    rwa [ut_zero, sub_zero, habs] at this
  have hconst₁ : ∀ u', ‖u'‖ = 1 → ‖u' - u₁‖ < ε₀ - t → ∀ x, MaxPt g u' x → Gf g u' x = e₀ :=
    fun u' h1 h2 => hconst u' h1 (by
      have := norm_add_le (u' - u₁) (u₁ - u)
      rw [sub_add_sub_cancel] at this
      linarith)
  obtain ⟨xt, lt, hxt, huxt, hCxt, hlt⟩ := exists_top hE (symm u₁) hu₁1 (hd.Cop_self hu₁1)
  obtain ⟨x, hx, hCx, hex⟩ := top_point (symm u₁) hE (irr u₁ hu₁1) (hd.exists_maxPt hE u₁)
    (fun x hx => hd.maxPt_eigen hE hu₁1 (sub_pos.2 htε) hconst₁ hx)
    (by rw [← norm_ne_zero_iff, hxt]; exact one_ne_zero) huxt hCxt (rot u v t (C' v))
  have hlam : lt = -⟪q x, u₁⟫ := by
    have h1 := hd.maxPt_eigen hE hu₁1 (sub_pos.2 htε) hconst₁ hx
    rw [hCx] at h1
    have h2 := congrArg (fun z => ⟪z, x⟫) h1
    simpa [inner_smul_left, hx.hx] using h2
  set y := (rot u v t)⁻¹ x with hy
  have hRy : rot u v t y = x := Q_apply_inv _ _
  have hy1 : ‖y‖ = 1 := by rw [hy, Q_norm, hx.hx]
  have huy : ⟪u, y⟫ = 0 := by rw [← Q_inner (rot u v t), hRy, rot_u h]; exact hx.hux
  have hby : ⟪C' v, y⟫ ≤ 0 := by rwa [Q_inner_left] at hex
  set b := ⟪C' v, y⟫
  have hbB : |b| ≤ B := by
    have := abs_real_inner_le_norm (C' v) y
    rwa [hy1, mul_one] at this
  -- the top eigenvalue is close to `l`
  have hlt1 : l - A1 * t ≤ lt := by
    have h1 := near t x₀ hux₀ hx₀
    have h2 := hlt (rot u v t x₀) (rot_ut_orth h t hux₀)
    rw [Q_norm, hx₀] at h2
    rw [hCx₀, inner_smul_left, real_inner_self_eq_norm_sq, hx₀, habs] at h1
    have := (abs_le.1 h1).1
    simp only [conj_trivial] at this
    linarith
  -- the component of `y` in the direction of `v`
  have hform_y := hρ2 (y := t) (by rwa [habs]) y huy
  have e1 : ⟪Cop q u₁ (rot u v t v), rot u v t y⟫ = lt * ⟪v, y⟫ := by
    rw [symm, hRy, hCx, inner_smul_right, ← hRy, Q_inner]
  rw [e1, hCv, inner_smul_left, conj_trivial, habs, hy1, mul_one] at hform_y
  set a := ⟪v, y⟫
  have hform_y' : |(lt - l') * a - t * b| ≤ ε * t := by
    have : (lt - l') * a - t * b = lt * a - l' * a - t * b := by ring
    rwa [this]
  have hlt2 : c / 2 ≤ lt - l' := by linarith
  have ha : |a| ≤ A2 * t := by
    have h1 : |(lt - l') * a| ≤ (B + ε) * t := by
      have h2 : (lt - l') * a = ((lt - l') * a - t * b) + t * b := by ring
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul t, habs]
      have := mul_le_mul_of_nonneg_left hbB ht0.le
      linarith
    rw [abs_mul, abs_of_nonneg (by linarith)] at h1
    have h3 := mul_le_mul_of_nonneg_right hlt2 (abs_nonneg a)
    have h4 : A2 * t = 2 / c * ((B + ε) * t) := by rw [hA2]; ring
    rw [h4, div_mul_eq_mul_div, le_div_iff₀ hc0]
    linarith
  -- the comparison point
  set z := y - (η * t) • v with hz
  have hηt : 0 < η * t := by positivity
  have huz : ⟪u, z⟫ = 0 := by rw [hz, inner_sub_right, inner_smul_right, huy, h.huv]; ring
  have hzy : ‖z - y‖ = η * t := by
    rw [hz, sub_sub_cancel_left, norm_neg, norm_smul, h.hv, mul_one, Real.norm_of_nonneg hηt.le]
  have hz1 : ‖z‖ ≤ 3 / 2 := by
    have := norm_add_le (z - y) y
    rw [sub_add_cancel, hzy, hy1] at this; linarith
  have hz2 : z ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, hy1] at hzy; linarith
  have hvz : ⟪v, z⟫ = a - η * t := by
    rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h.hv]; ring
  have hvz' : |⟪v, z⟫| ≤ (A2 + η) * t := by
    rw [hvz]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hηt]; linarith
  have hD : ∀ τ ∈ Icc (0 : ℝ) t, Dphi q u v τ z ≤ -(3 / 4 * c * η * t) := by
    intro τ hτ
    have hτa : |τ| = τ := abs_of_nonneg hτ.1
    have h1 := hρ2 (y := τ) (by rw [hτa]; linarith [hτ.2]) z huz
    rw [hCv, inner_smul_left, conj_trivial, hτa] at h1
    have h2 : ε * τ * ‖z‖ ≤ 3 / 2 * ε * t := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hτ.2 hε'.le) hz1 (norm_nonneg _)
        (by positivity)
      linarith
    have h3 : ⟪C' v, z⟫ = b - η * t * ⟪C' v, v⟫ := by
      rw [hz, inner_sub_right, inner_smul_right]
    have h4 : |⟪C' v, v⟫| ≤ B := by
      have := abs_real_inner_le_norm (C' v) v
      rwa [h.hv, mul_one] at this
    -- the normal derivative
    have h5 : |⟪q (rot u v τ z), ut u v τ⟫ + lt| ≤ A3 * t := by
      have := hd.normal_near hM0 hM h hτ huy hy1 hz2 hzy.le
      rw [hRy] at this
      rw [hlam, ← sub_eq_add_neg]
      exact this
    set n := ⟪q (rot u v τ z), ut u v τ⟫
    have eD : Dphi q u v τ z = -(⟪v, z⟫ * n) -
        ⟪Cop q (ut u v τ) (rot u v τ v), rot u v τ z⟫ := rfl
    rw [eD]
    set m := ⟪Cop q (ut u v τ) (rot u v τ v), rot u v τ z⟫
    have h6 := (abs_le.1 h1).1
    have h7 : -((A2 + η) * A3 * t * t) ≤ ⟪v, z⟫ * (n + lt) := by
      have := mul_le_mul hvz' h5 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at this
      have := (abs_le.1 this).1
      linarith
    have h8 : τ * (η * t * ⟪C' v, v⟫) ≤ η * B * t * t := by
      have i1 : η * t * ⟪C' v, v⟫ ≤ η * t * B :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) hηt.le
      have i2 := mul_le_mul_of_nonneg_left i1 hτ.1
      have i3 := mul_le_mul_of_nonneg_right hτ.2 (by positivity : 0 ≤ η * t * B)
      linarith
    have h9 : t * b ≤ τ * b := mul_le_mul_of_nonpos_right hτ.2 hby
    have h10 := (abs_le.1 hform_y').2
    have h11 : (c - A1 * t) * (η * t) ≤ (lt - l') * (η * t) :=
      mul_le_mul_of_nonneg_right (by linarith) hηt.le
    have h12 : A4 * t * t ≤ c * η / 8 * t := mul_le_mul_of_nonneg_right ht3 ht0.le
    rw [h3] at h6
    rw [hvz] at h6 h7 ⊢
    exact arith_bound h6 h2 h7 h8 h9 h10 h11 h12 (by positivity)
  -- the mean value inequality
  have hmv : Phi g u v t z - Phi g u v 0 z ≤ -(3 / 4 * c * η * t) * (t - 0) := by
    have hdiffb : ∀ τ, HasDerivAt (fun t => Phi g u v t z) (Dphi q u v τ z) τ := fun τ =>
      hd.hasDerivAt_Phi h τ huz
    refine (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le
      (fun τ _ => (hdiffb τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hdiffb τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) 0
      (left_mem_Icc.2 ht0.le) t (right_mem_Icc.2 ht0.le) ht0.le
    rw [(hdiffb τ).deriv]
    exact hD τ (interior_subset hτ)
  have h0 : Phi g u v 0 z ≤ e₀ * ‖z‖ := by
    obtain ⟨x', hx'⟩ := hd.exists_maxPt hE u
    have := hx'.le z huz
    rw [hconst u hu (by simpa using hε₀) x' hx'] at this
    rwa [Phi, ut_zero, rot_zero h]
  have h1 : e₀ * ⟪y, z⟫ - r * (‖z‖ - ⟪y, z⟫) ≤ Phi g u v t z := by
    have := hd.maxPt_lower hx (rot_ut_orth h t huz)
    rw [hconst₁ u₁ hu₁1 (by simpa using htε) x hx, Q_norm, ← hRy, Q_inner] at this
    exact this
  have h2 := defect_le hy1 z
  rw [hzy] at h2
  have h3 : (e₀ + r) * (‖z‖ - ⟪y, z⟫) ≤ (e₀ + r) * ((η * t) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (e₀ + r) * η * (η * t ^ 2) ≤ c * (η * t ^ 2) :=
    mul_le_mul_of_nonneg_right hη1 (by positivity)
  have h5 : 0 < c * η * t ^ 2 := by positivity
  exact arith_final h0 h1 hmv h3 h4 h5

/-- Proposition 6 of the written proof: if the maximum is constant near `u₀`, then `Cop q u₀` is a
multiple of the identity on `u₀^⊥`. -/
theorem const_scalar (hE : 3 ≤ Module.finrank ℝ E) (irr : ∀ u : E, ‖u‖ = 1 → Irr (Gam g u) u)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {ε₀ e₀ : ℝ} (hε₀ : 0 < ε₀)
    (hconst : ∀ u, ‖u‖ = 1 → ‖u - u₀‖ < ε₀ → ∀ x, MaxPt g u x → Gf g u x = e₀) :
    Scal (Cop q u₀) u₀ := by
  obtain ⟨L, hL0, hL⟩ := hd.Cop_lip
  have hu₀0 : u₀ ≠ 0 := by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero
  -- the operator as a function on an open subset of `E`
  set F : E → E →L[ℝ] E := fun w => Cop q (‖w‖⁻¹ • w) with hF
  have hball : ∀ w ∈ Metric.ball u₀ (1 / 2), 1 / 2 ≤ ‖w‖ ∧ w ≠ 0 := by
    intro w hw
    rw [mem_ball_iff_norm'] at hw
    have := norm_sub_norm_le u₀ w
    have h1 : 1 / 2 ≤ ‖w‖ := by linarith
    exact ⟨h1, norm_ne_zero_iff.1 (by linarith)⟩
  have hFlip : LipschitzOnWith (Real.toNNReal (L * 4)) F (Metric.ball u₀ (1 / 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
    obtain ⟨h1, h2⟩ := hball w hw
    obtain ⟨-, h2'⟩ := hball w' hw'
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, mul_assoc]
    refine (hL _ _ (norm_normalize h2) (norm_normalize h2')).trans
      (mul_le_mul_of_nonneg_left ((norm_normalize_sub_le h2 h2').trans ?_) hL0)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - w')]
  have hae := hFlip.ae_differentiableWithinAt_of_mem (μ := (volume : Measure E))
  -- the scalar points are dense near `u₀`
  have hdense : ∀ δ > 0, ∃ u : E, ‖u‖ = 1 ∧ ‖u - u₀‖ < δ ∧ Scal (Cop q u) u := by
    intro δ hδ
    set δ' := min (1 / 2) (min (δ / 2) (ε₀ / 2))
    have hδ' : 0 < δ' := by positivity
    obtain ⟨w, hw, hwd⟩ : ∃ w ∈ Metric.ball u₀ δ', w ∈ Metric.ball u₀ (1 / 2) →
        DifferentiableWithinAt ℝ F (Metric.ball u₀ (1 / 2)) w := by
      by_contra! hcon
      have h1 : volume (Metric.ball u₀ δ') = 0 := measure_mono_null
        (fun w hw => by
          have := hcon w hw
          simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
          exact this) hae
      exact absurd h1 (Metric.measure_ball_pos _ _ hδ').ne'
    have hw2 : w ∈ Metric.ball u₀ (1 / 2) := Metric.ball_subset_ball (min_le_left _ _) hw
    have hwd' : DifferentiableAt ℝ F w :=
      (hwd hw2).differentiableAt (Metric.isOpen_ball.mem_nhds hw2)
    obtain ⟨-, hw0⟩ := hball w hw2
    have hwp := norm_pos_iff.2 hw0
    have hu1 := norm_normalize hw0
    have hclose : ‖‖w‖⁻¹ • w - u₀‖ < 2 * δ' := by
      have h1 := norm_normalize_sub_le hu₀0 hw0
      rw [hu₀, inv_one, one_smul, div_one, norm_sub_rev] at h1
      rw [mem_ball_iff_norm'] at hw
      linarith
    have hδ1 : 2 * δ' ≤ δ := by
      have : δ' ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hδ2 : 2 * δ' ≤ ε₀ := by
      have : δ' ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    refine ⟨‖w‖⁻¹ • w, hu1, hclose.trans_le hδ1, ?_⟩
    refine hd.diff_scalar hE irr hu1 (ε₀ := ε₀ - ‖‖w‖⁻¹ • w - u₀‖) (e₀ := e₀)
      (by linarith) (fun u' h1 h2 => hconst u' h1 ?_) (fun v h => ?_)
    · have := norm_add_le (u' - ‖w‖⁻¹ • w) (‖w‖⁻¹ • w - u₀)
      rw [sub_add_sub_cancel] at this
      linarith
    · have e : (fun t => Cop q (ut (‖w‖⁻¹ • w) v t)) =
          fun t => F (‖w‖ • ut (‖w‖⁻¹ • w) v t) := by
        ext1 t
        rw [hF]
        beta_reduce
        rw [norm_smul, ut_norm h, mul_one, norm_norm, smul_smul, inv_mul_cancel₀ hwp.ne', one_smul]
      have h1 : HasDerivAt (fun t => ‖w‖ • ut (‖w‖⁻¹ • w) v t) (‖w‖ • v) 0 := by
        have h2 : HasDerivAt (fun t => ut (‖w‖⁻¹ • w) v t) _ 0 :=
          ((Real.hasDerivAt_cos 0).smul_const (‖w‖⁻¹ • w)).add
            ((Real.hasDerivAt_sin 0).smul_const v)
        exact (h2.const_smul ‖w‖).congr_deriv (by simp)
      have h3 : ‖w‖ • ut (‖w‖⁻¹ • w) v 0 = w := by
        rw [ut_zero, smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
      have h4 : HasFDerivAt F (fderiv ℝ F w) (‖w‖ • ut (‖w‖⁻¹ • w) v 0) := by
        rw [h3]; exact hwd'.hasFDerivAt
      rw [e]
      exact ⟨_, comp_curve h4 h1⟩
  -- the scalar points form a closed set
  exact hd.scal_closed hu₀ hdense

end Data

end SymmetricProjections
