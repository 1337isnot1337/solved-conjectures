import Conjectures.PartialCubeProfiles.Crit

/-! # The Euler equation of the minimiser -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The absolute value of a function of energy at most `D` is a profile of energy at most `D`. -/
lemma sq_prof (hd : 3 ≤ d) {u : Eu d → ℝ} {D : ℝ} (hm : Measurable u) (H : Hom u D) : ∃ h, Prof h D ∞ ∧ ∀ᵐ x, h x ^ 2 = u x ^ 2 := by
  have hwm : Measurable fun x => u x ^ 2 := hm.pow_const 2
  set m := volume.withDensity fun x => ENNReal.ofReal (u x ^ 2)
  have hmi : ∀ g : Eu d → ℝ, ∫ x, g x ∂m = ∫ x, g x * u x ^ 2 := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  obtain ⟨h, a1, a2, a3, -, -, a6⟩ := dual hd (m := m) (gA_nonneg D) (fun x R hR => by
      obtain ⟨i0, j0⟩ := H.ball hd x (show 0 < R by linarith)
      rw [withDensity_apply _ Metric.isOpen_ball.measurableSet, ← ofReal_integral_eq_lintegral_ofReal i0 (ae_of_all _ fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal j0) (D := D) fun φ hφ hc => by rw [hmi]; exact H.tst_le hd hφ hc
  refine ⟨h, ⟨a1, a2, a3, le_top⟩, ?_⟩
  have := (withDensity_eq_iff_of_sigmaFinite hwm.ennreal_ofReal.aemeasurable (a1.pow_const 2).ennreal_ofReal.aemeasurable).1 a6
  filter_upwards [this] with x hx
  exact ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 hx).symm

lemma inner_int {F G : Eu d → Eu d} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) : Integrable fun x => ⟪F x, G x⟫ := by
  have sq : ∀ {G : Eu d → Eu d}, MemLp G 2 volume → Integrable fun x => ‖G x‖ ^ 2 := fun h => (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  refine ((sq hF).add (sq hG)).mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (F x) (G x), sq_nonneg (‖F x‖ - ‖G x‖), sq_nonneg ‖F x‖, sq_nonneg ‖G x‖]

/-- The quadratic lower bound of `1 - e^(-κ a²)` with its tangent. -/
lemma gauss_tangent {κ : ℝ} (hκ : 0 ≤ κ) (a b : ℝ) :
    1 - Real.exp (-(κ * a ^ 2)) + 2 * κ * (a * Real.exp (-(κ * a ^ 2))) * b - 2 * κ * b ^ 2 ≤ 1 - Real.exp (-(κ * (a + b) ^ 2)) := by
  -- the function `g(y) = 2 κ y² - e^(-κ y²)` is convex
  let g : ℝ → ℝ := fun y => 2 * κ * y ^ 2 - Real.exp (-(κ * y ^ 2))
  let g' : ℝ → ℝ := fun y => 4 * κ * y + 2 * κ * y * Real.exp (-(κ * y ^ 2))
  have h0 : ∀ y, HasDerivAt (fun y : ℝ => Real.exp (-(κ * y ^ 2))) (Real.exp (-(κ * y ^ 2)) * -(κ * (2 * y))) y := fun y => by
    have a1 : HasDerivAt (fun y : ℝ => -(κ * y ^ 2)) (-(κ * (2 * y))) y := by simpa using ((hasDerivAt_pow 2 y).const_mul κ).fun_neg
    exact a1.exp
  have h1 : ∀ y, HasDerivAt g (g' y) y := fun y => by
    refine (((hasDerivAt_pow 2 y).const_mul (2 * κ)).fun_sub (h0 y)).congr_deriv ?_
    simp only [g']; push_cast; ring
  have h2 : ∀ y, HasDerivAt g' (4 * κ + (2 * κ * Real.exp (-(κ * y ^ 2)) + 2 * κ * y * (Real.exp (-(κ * y ^ 2)) * -(κ * (2 * y))))) y := fun y => by
    refine (((hasDerivAt_id' y).const_mul (4 * κ)).fun_add (((hasDerivAt_id' y).const_mul (2 * κ)).fun_mul (h0 y))).congr_deriv ?_
    ring
  have h3 : ∀ y, 0 ≤ 4 * κ + (2 * κ * Real.exp (-(κ * y ^ 2)) + 2 * κ * y * (Real.exp (-(κ * y ^ 2)) * -(κ * (2 * y)))) := fun y => by
    have b1 : κ * y ^ 2 * Real.exp (-(κ * y ^ 2)) ≤ 1 := by
      have := Real.add_one_le_exp (κ * y ^ 2)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have b2 := mul_le_mul_of_nonneg_left b1 hκ
    have b3 := mul_nonneg hκ (Real.exp_pos (-(κ * y ^ 2))).le
    nlinarith
  have hmono : Monotone g' := monotone_of_deriv_nonneg (fun y => (h2 y).differentiableAt) fun y => by rw [(h2 y).deriv]; exact h3 y
  have hcv : ConvexOn ℝ univ g := Monotone.convexOn_univ_of_deriv (fun y => (h1 y).differentiableAt) (by rw [show deriv g = g' from funext fun y => (h1 y).deriv]; exact hmono)
  have h4 : g a + g' a * b ≤ g (a + b) := by
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have := hcv.slope_le_of_hasDerivAt (mem_univ (a + b)) (mem_univ a) (by linarith) (h1 a)
      rw [slope_def_field, show a - (a + b) = -b by ring, div_le_iff₀ (by linarith)] at this; linarith
    · subst hb; simp
    · have := hcv.le_slope_of_hasDerivAt (mem_univ a) (mem_univ (a + b)) (by linarith) (h1 a)
      rw [slope_def_field, show a + b - a = b by ring, le_div_iff₀ hb] at this; linarith
  simp only [g, g'] at h4
  nlinarith

variable [NeZero d]

/-- The source `h e^(-h²/g)` of the Euler equation. -/
noncomputable def src (h : Eu d → ℝ) (x : Eu d) : ℝ := h x * Real.exp (-(ks d * h x ^ 2))

lemma Mini.signed (hd : 3 ≤ d) {p : ℝ} {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) {u : Eu d → ℝ} {D : ℝ} (hm : Measurable u) (hu : Hom u D)
    (hc : p * 2 ^ d ≤ cov 1 u) : 2 * d * I ≤ D := by
  have hd0 := d_pos (d := d)
  obtain ⟨v, v1, v2⟩ := sq_prof hd hm hu
  have e : cov 1 v = cov 1 u := integral_congr_ae (ae_restrict_of_ae (v2.mono fun x hx => by simp only [dens, hx]))
  have := H.min (D / (2 * d)) v ⟨by rw [show 2 * (d : ℝ) * (D / (2 * d)) = D by field_simp]; exact v1, e ▸ hc⟩
  rw [le_div_iff₀ (by positivity)] at this; linarith

omit [NeZero d] in
lemma cont_Qb {f : Eu d → ℝ} (hf : Continuous f) : IntegrableOn f (Qb d 1) := hf.continuousOn.integrableOn_compact (Qb_compact 1)

/-- **The Euler equation.** The minimiser without mass constraint satisfies `-Δh = C 1_Q h e^(-h²/g)` weakly, for a constant `C > 0`. -/
theorem euler (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : Eu d → ℝ, Smooth η → HasCompactSupport η → ∫ x, h x * -lap η x = C * ∫ x in Qb d 1, src h x * η x := by
  have hd0 := d_pos (d := d)
  have hκ := ks_pos (d := d) hd
  have hI := H.cvr.pos hd hp
  obtain ⟨h1, G, h2, h3, h4⟩ := H.cvr.pr.hom
  have hhm := H.cvr.pr.meas
  set Q := Qb d 1
  have sq : ∀ {G : Eu d → Eu d}, MemLp G 2 volume → Integrable fun x => ‖G x‖ ^ 2 := fun h => (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  set D₀ := ∫ x, ‖G x‖ ^ 2
  have hD : D₀ = 2 * d * I := le_antisymm h4 (H.signed hd hhm ⟨h1, G, h2, h3, le_rfl⟩ H.cvr.cv)
  have hD0 : 0 < D₀ := by rw [hD]; positivity
  have hQm : MeasurableSet Q := (Qb_closed 1).measurableSet
  have ih : IntegrableOn (fun x => h x ^ 2) Q := by
    obtain ⟨i, -⟩ := H.cvr.pr.hom.ball hd 0 (show 0 < (d : ℝ) + 1 by positivity)
    refine i.mono_set fun x hx => ?_
    rw [mem_ball_zero_iff]; have := Qb_norm zero_le_one hx; linarith
  have hsm : Measurable (src h) := hhm.mul (Real.measurable_exp.comp ((hhm.pow_const 2).const_mul _).neg)
  have hs0 : ∀ x, 0 ≤ src h x := fun x => mul_nonneg (H.cvr.pr.nonneg x) (Real.exp_pos _).le
  have hs1 : ∀ x, src h x ≤ h x := fun x => mul_le_of_le_one_right (H.cvr.pr.nonneg x) (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hκ.le (sq_nonneg (h x))]))
  -- the derivative of the coverage
  let A : (Eu d → ℝ) → ℝ := fun v => ∫ x in Q, src h x * v x
  have hA0 : 0 < A h := by
    refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hs0 x) (H.cvr.pr.nonneg x)) (ih.mono' (hsm.mul hhm).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hs0 x) (H.cvr.pr.nonneg x)), _root_.sq]; exact mul_le_mul_of_nonneg_right (hs1 x) (H.cvr.pr.nonneg x)))).2 ?_
    by_contra hz
    have h5 : ∀ᵐ x ∂(volume.restrict Q), dens h x = 0 := by
      have := measure_eq_zero_iff_ae_notMem.1 (not_lt.1 hz |>.antisymm bot_le)
      filter_upwards [this] with x hx
      have h6 : h x = 0 := by
        by_contra hne
        exact hx (mul_ne_zero (mul_ne_zero hne (Real.exp_pos _).ne') hne)
      simp [dens, h6]
    have h6 : cov 1 h = 0 := (integral_congr_ae h5).trans (integral_zero _ _)
    have := H.cvr.cv
    rw [h6] at this
    have : 0 < p * 2 ^ d := by positivity
    linarith
  -- one inequality for every direction
  have key : ∀ η : Eu d → ℝ, Smooth η → HasCompactSupport η → D₀ / A h * A η ≤ ∑ i, ∫ x, G x i * pd i η x := by
    intro η hη hc
    set L := ∑ i, ∫ x, G x i * pd i η x
    have hgη : MemLp (grad η) 2 volume := memLp_of_sq (grad_cont hη).aestronglyMeasurable (by
      simpa only [norm_grad_sq] using (gsq_cont hη).integrable_of_hasCompactSupport (gsq_supp hc))
    have iη : IntegrableOn (fun x => η x ^ 2) Q := cont_Qb (hη.continuous.pow 2)
    have isη : IntegrableOn (fun x => src h x * η x) Q := by
      refine (ih.add iη).mono' (hsm.mul hη.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs0 x), Pi.add_apply]
      have := mul_le_mul_of_nonneg_right (hs1 x) (abs_nonneg (η x))
      nlinarith [sq_nonneg (h x - |η x|), sq_abs (η x), sq_nonneg (h x), sq_nonneg (η x)]
    have ish : IntegrableOn (fun x => src h x * h x) Q := ih.mono' (hsm.mul hhm).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hs0 x) (H.cvr.pr.nonneg x)), _root_.sq]; exact mul_le_mul_of_nonneg_right (hs1 x) (H.cvr.pr.nonneg x))
    have hin : ∫ x, ⟪G x, grad η x⟫ = L := by
      have e1 : ∀ x, ⟪G x, grad η x⟫ = ∑ i, G x i * pd i η x := fun x => by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [grad_apply, mul_comm]
      simp only [e1]
      refine integral_finsetSum _ fun i _ => ?_
      have h1 : MemLp (fun x => G x i) 2 volume := (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).comp_memLp' h2
      have h2 : MemLp (fun x => pd i η x) 2 volume := (pd_smooth hη i).continuous.memLp_of_hasCompactSupport (pd_supp hc i)
      exact h1.integrable_mul h2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / D₀
    have hδ : 0 < δ := by positivity
    obtain ⟨β, hβ⟩ : ∃ β, β = A η / A h - δ := ⟨_, rfl⟩
    -- the direction `v = η - β h`
    set v : Eu d → ℝ := fun x => η x - β * h x with hv
    have hAv : A v = δ * A h := by
      have e1 : ∀ x, src h x * v x = src h x * η x - β * (src h x * h x) := fun x => by simp only [hv]; ring
      simp only [A, e1]
      rw [integral_sub isη (ish.const_mul _), integral_const_mul]
      change A η - β * A h = δ * A h
      rw [hβ]; field_simp; ring
    have iv : IntegrableOn (fun x => v x ^ 2) Q := by
      refine ((iη.const_mul 2).add (ih.const_mul (2 * β ^ 2))).mono' ((hη.continuous.measurable.sub (hhm.const_mul β)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; simp only [hv]; nlinarith [sq_nonneg (η x + β * h x)]
    have isv : IntegrableOn (fun x => src h x * v x) Q := by
      have := isη.sub (ish.const_mul β)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, hv]; ring
    set B := ∫ x in Q, v x ^ 2
    set E := ∫ x, ‖grad η x - β • G x‖ ^ 2
    have hGv : MemLp (fun x => grad η x - β • G x) 2 volume := hgη.sub (h2.const_smul β)
    have hLv : ∫ x, ⟪G x, grad η x - β • G x⟫ = L - β * D₀ := by
      have e1 : ∀ x, ⟪G x, grad η x - β • G x⟫ = ⟪G x, grad η x⟫ - β * ‖G x‖ ^ 2 := fun x => by rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [e1]
      rw [integral_sub (inner_int h2 hgη) ((sq h2).const_mul _), integral_const_mul, hin]
    have step : ∀ s : ℝ, 0 < s → s * B ≤ δ * A h → 0 ≤ 2 * (L - β * D₀) + s * E := by
      intro s hs hsB
      have c1 : cov 1 h + 2 * ks d * (s * A v) - 2 * ks d * (s ^ 2 * B) ≤ cov 1 (fun x => h x + s * v x) := by
        have i1 := dens_int H.cvr.pr.hom.meas 1
        have i2 : IntegrableOn (fun x => 2 * ks d * (s * (src h x * v x))) Q := (isv.const_mul s).const_mul _
        have i3 : IntegrableOn (fun x => 2 * ks d * (s ^ 2 * v x ^ 2)) Q := (iv.const_mul _).const_mul _
        have i12 : IntegrableOn (fun x => dens h x + 2 * ks d * (s * (src h x * v x))) Q := i1.add i2
        have hmu : AEStronglyMeasurable (fun x => h x + s * v x) volume := (hhm.add ((hη.continuous.measurable.sub (hhm.const_mul β)).const_mul s)).aestronglyMeasurable
        calc _ = ∫ x in Q, (dens h x + 2 * ks d * (s * (src h x * v x)) - 2 * ks d * (s ^ 2 * v x ^ 2)) := by
              rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; rfl
          _ ≤ _ := by
              refine integral_mono (i12.sub i3) (dens_int hmu 1) fun x => ?_
              have := gauss_tangent hκ.le (h x) (s * v x)
              simp only [dens, src]; refine le_trans (le_of_eq ?_) this; ring
      have c2 : p * 2 ^ d ≤ cov 1 (fun x => h x + s * v x) := by
        refine H.cvr.cv.trans (le_trans ?_ c1)
        rw [hAv]
        have := mul_le_mul_of_nonneg_left hsB (show 0 ≤ 2 * ks d * s by positivity)
        nlinarith
      have e2 : (fun x => h x + s * v x) = fun x => (1 - s * β) * h x + s * η x := by funext x; simp only [hv]; ring
      have hηH : Hom η (∫ x, gsq η x) := ⟨hη.continuous.memLp_of_hasCompactSupport hc, grad η, hgη, wg_smooth hη, by simp only [norm_grad_sq]; exact le_rfl⟩
      have w := (h3.const_mul (1 - s * β)).add hd (H.cvr.pr.hom.const_mul (1 - s * β)) (hηH.const_mul s) (h2.const_smul (1 - s * β)) (hgη.const_smul s) ((wg_smooth hη).const_mul s)
      have c3 : Hom (fun x => h x + s * v x) (∫ x, ‖G x + s • (grad η x - β • G x)‖ ^ 2) := by
        refine ⟨?_, _, h2.add (hGv.const_smul s), ?_, le_rfl⟩
        · rw [e2]; exact (h1.const_mul _).add ((hη.continuous.memLp_of_hasCompactSupport hc).const_mul s)
        · rw [e2]
          have e3 : (fun x => G x + s • (grad η x - β • G x)) = fun x => (1 - s * β) • G x + s • grad η x := by
            funext x; rw [smul_sub, sub_smul, one_smul, mul_smul]; abel
          have e4 : (fun x => G x + (s • fun x => grad η x - β • G x) x) = fun x => G x + s • (grad η x - β • G x) := rfl
          change WG _ (fun x => G x + s • (grad η x - β • G x))
          rw [e3]; exact w
      have c4 := H.signed hd (hhm.add ((hη.continuous.measurable.sub (hhm.const_mul β)).const_mul s)) c3 c2
      have e5 : ∫ x, ‖G x + s • (grad η x - β • G x)‖ ^ 2 = D₀ + 2 * s * (L - β * D₀) + s ^ 2 * E := by
        have e6 : ∀ x, ‖G x + s • (grad η x - β • G x)‖ ^ 2 = ‖G x‖ ^ 2 + 2 * s * ⟪G x, grad η x - β • G x⟫ + s ^ 2 * ‖grad η x - β • G x‖ ^ 2 := fun x => by
          rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
        have j1 := (inner_int h2 hGv).const_mul (2 * s)
        have j12 : Integrable fun x => ‖G x‖ ^ 2 + 2 * s * ⟪G x, grad η x - β • G x⟫ := (sq h2).add j1
        simp only [e6]
        rw [integral_add j12 ((sq hGv).const_mul _), integral_add (sq h2) j1, integral_const_mul, integral_const_mul, hLv]
      rw [e5, ← hD] at c4
      have : 0 ≤ s * (2 * (L - β * D₀) + s * E) := by linarith
      exact nonneg_of_mul_nonneg_right this hs
    have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
    have hE : 0 ≤ E := integral_nonneg fun x => by positivity
    have hlim : 0 ≤ L - β * D₀ := by
      by_contra hneg; push Not at hneg
      set s := min (δ * A h / (B + 1)) (-(L - β * D₀) / (E + 1))
      have hs : 0 < s := lt_min (by positivity) (div_pos (by linarith) (by positivity))
      have a1 := min_le_left (δ * A h / (B + 1)) (-(L - β * D₀) / (E + 1))
      have a2 := min_le_right (δ * A h / (B + 1)) (-(L - β * D₀) / (E + 1))
      rw [le_div_iff₀ (by positivity)] at a1 a2
      have := step s hs (by nlinarith)
      nlinarith
    have e7 : β * D₀ = D₀ / A h * A η - ε := by rw [hβ]; simp only [δ]; field_simp
    linarith
  refine ⟨D₀ / A h, by positivity, fun η hη hc => ?_⟩
  have a1 := key η hη hc
  have hn : Smooth fun x => -η x := hη.neg
  have a2 := key (fun x => -η x) hn hc.neg
  have e1 : A (fun x => -η x) = -A η := by simp only [A, mul_neg, integral_neg]
  have e2 : ∀ i x, pd i (fun x => -η x) x = -pd i η x := fun i x => by simp only [pd, fderiv_fun_neg]; rfl
  simp only [e1, e2, mul_neg, integral_neg, Finset.sum_neg_distrib] at a2
  have a3 : ∑ i, ∫ x, G x i * pd i η x = D₀ / A h * A η := le_antisymm (by linarith) a1
  refine Eq.trans ?_ a3
  have hl := H.cvr.pr.hom.locInt hd
  have e3 : ∀ x, h x * -lap η x = ∑ i, -(h x * pd i (pd i η) x) := fun x => by rw [lap, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  simp only [e3]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_neg, h3 i _ (pd_smooth hη i) (pd_supp hc i), neg_neg]
  · have := hl.integrable_smul_left_of_hasCompactSupport (pd_smooth (pd_smooth hη i) i).continuous (pd_supp (pd_supp hc i) i)
    exact (this.congr (ae_of_all _ fun x => by simp [mul_comm])).neg

end PartialCubeProfiles
