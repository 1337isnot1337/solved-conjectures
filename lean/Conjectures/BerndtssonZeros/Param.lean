import Conjectures.BerndtssonZeros.Defs
import Conjectures.BerndtssonZeros.OneVar
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Averages over real directions

Integrals `∫ χ(x) u(p(x) + s v(x) + t w(x)) dx` as functions of `s` and `t`, integration by parts
in `x`, and an estimate for functions whose second derivative is bounded from above.
-/

open MeasureTheory Set Filter Topology Metric

namespace BerndtssonZeros

variable {n : ℕ}

/-- The map `x ↦ ζ x` from `ℝⁿ` to `ℂⁿ`. -/
noncomputable def cm (ζ : ℂ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.lsmul ℝ ℂ ζ : ℂ →L[ℝ] ℂ).comp Complex.ofRealCLM).comp
      (ContinuousLinearMap.proj i)

@[simp] lemma cm_apply (ζ : ℂ) (x : Fin n → ℝ) (i : Fin n) : cm ζ x i = ζ * x i := by simp [cm]

lemma cm_add_left (ζ ξ : ℂ) (x : Fin n → ℝ) : cm (ζ + ξ) x = cm ζ x + cm ξ x := by
  ext i; simp [add_mul]

lemma cm_I_smul (ζ : ℂ) (x : Fin n → ℝ) : Complex.I • cm ζ x = cm (Complex.I * ζ) x := by
  ext i; simp [mul_assoc]

lemma cm_real_smul (r : ℝ) (ζ : ℂ) (x : Fin n → ℝ) : r • cm ζ x = cm (r * ζ) x := by
  ext i; simp [mul_assoc]

lemma reV_add (z w : Fin n → ℂ) : reV (z + w) = reV z + reV w := by ext i; simp [reV]
lemma reV_cm (ζ : ℂ) (x : Fin n → ℝ) : reV (cm ζ x) = ζ.re • x := by ext i; simp [reV]

section param

variable {χ : (Fin n → ℝ) → ℝ}

lemma integrable_cutoff (hχ : Continuous χ) (hc : HasCompactSupport χ) {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) : Integrable fun x => χ x * f x :=
  (hχ.mul hf).integrable_of_hasCompactSupport hc.mul_right

lemma continuous_cutoff_integral {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {f : P → (Fin n → ℝ) → ℝ} (hf : Continuous fun q : P × (Fin n → ℝ) => f q.1 q.2) :
    Continuous fun p => ∫ x, χ x * f p x := by
  have h : ∀ p, ∫ x, χ x * f p x = ∫ x in tsupport χ, χ x * f p x := fun p => by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  simp_rw [h]
  exact continuous_parametric_integral_of_continuous (f := fun p x => χ x * f p x)
    ((hχ.comp continuous_snd).mul hf) hc

lemma hasDerivAt_cutoff_integral (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {f f' : ℝ → (Fin n → ℝ) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf' : Continuous fun q : ℝ × (Fin n → ℝ) => f' q.1 q.2)
    (hd : ∀ t x, HasDerivAt (fun t => f t x) (f' t x) t) (t : ℝ) :
    HasDerivAt (fun t => ∫ x, χ x * f t x) (∫ x, χ x * f' t x) t := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hc).exists_bound_of_continuousOn
    hf'.continuousOn
  have hf1 : ∀ t, Continuous (f' t) := fun t => hf'.comp (by fun_prop : Continuous fun x => (t, x))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => ‖χ x‖ * M)
    (s := Icc (t - 1) (t + 1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hχ.mul (hf s)).aestronglyMeasurable)
    (integrable_cutoff hχ hc (hf t)) (hχ.mul (hf1 t)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => ?_) ?_
    (Eventually.of_forall fun x s _ => (hd s x).const_mul (χ x))).2
  · rw [norm_mul]
    by_cases hx : x ∈ tsupport χ
    · gcongr; exact hM (s, x) ⟨hs, hx⟩
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (hχ.norm.mul continuous_const).integrable_of_hasCompactSupport hc.norm.mul_right

lemma hasDerivAt_line {u : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 1 u) (p v : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u (p + t • v)) (fderiv ℝ u (p + t • v) v) t := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  exact ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t h1

lemma fderiv_fderiv_apply {u : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) (z v w : Fin n → ℂ) :
    fderiv ℝ (fun z => fderiv ℝ u z v) z w = fderiv ℝ (fderiv ℝ u) z w v := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have := ((h1.differentiable one_ne_zero z).hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  rw [this]; simp

lemma contDiff_fderiv_apply {u : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) (v : Fin n → ℂ) :
    ContDiff ℝ 1 fun z => fderiv ℝ u z v :=
  (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

lemma hasDerivAt_line2 {u : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) (p v w : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (p + t • v) w)
      (fderiv ℝ (fderiv ℝ u) (p + t • v) v w) t := by
  have := hasDerivAt_line (contDiff_fderiv_apply hu w) p v t
  rwa [fderiv_fderiv_apply hu] at this

lemma continuous_fd {u : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (fderiv ℝ u) :=
  hu.continuous_fderiv (by norm_num)

lemma continuous_fd2 {u : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fderiv ℝ (fderiv ℝ u)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact h1.continuous_fderiv one_ne_zero

/-- An average of `u` over a family of real planes, as a function of two real variables. -/
noncomputable def pav (χ : (Fin n → ℝ) → ℝ) (u : (Fin n → ℂ) → ℝ)
    (p v w : (Fin n → ℝ) → Fin n → ℂ) (s t : ℝ) : ℝ := ∫ x, χ x * u (p x + s • v x + t • w x)

lemma pav_C2 (hχ : Continuous χ) (hc : HasCompactSupport χ) {u : (Fin n → ℂ) → ℝ}
    (hu : ContDiff ℝ 2 u) {p v w : (Fin n → ℝ) → Fin n → ℂ} (hp : Continuous p) (hv : Continuous v)
    (hw : Continuous w) :
    C2 (pav χ u p v w)
      (fun s t => ∫ x, χ x * fderiv ℝ u (p x + s • v x + t • w x) (v x))
      (fun s t => ∫ x, χ x * fderiv ℝ (fderiv ℝ u) (p x + s • v x + t • w x) (v x) (v x))
      (fun s t => ∫ x, χ x * fderiv ℝ u (p x + s • v x + t • w x) (w x))
      (fun s t => ∫ x, χ x * fderiv ℝ (fderiv ℝ u) (p x + s • v x + t • w x) (w x) (w x)) := by
  have c0 := hu.continuous
  have c1 := continuous_fd hu
  have c2 := continuous_fd2 hu
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have e1 : ∀ (s t : ℝ) x, p x + s • v x + t • w x = (p x + t • w x) + s • v x := fun s t x => by
    abel
  constructor
  · intro s t
    refine hasDerivAt_cutoff_integral (f := fun s x => u (p x + s • v x + t • w x))
      (f' := fun s x => fderiv ℝ u (p x + s • v x + t • w x) (v x)) hχ hc (fun s => by fun_prop)
      (by fun_prop) (fun s x => ?_) s
    simp only [e1]; exact hasDerivAt_line hu1 _ _ _
  · intro s t
    refine hasDerivAt_cutoff_integral (f := fun s x => fderiv ℝ u (p x + s • v x + t • w x) (v x))
      (f' := fun s x => fderiv ℝ (fderiv ℝ u) (p x + s • v x + t • w x) (v x) (v x)) hχ hc
      (fun s => by fun_prop) (by fun_prop) (fun s x => ?_) s
    simp only [e1]; exact hasDerivAt_line2 hu _ _ _ _
  · intro s t
    exact hasDerivAt_cutoff_integral (f := fun t x => u (p x + s • v x + t • w x))
      (f' := fun t x => fderiv ℝ u (p x + s • v x + t • w x) (w x)) hχ hc (fun s => by fun_prop)
      (by fun_prop) (fun t x => hasDerivAt_line hu1 _ _ _) t
  · intro s t
    exact hasDerivAt_cutoff_integral (f := fun t x => fderiv ℝ u (p x + s • v x + t • w x) (w x))
      (f' := fun t x => fderiv ℝ (fderiv ℝ u) (p x + s • v x + t • w x) (w x) (w x)) hχ hc
      (fun s => by fun_prop) (by fun_prop) (fun t x => hasDerivAt_line2 hu _ _ _ _) t
  · exact continuous_cutoff_integral (f := fun (q : ℝ × ℝ) x => u (p x + q.1 • v x + q.2 • w x))
      hχ hc (by fun_prop)
  · exact continuous_cutoff_integral
      (f := fun (q : ℝ × ℝ) x => fderiv ℝ u (p x + q.1 • v x + q.2 • w x) (v x)) hχ hc (by fun_prop)
  · exact continuous_cutoff_integral (f := fun (q : ℝ × ℝ) x =>
      fderiv ℝ (fderiv ℝ u) (p x + q.1 • v x + q.2 • w x) (v x) (v x)) hχ hc (by fun_prop)
  · exact continuous_cutoff_integral
      (f := fun (q : ℝ × ℝ) x => fderiv ℝ u (p x + q.1 • v x + q.2 • w x) (w x)) hχ hc (by fun_prop)
  · exact continuous_cutoff_integral (f := fun (q : ℝ × ℝ) x =>
      fderiv ℝ (fderiv ℝ u) (p x + q.1 • v x + q.2 • w x) (w x) (w x)) hχ hc (by fun_prop)

/-- Integration by parts in the real variable `x`. -/
lemma parts_x (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) {g : (Fin n → ℂ) → ℝ}
    (hg : ContDiff ℝ 1 g) (ζ : ℂ) (c : Fin n → ℂ) (h : Fin n → ℝ) :
    ∫ x, χ x * fderiv ℝ g (cm ζ x + c) (cm ζ h) = -∫ x, fderiv ℝ χ x h * g (cm ζ x + c) := by
  have hg1 : ∀ x : Fin n → ℝ, HasFDerivAt (fun x => g (cm ζ x + c))
      ((fderiv ℝ g (cm ζ x + c)).comp (cm ζ)) x := fun x =>
    ((hg.differentiable one_ne_zero _).hasFDerivAt).comp x ((cm ζ).hasFDerivAt.add_const c)
  have c0 := hg.continuous
  have c1 := hg.continuous_fderiv one_ne_zero
  have c2 := hχ.continuous_fderiv one_ne_zero
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := χ)
    (g := fun x => g (cm ζ x + c)) (v := h)
    (((c2.clm_apply continuous_const).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ h).mul_right)) (by
      simp only [(hg1 _).fderiv]
      exact integrable_cutoff hχ.continuous hc (by
        simp only [ContinuousLinearMap.comp_apply]; fun_prop))
    (integrable_cutoff hχ.continuous hc (by fun_prop))
    (fun x _ => hχ.differentiable one_ne_zero x) (fun x _ => (hg1 x).differentiableAt)
  simpa only [(hg1 _).fderiv, ContinuousLinearMap.comp_apply] using this

end param

/-- A nonnegative function on `[-η, η]` with an upper bound for its second derivative. -/
lemma semiconcave_bound {f f' f'' g : ℝ → ℝ} {η I : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x) (cf : Continuous f'')
    (cg : Continuous g) (h0 : ∀ x ∈ Icc (-η) η, 0 ≤ f x) (h1 : ∀ x ∈ Icc (-η) η, f x ≤ g x)
    (h2 : ∀ x ∈ Icc (-η) η, f'' x ≤ g x) (h3 : ∫ x in (-η)..η, g x ≤ η * I) :
    ∀ b ∈ Icc (-(η / 2)) (η / 2), f b ≤ 100 * I ∧ |f' b| ≤ 50 * I / η := by
  have cf0 : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have cf1 : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have i : ∀ {g : ℝ → ℝ} {a b : ℝ}, Continuous g → IntervalIntegrable g volume a b :=
    fun h => h.intervalIntegrable _ _
  have hg0 : ∀ x ∈ Icc (-η) η, 0 ≤ g x := fun x hx => (h0 x hx).trans (h1 x hx)
  have sub : ∀ a b, -η ≤ a → a ≤ b → b ≤ η → ∫ x in a..b, g x ≤ η * I := fun a b ha hab hb => by
    refine le_trans (intervalIntegral.integral_mono_interval ha hab hb ?_ (i cg)) h3
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun x hx => hg0 x (Ioc_subset_Icc_self hx))
  have hI : 0 ≤ I := by
    have := (intervalIntegral.integral_nonneg (by linarith) hg0).trans h3
    exact nonneg_of_mul_nonneg_right this hη
  -- a point with a small value in every interval of length `η / 6`
  have small : ∀ a, -η ≤ a → a + η / 6 ≤ η → ∃ c ∈ Icc a (a + η / 6), f c ≤ 6 * I := by
    intro a ha hb
    by_contra! hcon
    have l1 : ∫ _ in a..(a + η / 6), 6 * I < ∫ x in a..(a + η / 6), g x := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
        continuousOn_const cg.continuousOn (fun x hx => ?_) ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩
      · have hx' : x ∈ Icc a (a + η / 6) := Ioc_subset_Icc_self hx
        exact (hcon x hx').le.trans (h1 x ⟨ha.trans hx'.1, hx'.2.trans hb⟩)
      · exact (hcon a ⟨le_rfl, by linarith⟩).trans_le (h1 a ⟨ha, by linarith⟩)
    have := sub a (a + η / 6) ha (by linarith) hb
    simp at l1
    linarith
  have diff : ∀ a b, -η ≤ a → a ≤ b → b ≤ η → f' b - f' a ≤ I := fun a b ha hab hb => by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf' x) (i cf)]
    calc ∫ x in a..b, f'' x ≤ ∫ x in a..b, g x :=
          intervalIntegral.integral_mono_on hab (i cf) (i cg) fun x hx =>
            h2 x ⟨ha.trans hx.1, hx.2.trans hb⟩
      _ ≤ η * I := sub a b ha hab hb
      _ ≤ 1 * I := by gcongr
      _ = I := one_mul I
  have hdiv : I ≤ I / η := by rw [le_div_iff₀ hη]; nlinarith
  obtain ⟨c1, hc1, v1⟩ := small (-η) le_rfl (by linarith)
  obtain ⟨c2, hc2, v2⟩ := small (-(2 * η / 3)) (by linarith) (by linarith)
  obtain ⟨c3, hc3, v3⟩ := small (2 * η / 3 - η / 6) (by linarith) (by linarith)
  obtain ⟨c4, hc4, v4⟩ := small (η - η / 6) (by linarith) (by linarith)
  obtain ⟨d1, hd1, e1⟩ := exists_hasDerivAt_eq_slope f f' (show c1 < c2 by linarith [hc1.2, hc2.1])
    cf0.continuousOn fun x _ => hf x
  obtain ⟨d2, hd2, e2⟩ := exists_hasDerivAt_eq_slope f f' (show c3 < c4 by linarith [hc3.2, hc4.1])
    cf0.continuousOn fun x _ => hf x
  have up : f' d1 ≤ 36 * (I / η) := by
    rw [e1, div_le_iff₀ (by linarith [hc1.2, hc2.1])]
    have h5 := h0 c1 ⟨hc1.1, by linarith [hc1.2]⟩
    have h6 : 36 * (I / η) * (η / 6) = 6 * I := by field_simp; ring
    have h7 : η / 6 ≤ c2 - c1 := by linarith [hc1.2, hc2.1]
    have h8 : 0 ≤ 36 * (I / η) := by positivity
    nlinarith
  have lo : -(36 * (I / η)) ≤ f' d2 := by
    rw [e2, le_div_iff₀ (by linarith [hc3.2, hc4.1])]
    have h5 := h0 c4 ⟨by linarith [hc4.1], by linarith [hc4.2]⟩
    have h6 : 36 * (I / η) * (η / 6) = 6 * I := by field_simp; ring
    have h7 : η / 6 ≤ c4 - c3 := by linarith [hc3.2, hc4.1]
    have h8 : 0 ≤ 36 * (I / η) := by positivity
    nlinarith
  have up' : ∀ b, d1 ≤ b → b ≤ η → f' b ≤ 37 * (I / η) := fun b h h' => by
    linarith [diff d1 b (by linarith [hd1.1, hc1.1]) h h']
  intro b hb
  have hd : d1 ≤ b := by linarith [hd1.2, hc2.2, hb.1]
  have hd' : b ≤ d2 := by linarith [hd2.1, hc3.1, hb.2]
  have l2 : -(37 * (I / η)) ≤ f' b := by
    linarith [diff b d2 (by linarith [hb.1]) hd' (by linarith [hd2.2, hc4.2])]
  refine ⟨?_, ?_⟩
  · have hcb : c2 ≤ b := by linarith [hc2.2, hb.1]
    have : f b - f c2 ≤ 37 * (I / η) * (b - c2) := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (i cf1)]
      calc ∫ x in c2..b, f' x ≤ ∫ _ in c2..b, 37 * (I / η) :=
            intervalIntegral.integral_mono_on hcb (i cf1) (by simp) fun x hx =>
              up' x (by linarith [hd1.2, hx.1]) (by linarith [hx.2, hb.2])
        _ = _ := by simp; ring
    have h9 : 37 * (I / η) * (b - c2) ≤ 37 * (I / η) * (3 / 2 * η) := by
      gcongr; linarith [hb.2, hc2.1]
    have h10 : 37 * (I / η) * (3 / 2 * η) = 111 / 2 * I := by field_simp; ring
    linarith
  · rw [abs_le, mul_div_assoc]
    have := up' b hd (by linarith [hb.2])
    have : 0 ≤ I / η := by positivity
    constructor <;> linarith

end BerndtssonZeros
