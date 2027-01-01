import Conjectures.BerndtssonZeros.Semiconvex

/-!
# The dyadic iteration

For a smooth plurisubharmonic function `u ≤ 0` in the tube over a cone we compare the averages of
`u` at the scales `2ᵏ`. The half-disc averages increase with `k`, and their increments `aₖ` are
summable. They control the symmetric second differences of the averages in the imaginary
directions.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped ContDiff

namespace BerndtssonZeros

variable {n : ℕ} {u : (Fin n → ℂ) → ℝ} {x₀ : Fin n → ℝ} {ρ : ℝ} {η : (Fin n → ℝ) → ℝ}

/-- Nonnegative weights with support near `x₀`. -/
structure Wt (x₀ : Fin n → ℝ) (ρ : ℝ) (η : (Fin n → ℝ) → ℝ) : Prop where
  cont : Continuous η
  nonneg : ∀ x, 0 ≤ η x
  supp : ∀ x, η x ≠ 0 → dist x x₀ ≤ 3 * ρ

lemma Wt.compact (hη : Wt x₀ ρ η) : HasCompactSupport η :=
  HasCompactSupport.intro (isCompact_closedBall x₀ (3 * ρ)) fun x hx => by
    by_contra h; exact hx (hη.supp x h)

lemma wt_ct (hρ : 0 < ρ) : Wt x₀ ρ (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) :=
  ⟨continuous_ct, fun _ => ct_nonneg, fun _ hx => (ct_dist (by linarith) hx).trans (by linarith)⟩

/-- The averages `∫ η(x) u((s + iτ)x + iy) dx`. -/
noncomputable def PP (η : (Fin n → ℝ) → ℝ) (u : (Fin n → ℂ) → ℝ) (y : Fin n → ℝ) : ℝ → ℝ → ℝ :=
  pav η u (fun _ => cm Complex.I y) (cm 1) (cm Complex.I)

/-- The Laplacian of `PP η u y`. -/
noncomputable def LL (η : (Fin n → ℝ) → ℝ) (u : (Fin n → ℂ) → ℝ) (y : Fin n → ℝ) (s t : ℝ) : ℝ :=
  (∫ x, η x * fderiv ℝ (fderiv ℝ u) (cm Complex.I y + s • cm 1 x + t • cm Complex.I x)
    (cm 1 x) (cm 1 x)) +
  ∫ x, η x * fderiv ℝ (fderiv ℝ u) (cm Complex.I y + s • cm 1 x + t • cm Complex.I x)
    (cm Complex.I x) (cm Complex.I x)

lemma PP_C2 (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    ∃ Fs Fss Ft Ftt, C2 (PP η u y) Fs Fss Ft Ftt ∧ ∀ s t, Fss s t + Ftt s t = LL η u y s t :=
  ⟨_, _, _, _, pav_C2 hη.cont hη.compact hu.c2 continuous_const (cm 1).continuous
    (cm Complex.I).continuous, fun _ _ => rfl⟩

lemma point_eq (y x : Fin n → ℝ) (s t : ℝ) : cm Complex.I y + s • cm 1 x + t • cm Complex.I x =
    cm ((s : ℂ) + t * Complex.I) x + cm Complex.I y := by
  ext i; simp; ring

lemma reV_point (y x : Fin n → ℝ) (s t : ℝ) :
    reV (cm Complex.I y + s • cm 1 x + t • cm Complex.I x) = s • x := by
  ext i; simp [reV]

lemma continuous_PP (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    Continuous fun p : ℝ × ℝ => PP η u y p.1 p.2 := by
  obtain ⟨_, _, _, _, h, _⟩ := PP_C2 hη hu y
  exact h.c

lemma continuous_LL (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    Continuous fun p : ℝ × ℝ => LL η u y p.1 p.2 := by
  obtain ⟨_, _, _, _, h, e⟩ := PP_C2 hη hu y
  simp_rw [← e]; exact h.css.add h.ctt

lemma PP_nonpos (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    PP η u y s t ≤ 0 := by
  refine integral_nonpos fun x => ?_
  by_cases hx : η x = 0
  · simp [hx]
  exact mul_nonpos_of_nonneg_of_nonpos (hη.nonneg x)
    (hu.nonpos _ s x (hη.supp x hx) hs (reV_point y x s t))

lemma LL_nonneg (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    0 ≤ LL η u y s t := by
  have c2 := continuous_fd2 hu.c2
  rw [LL, ← integral_add (integrable_cutoff hη.cont hη.compact (by fun_prop))
    (integrable_cutoff hη.cont hη.compact (by fun_prop))]
  refine integral_nonneg fun x => ?_
  by_cases hx : η x = 0
  · simp [hx]
  have := hu.psh _ s x (hη.supp x hx) hs (reV_point y x s t) (cm 1 x)
  rw [levi, cm_I_smul, mul_one] at this
  simp only [Pi.zero_apply, ← mul_add]
  exact mul_nonneg (hη.nonneg x) this

/-- The dilation `u(2z)/2`. -/
noncomputable def dil (u : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ := u ((2 : ℝ) • z) / 2

lemma dil_fd2 (hu : ContDiff ℝ 2 u) (z v w : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ (dil u)) z v w = 2 * fderiv ℝ (fderiv ℝ u) ((2 : ℝ) • z) v w := by
  have h1 : fderiv ℝ (dil u) = fun z => fderiv ℝ u ((2 : ℝ) • z) := by
    ext1 z
    have h := ((hu.differentiable two_ne_zero ((2 : ℝ) • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (2 : ℝ))).mul_const (1/2 : ℝ)
    have h2 : dil u = fun z => u ((2 : ℝ) • z) * (1/2) := by
      ext z; rw [dil]; ring
    rw [h2, HasFDerivAt.fderiv (f := fun z => u ((2 : ℝ) • z) * (1/2)) h]; ext v; simp
  have h3 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h := (h3.differentiable one_ne_zero ((2 : ℝ) • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (2 : ℝ))
  rw [h1, HasFDerivAt.fderiv (f := fun z => fderiv ℝ u ((2 : ℝ) • z)) h]; simp

lemma Good.dil (hu : Good u x₀ ρ) : Good (dil u) x₀ ρ := by
  have e : ∀ z : Fin n → ℂ, ∀ s : ℝ, ∀ x, reV z = s • x → reV ((2 : ℝ) • z) = (2 * s) • x := by
    intro z s x h
    rw [mul_smul, ← h]; ext i; simp [reV]
  refine ⟨(hu.c2.comp (contDiff_const_smul (2 : ℝ))).div_const 2, fun z s x hx hs h => ?_,
    fun z s x hx hs h w => ?_⟩
  · have := hu.nonpos _ _ x hx (by positivity : (0:ℝ) ≤ 2 * s) (e z s x h)
    unfold BerndtssonZeros.dil; linarith
  · have := hu.psh _ _ x hx (by positivity : (0:ℝ) ≤ 2 * s) (e z s x h) w
    rw [levi] at this ⊢
    rw [dil_fd2 hu.c2, dil_fd2 hu.c2]; linarith

lemma PP_dil (η : (Fin n → ℝ) → ℝ) (u : (Fin n → ℂ) → ℝ) (y : Fin n → ℝ) (s t : ℝ) :
    PP η (dil u) y s t = PP η u ((2 : ℝ) • y) (2 * s) (2 * t) / 2 := by
  rw [PP, PP, pav, pav, ← MeasureTheory.integral_div]
  congr 1; ext x
  rw [dil]
  simp only [smul_add, smul_smul, map_smul]; ring

/-- The dilation by `2` increases half-disc averages. -/
lemma chain_ineq (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    0 ≤ bx 0 4 (-4) 4 (fun s t => LL η u ((2 : ℝ) • y) s t * kk s t) ∧
    bx 0 4 (-4) 4 (fun s t => LL η u ((2 : ℝ) • y) s t * kk s t) ≤
      JJ (PP η (dil u) y) - JJ (PP η u ((2 : ℝ) • y)) := by
  obtain ⟨_, _, _, _, h, e⟩ := PP_C2 hη hu ((2 : ℝ) • y)
  refine ⟨bx_nonneg (by norm_num) (by norm_num) fun s hs t _ =>
    mul_nonneg (LL_nonneg hη hu _ hs.1 t) (kk_nonneg hs.1 t), ?_⟩
  have h1 := chain h
  simp only [e] at h1
  rw [show PP η (dil u) y = fun s t => PP η u ((2 : ℝ) • y) (2 * s) (2 * t) / 2 from
    funext fun s => funext fun t => PP_dil η u y s t, h1]
  have h2 : ∫ t in (-4 : ℝ)..4, PP η u ((2 : ℝ) • y) 0 t * kap (t ^ 2) ≤ 0 := by
    have : 0 ≤ ∫ t in (-4 : ℝ)..4, -(PP η u ((2 : ℝ) • y) 0 t * kap (t ^ 2)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
        have := mul_nonneg (neg_nonneg.2 (PP_nonpos hη hu ((2 : ℝ) • y) le_rfl t))
          (kap_nonneg (sq_nonneg t))
        linarith
    rw [intervalIntegral.integral_neg] at this
    linarith
  linarith

lemma JJ_mono {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (h : ∀ s ∈ Ioc (0 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, 1 ≤ s ^ 2 + t ^ 2 → F s t ≤ G s t) :
    JJ F ≤ JJ G := by
  have cg := continuous_gg
  refine bx_mono (by norm_num) (by norm_num) (by fun_prop) (by fun_prop) fun s hs t ht => ?_
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0]; simp [gg]
  rcases le_or_gt 1 (s ^ 2 + t ^ 2) with h1 | h1
  · exact mul_le_mul_of_nonneg_right (h s ⟨h0, hs.2⟩ t ht h1) (gg_nonneg hs.1 t)
  · have : gg s t = 0 := by rw [gg, bh_eq_zero (Or.inl h1.le)]; ring
    simp [this]

lemma JJ_lin {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (a b : ℝ) :
    JJ (fun s t => a * F s t + b * G s t) = a * JJ F + b * JJ G := by
  have cg := continuous_gg
  simp only [JJ]
  rw [← bx_const_mul, ← bx_const_mul, ← bx_add (by fun_prop) (by fun_prop)]
  congr 1; ext s t; ring

/-- Symmetric second differences of a function with second derivative `≥ -B`. -/
lemma second_diff {f f' f'' : ℝ → ℝ} {B c : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (h : ∀ x, |x| ≤ c → -B ≤ f'' x) {σ ε : ℝ} (h0 : 0 < σ)
    (h1 : σ ≤ ε) (h2 : ε ≤ c) :
    0 ≤ (f σ + f (-σ)) / 2 - f 0 + B * σ ^ 2 / 2 ∧
    (f σ + f (-σ)) / 2 - f 0 + B * σ ^ 2 / 2 ≤
      σ / ε * ((f ε + f (-ε)) / 2 - f 0 + B * ε ^ 2 / 2) := by
  set k : ℝ → ℝ := fun x => f x + B * x ^ 2 / 2 with hk
  have k1 : ∀ x, HasDerivAt k (f' x + B * x) x := fun x => by
    convert! (hf x).add (((hasDerivAt_pow 2 x).const_mul B).div_const 2) using 1
    simp; ring
  have k2 : ∀ x, HasDerivAt (fun x => f' x + B * x) (f'' x + B) x := fun x => by
    convert! (hf' x).add ((hasDerivAt_id x).const_mul B) using 1
    simp
  have conv : ConvexOn ℝ (Icc (-c) c) k := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x _ => (k1 x).continuousAt.continuousWithinAt) (fun x _ => (k1 x).hasDerivWithinAt)
      (fun x _ => (k2 x).hasDerivWithinAt) fun x hx => ?_
    have hx' : x ∈ Icc (-c) c := interior_subset hx
    have := h x (abs_le.2 hx')
    linarith
  have hε : 0 < ε := h0.trans_le h1
  have m : ∀ x, |x| ≤ c → x ∈ Icc (-c) c := fun x hx => abs_le.1 hx
  have aσ : |σ| ≤ c := by rw [abs_of_pos h0]; linarith
  have aε : |ε| ≤ c := by rw [abs_of_pos hε]; exact h2
  have m0 : (0:ℝ) ∈ Icc (-c) c := m 0 (by rw [abs_zero]; linarith)
  have c1 := conv.2 (m σ aσ) (m (-σ) (by rwa [abs_neg])) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have c0 : 0 ≤ 1 - σ / ε := by rw [sub_nonneg, div_le_one hε]; exact h1
  have c2 := conv.2 (m ε aε) m0 (by positivity : 0 ≤ σ / ε) c0 (by ring)
  have c3 := conv.2 (m (-ε) (by rwa [abs_neg])) m0 (by positivity : 0 ≤ σ / ε) c0 (by ring)
  have e1 : (1/2 : ℝ) • σ + (1/2 : ℝ) • (-σ) = 0 := by simp
  have e2 : (σ / ε) • ε + (1 - σ / ε) • (0:ℝ) = σ := by simp; field_simp
  have e3 : (σ / ε) • (-ε) + (1 - σ / ε) • (0:ℝ) = -σ := by simp; field_simp
  rw [e1] at c1; rw [e2] at c2; rw [e3] at c3
  simp only [hk, smul_eq_mul] at c1 c2 c3
  constructor <;> nlinarith

/-- Symmetric second differences of the averages in the imaginary directions. -/
noncomputable def SS (η : (Fin n → ℝ) → ℝ) (u : (Fin n → ℂ) → ℝ) (y : Fin n → ℝ) (s t : ℝ) : ℝ :=
  (PP η u y s t + PP η u (-y) s t) / 2 - PP η u 0 s t

lemma continuous_SS (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    Continuous fun p : ℝ × ℝ => SS η u y p.1 p.2 := by
  have h1 := continuous_PP hη hu y; have h2 := continuous_PP hη hu (-y)
  have h3 := continuous_PP hη hu 0
  unfold SS; fun_prop

/-- The function `NN` in real coordinates. -/
noncomputable def Nr (u : (Fin n → ℂ) → ℝ) (x₀ : Fin n → ℝ) (ρ s t : ℝ) : ℝ :=
  -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) u 0 s t

lemma Nr_eq (u : (Fin n → ℂ) → ℝ) (x₀ : Fin n → ℝ) (ρ s t : ℝ) :
    Nr u x₀ ρ s t = NN u x₀ ρ (s + t * Complex.I) := by
  rw [Nr, NN, PP, pav, ← MeasureTheory.integral_neg]
  congr 1; ext x; rw [point_eq]; simp

lemma continuous_Nr (hρ : 0 < ρ) (hu : Good u x₀ ρ) :
    Continuous fun p : ℝ × ℝ => Nr u x₀ ρ p.1 p.2 := (continuous_PP (wt_ct hρ) hu 0).neg

lemma Nr_nonneg (hρ : 0 < ρ) (hu : Good u x₀ ρ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    0 ≤ Nr u x₀ ρ s t := neg_nonneg.2 (PP_nonpos (wt_ct hρ) hu 0 hs t)

/-- A test function in the real variables. -/
structure Tst (x₀ : Fin n → ℝ) (ρ : ℝ) (χ : (Fin n → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ x, 0 ≤ χ x
  supp : tsupport χ ⊆ closedBall x₀ ρ

lemma Tst.wt {χ : (Fin n → ℝ) → ℝ} (h : Tst x₀ ρ χ) (hρ : 0 < ρ) : Wt x₀ ρ χ :=
  ⟨h.smooth.continuous, h.nonneg, fun x hx => by
    have := h.supp (subset_tsupport χ hx)
    rw [mem_closedBall] at this; linarith⟩

lemma SS_conv {χ : (Fin n → ℝ) → ℝ} (hχ : Tst x₀ ρ χ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C > 0, ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → ∀ s t : ℝ, 0 < s → s ≤ 2 → |t| ≤ 2 →
      1 ≤ s ^ 2 + t ^ 2 → ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ σ ε : ℝ, 0 < σ → σ ≤ ε → ε ≤ ρ / 32 →
      0 ≤ SS χ u (σ • h) s t + C * σ ^ 2 * Nr u x₀ ρ s t ∧
      SS χ u (σ • h) s t + C * σ ^ 2 * Nr u x₀ ρ s t ≤
        σ / ε * (SS χ u (ε • h) s t + C * ε ^ 2 * Nr u x₀ ρ s t) := by
  obtain ⟨C, hC, h⟩ := semiconvex x₀ hρ hρ1 hχ.smooth hχ.nonneg hχ.supp
  have hw := hχ.wt hρ
  refine ⟨C / 2, by positivity, fun u hu s t hs hs2 ht hst v hv σ ε h0 h1 h2 => ?_⟩
  have hn : 1 ≤ ‖(s : ℂ) + t * Complex.I‖ := by
    rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp; nlinarith
  have D := fun r => hasDerivAt_avg hw.cont hw.compact hu.c2 ((s : ℂ) + t * Complex.I)
    (cm Complex.I v) r
  have e : ∀ r : ℝ, ∫ x, χ x * u (cm ((s : ℂ) + t * Complex.I) x + r • cm Complex.I v) =
      PP χ u (r • v) s t := fun r => by
    rw [PP, pav]; congr 1; ext x; rw [point_eq, map_smul]
  have key := second_diff (B := C * NN u x₀ ρ ((s : ℂ) + t * Complex.I)) (c := ρ / 32)
    (fun r => (D r).1) (fun r => (D r).2) (fun r hr => h u hu _ (by simpa using hs)
      (by simpa using hs2) (by simpa using ht) hn v hv r hr) h0 h1 h2
  simp only [e] at key
  simp only [neg_smul, zero_smul, ← Nr_eq] at key
  refine ⟨le_of_le_of_eq key.1 ?_, le_of_eq_of_le ?_ (key.2.trans (le_of_eq ?_))⟩ <;>
    simp only [SS] <;> ring

/-- The dyadic dilations of `u`. -/
noncomputable def uk (u : (Fin n → ℂ) → ℝ) : ℕ → (Fin n → ℂ) → ℝ
  | 0 => u
  | k + 1 => dil (uk u k)

lemma Good.uk (hu : Good u x₀ ρ) : ∀ k, Good (uk u k) x₀ ρ
  | 0 => hu
  | k + 1 => (Good.uk hu k).dil

lemma JJ_SS (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    JJ (SS η u y) = (JJ (PP η u y) + JJ (PP η u (-y))) / 2 - JJ (PP η u 0) := by
  have h1 := continuous_PP hη hu y; have h2 := continuous_PP hη hu (-y)
  have h3 := continuous_PP hη hu 0
  have a := JJ_lin h1 h2 (1/2) (1/2)
  have b := JJ_lin (F := fun s t => 1/2 * PP η u y s t + 1/2 * PP η u (-y) s t) (by fun_prop) h3
    1 (-1)
  rw [a] at b
  rw [show SS η u y = fun s t => 1 * (1/2 * PP η u y s t + 1/2 * PP η u (-y) s t) +
    -1 * PP η u 0 s t from funext fun s => funext fun t => by rw [SS]; ring, b]
  ring

lemma JJ_nonpos {F : ℝ → ℝ → ℝ} (h : ∀ s, 0 ≤ s → ∀ t, F s t ≤ 0) : JJ F ≤ 0 := by
  have : 0 ≤ bx 0 2 (-2) 2 fun s t => -(F s t * gg s t) :=
    bx_nonneg (by norm_num) (by norm_num) fun s hs t _ => by
      have := mul_nonneg (neg_nonneg.2 (h s hs.1 t)) (gg_nonneg hs.1 t); linarith
  rw [show (fun s t => -(F s t * gg s t)) = fun s t => (-1) * (F s t * gg s t) from
    funext fun s => funext fun t => by ring, bx_const_mul] at this
  rw [JJ]; linarith

lemma JJ_neg (F : ℝ → ℝ → ℝ) : JJ (fun s t => -F s t) = -JJ F := by
  rw [JJ, JJ, show (fun s t => -F s t * gg s t) = fun s t => (-1) * (F s t * gg s t) from
    funext fun s => funext fun t => by ring, bx_const_mul]; ring

/-- The dyadic iteration. -/
theorem iteration {χ : (Fin n → ℝ) → ℝ} (hχ : Tst x₀ ρ χ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (M : ℝ) :
    ∃ C > 0, ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → JJ (Nr u x₀ ρ) ≤ M → ∃ A : ℕ → ℝ,
      (∀ k, 0 ≤ A k) ∧ (∀ N, ∑ k ∈ Finset.range N, A k ≤ C) ∧
      ∀ k, JJ (Nr (uk u k) x₀ ρ) ≤ C ∧
        JJ (PP χ (uk u (k + 1)) 0) - JJ (PP χ (uk u k) 0) ≤ A k ∧
        JJ (Nr (uk u k) x₀ ρ) - JJ (Nr (uk u (k + 1)) x₀ ρ) ≤ C ∧
        ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ σ : ℝ, 0 < σ → σ ≤ ρ / 32 →
          JJ (SS χ (uk u k) (σ • h)) ≤ A k + C * σ ^ 2 := by
  obtain ⟨C0, hC0, hconv⟩ := SS_conv hχ hρ hρ1
  have hw := hχ.wt hρ
  obtain ⟨K', hK'⟩ := hw.compact.exists_bound_of_continuous hw.cont
  set K := |K'|
  have hK0 : 0 ≤ K := abs_nonneg _
  have hK : ∀ x, χ x ≤ K := fun x => (le_abs_self _).trans ((hK' x).trans (le_abs_self _))
  set m := |M|
  have hm0 : 0 ≤ m := abs_nonneg _
  refine ⟨4 * (K * m) + 2 * (C0 * m) + m + 1, by positivity, fun u hu huM => ?_⟩
  have g := hu.uk
  set J : ℕ → (Fin n → ℝ) → ℝ := fun k y => JJ (PP χ (uk u k) y) with hJ
  have F1 : ∀ k y, J k ((2 : ℝ) • y) ≤ J (k + 1) y := fun k y => by
    have := chain_ineq hw (g k) y
    exact sub_nonneg.1 (this.1.trans this.2)
  have F0 : ∀ k, J k 0 ≤ J (k + 1) 0 := fun k => by simpa using F1 k 0
  have F1' : ∀ k, JJ (Nr (uk u (k + 1)) x₀ ρ) ≤ JJ (Nr (uk u k) x₀ ρ) := fun k => by
    have := chain_ineq (wt_ct hρ) (g k) 0
    have h2 := sub_nonneg.1 (this.1.trans this.2)
    rw [smul_zero] at h2
    unfold Nr; rw [JJ_neg, JJ_neg]; exact neg_le_neg h2
  have F2 : ∀ k, JJ (Nr (uk u k) x₀ ρ) ≤ m := fun k => by
    induction k with
    | zero => exact huM.trans (le_abs_self M)
    | succ k ih => exact (F1' k).trans ih
  have F2' : ∀ k, 0 ≤ JJ (Nr (uk u k) x₀ ρ) := fun k => by
    have := JJ_nonpos fun s hs t => PP_nonpos (wt_ct hρ) (g k) 0 hs t
    unfold Nr; rw [JJ_neg]; linarith
  have F3 : ∀ k, -J k 0 ≤ K * m := fun k => by
    have h1 : JJ (fun s t => -PP χ (uk u k) 0 s t) ≤ JJ fun s t => K * Nr (uk u k) x₀ ρ s t +
        0 * Nr (uk u k) x₀ ρ s t := by
      have c1 := continuous_PP hw (g k) 0
      have c2 := continuous_Nr hρ (g k)
      refine JJ_mono (by fun_prop) (by fun_prop) fun s hs t _ _ => ?_
      rw [zero_mul, add_zero, Nr, PP, PP, pav, pav, ← MeasureTheory.integral_neg,
        ← MeasureTheory.integral_neg, ← MeasureTheory.integral_const_mul]
      have c3 := (g k).c2.continuous
      refine integral_mono (integrable_cutoff hw.cont hw.compact (by fun_prop)).neg
        (((integrable_cutoff continuous_ct (wt_ct hρ).compact (by fun_prop)).neg).const_mul K)
        fun x => ?_
      dsimp only
      by_cases hx : dist x x₀ ≤ 9 / 4 * ρ
      · rw [ct_one (by linarith) hx]
        have := (g k).nonpos _ s x (by rw [mem_closedBall]; linarith) hs.1.le (reV_point 0 x s t)
        have := mul_le_mul_of_nonneg_right (hK x) (neg_nonneg.2 this)
        linarith
      · have h0 : χ x = 0 := by
          by_contra h
          have := hχ.supp (subset_tsupport χ h)
          rw [mem_closedBall] at this; linarith
        rw [h0, zero_mul, neg_zero]
        by_cases hx2 : ct x₀ (9 / 4 * ρ) (5 / 2 * ρ) x = 0
        · simp [hx2]
        have := (g k).nonpos _ s x (mem_closedBall.2 ((wt_ct hρ).supp x hx2)) hs.1.le
          (reV_point 0 x s t)
        nlinarith [mul_nonneg hK0 (mul_nonneg
          (ct_nonneg (x₀ := x₀) (a := 9 / 4 * ρ) (b := 5 / 2 * ρ) (x := x)) (neg_nonneg.2 this))]
    rw [JJ_neg, JJ_lin (continuous_Nr hρ (g k)) (continuous_Nr hρ (g k))] at h1
    nlinarith [F2 k]
  have F4 : ∀ k y, J k y ≤ 0 := fun k y => JJ_nonpos fun s hs t => PP_nonpos hw (g k) y hs t
  have XS : ∀ k y, JJ (SS χ (uk u k) y) = (J k y + J k (-y)) / 2 - J k 0 := fun k y =>
    JJ_SS hw (g k) y
  have F5 : ∀ k, ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ σ : ℝ, 0 < σ → σ ≤ ρ / 32 →
      JJ (SS χ (uk u k) ((σ / 2) • h)) ≤ JJ (SS χ (uk u k) (σ • h)) / 2 + C0 * m * σ ^ 2 := by
    intro k h hh σ h0 h1
    have c1 := continuous_SS hw (g k) (σ • h)
    have c2 := continuous_Nr hρ (g k)
    have : JJ (SS χ (uk u k) ((σ / 2) • h)) ≤ JJ fun s t => 1/2 * SS χ (uk u k) (σ • h) s t +
        (C0 * σ ^ 2) * Nr (uk u k) x₀ ρ s t := by
      refine JJ_mono (continuous_SS hw (g k) _) (by fun_prop) fun s hs t ht hst => ?_
      have := (hconv _ (g k) s t hs.1 hs.2 (abs_le.2 ht) hst h hh (σ / 2) σ (by positivity)
        (by linarith) h1).2
      rw [show σ / 2 / σ = 1/2 by field_simp] at this
      have h3 : 0 ≤ C0 * σ ^ 2 * Nr (uk u k) x₀ ρ s t :=
        mul_nonneg (by positivity) (Nr_nonneg hρ (g k) hs.1.le t)
      linarith
    rw [JJ_lin c1 c2] at this
    have h4 : C0 * σ ^ 2 * JJ (Nr (uk u k) x₀ ρ) ≤ C0 * σ ^ 2 * m := by gcongr; exact F2 k
    linarith
  have F6 : ∀ k, ∀ h : Fin n → ℝ, ∀ σ : ℝ, JJ (SS χ (uk u k) (σ • h)) ≤
      JJ (SS χ (uk u (k + 1)) ((σ / 2) • h)) + (J (k + 1) 0 - J k 0) := by
    intro k h σ
    have h1 := F1 k ((σ / 2) • h); have h2 := F1 k (-((σ / 2) • h))
    rw [smul_neg, smul_smul, mul_div_cancel₀ σ two_ne_zero] at h2
    rw [smul_smul, mul_div_cancel₀ σ two_ne_zero] at h1
    rw [XS, XS]; linarith
  set T : ℕ → Set ℝ := fun k => {x | ∃ h : Fin n → ℝ, ‖h‖ ≤ 1 ∧ ∃ σ : ℝ, 0 < σ ∧ σ ≤ ρ / 32 ∧
    x = JJ (SS χ (uk u k) (σ • h)) - 2 * (C0 * m) * σ ^ 2} with hT
  have hTne : ∀ k, (T k).Nonempty := fun k =>
    ⟨_, 0, by simp, ρ / 32, by positivity, le_rfl, rfl⟩
  have Tb : ∀ k, ∀ x ∈ T k, x ≤ K * m := by
    rintro k x ⟨h, hh, σ, h0, h1, rfl⟩
    rw [XS]
    have := F4 k (σ • h); have := F4 k (-(σ • h)); have := F3 k
    have : 0 ≤ 2 * (C0 * m) * σ ^ 2 := by positivity
    linarith
  have hKm : 0 ≤ K * m := by positivity
  set b : ℕ → ℝ := fun k => max 0 (sSup (T k)) with hb
  have b0 : ∀ k, 0 ≤ b k := fun k => le_max_left _ _
  have b1 : ∀ k, b k ≤ K * m := fun k => max_le hKm (csSup_le (hTne k) (Tb k))
  have b2 : ∀ k, ∀ x ∈ T k, x ≤ b k := fun k x hx =>
    (le_csSup ⟨_, Tb k⟩ hx).trans (le_max_right _ _)
  have b3 : ∀ k, b k ≤ b (k + 1) / 2 + (J (k + 1) 0 - J k 0) := fun k => by
    refine max_le (by linarith [b0 (k + 1), F0 k]) (csSup_le (hTne k) ?_)
    rintro x ⟨h, hh, σ, h0, h1, rfl⟩
    have h2 := b2 (k + 1) _ ⟨h, hh, σ, h0, h1, rfl⟩
    have h3 := F5 (k + 1) h hh σ h0 h1
    have h4 := F6 k h σ
    linarith
  refine ⟨fun k => b k + (J (k + 1) 0 - J k 0), fun k => by linarith [b0 k, F0 k], fun N => ?_,
    fun k => ⟨?_, ?_, ?_, fun h hh σ h0 h1 => ?_⟩⟩
  · have s1 : ∑ k ∈ Finset.range N, (J (k + 1) 0 - J k 0) = J N 0 - J 0 0 :=
      Finset.sum_range_sub (fun k => J k 0) N
    have s2 : ∑ k ∈ Finset.range N, b (k + 1) = ∑ k ∈ Finset.range N, b k + (b N - b 0) := by
      rw [← Finset.sum_range_sub b N, ← Finset.sum_add_distrib]; congr 1; ext k; ring
    have s3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => b3 k
    rw [Finset.sum_add_distrib, ← Finset.sum_div, s2, s1] at s3
    rw [Finset.sum_add_distrib, s1]
    have := F3 0; have := F4 N 0; have := b1 N; have := b0 0
    have : 0 ≤ C0 * m := by positivity
    linarith
  · have : 0 ≤ C0 * m := by positivity
    linarith [F2 k]
  · linarith [b0 k]
  · have : 0 ≤ C0 * m := by positivity
    linarith [F2 k, F2' (k + 1)]
  · have h2 := b2 k _ ⟨h, hh, σ, h0, h1, rfl⟩
    have : 2 * (C0 * m) * σ ^ 2 ≤ (4 * (K * m) + 2 * (C0 * m) + m + 1) * σ ^ 2 := by
      gcongr; linarith
    linarith [F0 k]

end BerndtssonZeros
