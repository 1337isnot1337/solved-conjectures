import Conjectures.BerndtssonZeros.Segment
import Conjectures.BerndtssonZeros.Volume

/-!
# The mass of the Laplacian near the reals

For the smooth functions of the previous files we bound the mass of the Laplacian of `u` in thin
boxes `|x - (3/2)x₀| ≤ ρ/2`, `|y| ≤ τ/2` at all dyadic scales.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace BerndtssonZeros

variable {n : ℕ} {u : (Fin n → ℂ) → ℝ} {x₀ : Fin n → ℝ} {ρ : ℝ} {η : (Fin n → ℝ) → ℝ}

lemma continuous_PPy (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) :
    Continuous fun p : (Fin n → ℝ) × ℝ => PP η u p.1 p.2 0 := by
  have := hu.c2.continuous
  exact continuous_cutoff_integral (f := fun (p : (Fin n → ℝ) × ℝ) x =>
    u (cm Complex.I p.1 + p.2 • cm 1 x + (0 : ℝ) • cm Complex.I x)) hη.cont hη.compact
    (by fun_prop)

lemma sg_SS (hη : Wt x₀ ρ η) (hu : Good u x₀ ρ) (y : Fin n → ℝ) :
    sg (SS η u y) = (sg (PP η u y) + sg (PP η u (-y))) / 2 - sg (PP η u 0) := by
  have cp1 := continuous_PP hη hu y; have cp2 := continuous_PP hη hu (-y)
  have cp3 := continuous_PP hη hu 0
  have a := sg_lin cp1 cp2 (1/2) (1/2)
  have b := sg_lin (F := fun s t => 1/2 * PP η u y s t + 1/2 * PP η u (-y) s t)
    (by fun_prop) cp3 1 (-1)
  rw [a] at b
  rw [show SS η u y = fun s t => 1 * (1/2 * PP η u y s t +
    1/2 * PP η u (-y) s t) + -1 * PP η u 0 s t from
    funext fun s => funext fun t => by rw [SS]; ring, b]
  ring

/-- The constant in front of the symmetric second differences drops out. -/
lemma even_trick {q P : (Fin n → ℝ) → ℝ} (hq : Continuous q) (hc : HasCompactSupport q)
    (he : ∀ y, q (-y) = q y) (h0 : ∫ y, q y = 0) (hP : Continuous P) :
    ∫ y, q y * P y = ∫ y, q y * ((P y + P (-y)) / 2 - P 0) := by
  have h1 : ∫ y, q y * P (-y) = ∫ y, q y * P y := by
    rw [← integral_neg_eq_self]; congr 1; ext y; rw [he, neg_neg]
  have i1 := integrable_cutoff hq hc hP
  have i2 : Integrable fun y => q y * P (-y) := integrable_cutoff hq hc (hP.comp continuous_neg)
  have i12 : Integrable fun y => (1/2) * (q y * P y + q y * P (-y)) := (i1.add i2).const_mul _
  have i3 := integrable_cutoff hq hc (continuous_const (y := P 0))
  have e : ∀ y, q y * ((P y + P (-y)) / 2 - P 0) =
      (1/2) * (q y * P y + q y * P (-y)) - q y * P 0 := fun y => by ring
  simp_rw [e]
  rw [integral_sub i12 i3, MeasureTheory.integral_const_mul,
    integral_add i1 i2, h1, MeasureTheory.integral_mul_const, h0]
  ring

/-- The product test functions. -/
noncomputable def PhiT (χ φ₀ : (Fin n → ℝ) → ℝ) (s τ : ℝ) (z : Fin n → ℂ) : ℝ :=
  χ (s⁻¹ • reV z) * φ₀ (τ⁻¹ • imV z)

lemma PhiT_smooth {χ φ₀ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ₀) (s τ : ℝ) :
    ContDiff ℝ 2 (PhiT χ φ₀ s τ) :=
  (hχ.comp (contDiff_reV.const_smul _)).mul (hφ.comp (contDiff_imV.const_smul _))

lemma PhiT_compact {χ φ₀ : (Fin n → ℝ) → ℝ} (hχ : HasCompactSupport χ) (hφ : HasCompactSupport φ₀)
    {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) : HasCompactSupport (PhiT χ φ₀ s τ) := by
  refine HasCompactSupport.intro (((hχ.isCompact.image (continuous_const_smul s)).prod
    (hφ.isCompact.image (continuous_const_smul τ))).image continuous_cpx) fun z hz => ?_
  by_contra hne
  refine hz ⟨(reV z, imV z), ⟨⟨s⁻¹ • reV z, subset_tsupport χ (left_ne_zero_of_mul hne), ?_⟩,
    ⟨τ⁻¹ • imV z, subset_tsupport φ₀ (right_ne_zero_of_mul hne), ?_⟩⟩, rfl⟩
  · simp [smul_smul, hs.ne']
  · simp [smul_smul, hτ.ne']

lemma integral_PhiT {χ φ₀ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (cχ : HasCompactSupport χ)
    (hφ : ContDiff ℝ 2 φ₀) (cφ : HasCompactSupport φ₀) (hu : ContDiff ℝ 2 u) {s τ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) : ∫ z, u z * lap (PhiT χ φ₀ s τ) z = s ^ n * τ ^ n *
      ((s ^ 2)⁻¹ * (∫ y, φ₀ y * ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y))) +
        (τ ^ 2)⁻¹ * ∫ y, lapR φ₀ y * ∫ x, χ x * u (cm 1 (s • x) + cm Complex.I (τ • y))) := by
  have cu := hu.continuous
  have l1 := continuous_lapR hχ; have l2 := continuous_lapR hφ
  have s1 : HasCompactSupport (lapR χ) := HasCompactSupport.intro cχ fun x hx => lapR_zero hx
  have s2 : HasCompactSupport (lapR φ₀) := HasCompactSupport.intro cφ fun x hx => lapR_zero hx
  have cΦ := PhiT_compact cχ cφ hs hτ
  have dΦ := PhiT_smooth hχ hφ s τ
  have d1 : ContDiff ℝ 2 fun x => χ (s⁻¹ • x) := hχ.comp (contDiff_const_smul _)
  have d2 : ContDiff ℝ 2 fun x => φ₀ (τ⁻¹ • x) := hφ.comp (contDiff_const_smul _)
  have sL : HasCompactSupport (lap (PhiT χ φ₀ s τ)) :=
    HasCompactSupport.intro cΦ fun x hx => lap_zero hx
  have iu : Integrable fun z => u z * lap (PhiT χ φ₀ s τ) z :=
    (cu.mul (continuous_lap dΦ)).integrable_of_hasCompactSupport sL.mul_left
  rw [integral_cpx iu]
  set H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    (s ^ 2)⁻¹ * (φ₀ y * (lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)))) +
      (τ ^ 2)⁻¹ * (lapR φ₀ y * (χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)))) with hH
  have e1 : ∀ x y, u (cpx x y) * lap (PhiT χ φ₀ s τ) (cpx x y) = H (s⁻¹ • x) (τ⁻¹ • y) := by
    intro x y
    have := lap_prod d1 d2 x y
    rw [show PhiT χ φ₀ s τ = fun z => χ (s⁻¹ • reV z) * φ₀ (τ⁻¹ • imV z) from rfl, this,
      lapR_scale hχ, lapR_scale hφ, cpx_eq, hH]
    simp only [smul_smul, mul_inv_cancel₀ hs.ne', mul_inv_cancel₀ hτ.ne', one_smul]
    ring
  simp_rw [e1]
  have e2 : ∀ y, ∫ x, H (s⁻¹ • x) y = s ^ n * ∫ x, H x y := fun y => by
    rw [Measure.integral_comp_smul volume (fun x => H x y) s⁻¹]
    simp [abs_of_pos hs]
  simp_rw [e2, MeasureTheory.integral_const_mul]
  rw [Measure.integral_comp_smul volume (fun y => ∫ x, H x y) τ⁻¹]
  have a1 : Continuous fun y => ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)) :=
    continuous_cutoff_integral (f := fun y x => u (cm 1 (s • x) + cm Complex.I (τ • y))) l1 s1
      (by fun_prop)
  have a2 : Continuous fun y => ∫ x, χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)) :=
    continuous_cutoff_integral (f := fun y x => u (cm 1 (s • x) + cm Complex.I (τ • y)))
      hχ.continuous cχ (by fun_prop)
  have e3 : ∀ y, ∫ x, H x y =
      (s ^ 2)⁻¹ * (φ₀ y * ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y))) +
      (τ ^ 2)⁻¹ * (lapR φ₀ y * ∫ x, χ x * u (cm 1 (s • x) + cm Complex.I (τ • y))) := fun y => by
    rw [hH]; dsimp only
    rw [integral_add, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    · exact ((integrable_cutoff l1 s1 (by fun_prop)).const_mul _).const_mul _
    · exact ((integrable_cutoff hχ.continuous cχ (by fun_prop)).const_mul _).const_mul _
  simp_rw [e3]
  rw [integral_add ((integrable_cutoff hφ.continuous cφ a1).const_mul _)
    ((integrable_cutoff l2 s2 a2).const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  simp [abs_of_pos hτ]; ring

/-- Test functions equal to `1` on the ball of half the radius. -/
lemma exists_tst (x₀ : Fin n → ℝ) (hρ : 0 < ρ) :
    ∃ χ : (Fin n → ℝ) → ℝ, Tst x₀ ρ χ ∧ ∀ x, dist x x₀ ≤ ρ / 2 → χ x = 1 := by
  let b : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨b, ⟨b.contDiff, fun _ => b.nonneg, ?_⟩, fun x hx => b.one_of_mem_closedBall hx⟩
  rw [b.tsupport_eq]

/-- An even test function equal to `1` on the ball of radius `1/2`. -/
structure Ev (φ : (Fin n → ℝ) → ℝ) : Prop where
  c2 : ContDiff ℝ 2 φ
  nonneg : ∀ x, 0 ≤ φ x
  one : ∀ x, ‖x‖ ≤ 1/2 → φ x = 1
  supp : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 1
  compact : HasCompactSupport φ
  even : ∀ x, φ (-x) = φ x

lemma exists_even (n : ℕ) : ∃ φ : (Fin n → ℝ) → ℝ, Ev φ := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1/2, 1, by positivity, by norm_num⟩
  refine ⟨b, b.contDiff, fun _ => b.nonneg,
    fun x hx => b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx),
    fun x hx => ?_, b.hasCompactSupport, b.neg⟩
  have : x ∈ Function.support b := hx
  rw [b.support_eq] at this
  simpa using (mem_ball.1 this).le

lemma om_mass {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) : 0 < ∫ s in (3/2 - δ)..(3/2 + δ), om s := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_om.intervalIntegrable _ _)
    (fun s hs => ?_) (by linarith)
  exact pow_pos (mul_pos (by linarith [hs.1]) (by linarith [hs.2])) 3

variable {χ φ₀ : (Fin n → ℝ) → ℝ}

lemma lapR_compact (hc : HasCompactSupport χ) : HasCompactSupport (lapR χ) :=
  HasCompactSupport.intro hc fun _ hx => lapR_zero hx

/-- The main term, as a function of the real scale `s`. -/
noncomputable def T2 (χ φ₀ : (Fin n → ℝ) → ℝ) (v : (Fin n → ℂ) → ℝ) (τ s : ℝ) : ℝ :=
  ∫ y, lapR φ₀ y * PP χ v (τ • y) s 0

lemma continuous_T2 (hχ : Tst x₀ ρ χ) (hρ : 0 < ρ) (hφ : Ev φ₀) (hu : Good u x₀ ρ) (τ : ℝ) :
    Continuous (T2 χ φ₀ u τ) := by
  have h1 := continuous_PPy (hχ.wt hρ) hu
  have h2 : Continuous fun q : ℝ × (Fin n → ℝ) => PP χ u (τ • q.2) q.1 0 :=
    h1.comp (g := fun p : (Fin n → ℝ) × ℝ => PP χ u p.1 p.2 0)
      (f := fun q : ℝ × (Fin n → ℝ) => (τ • q.2, q.1)) (by fun_prop)
  have h3 := continuous_cutoff_integral (f := fun s y => PP χ u (τ • y) s 0)
    (continuous_lapR hφ.c2) (lapR_compact hφ.compact) h2
  unfold T2
  exact h3

/-- The integral of `u` against the Laplacian of a product test function. -/
lemma PhiT_bound (hχ : Tst x₀ ρ χ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hφ : Ev φ₀) :
    ∃ V, 0 ≤ V ∧ ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → ∀ s ∈ Icc (5/4 : ℝ) (7/4),
      ∀ τ : ℝ, 0 < τ → τ ≤ ρ / 32 → 0 ≤ ∫ z, u z * lap (PhiT χ φ₀ s τ) z ∧
      ∫ z, u z * lap (PhiT χ φ₀ s τ) z ≤
        2 ^ n * (τ ^ n * (V * Nr u x₀ ρ s 0 + (τ ^ 2)⁻¹ * T2 χ φ₀ u τ s)) := by
  obtain ⟨C1, hC1, hsb⟩ := signed_bound x₀ hρ hρ1
  have dχ : ContDiff ℝ 2 χ := hχ.smooth.of_le (by simp)
  have hw := hχ.wt hρ
  have l1 := continuous_lapR dχ
  have s1 := lapR_compact hw.compact
  obtain ⟨K', hK'⟩ := s1.exists_bound_of_continuous l1
  set K := |K'| + 1 with hKd
  have hK0 : 0 < K := by positivity
  have hK : ∀ x, |lapR χ x| ≤ K := fun x =>
    (hK' x).trans ((le_abs_self _).trans (by rw [hKd]; linarith))
  have hI0 : 0 ≤ ∫ y, φ₀ y := integral_nonneg hφ.nonneg
  refine ⟨C1 * K * ∫ y, φ₀ y, by positivity, fun u hu s hs τ h0 h1 => ?_⟩
  have cv := hu.c2.continuous
  have hs0 : 0 < s := by linarith [hs.1]
  have pos : 0 ≤ ∫ z, u z * lap (PhiT χ φ₀ s τ) z := by
    have := lap_mono (u := u) (φ := fun _ => 0) hu.c2 contDiff_const HasCompactSupport.zero
      (PhiT_smooth dχ hφ.c2 s τ) (PhiT_compact hw.compact hφ.compact hs0 h0)
      (fun z => mul_nonneg (hχ.nonneg _) (hφ.nonneg _)) (fun z hz w => by
        have hz' : PhiT χ φ₀ s τ z ≠ 0 := by simpa using hz
        refine hu.psh z s (s⁻¹ • reV z) ?_ hs0.le (by rw [smul_smul, mul_inv_cancel₀ hs0.ne',
          one_smul]) w
        exact mem_closedBall.2 (hw.supp _ (left_ne_zero_of_mul hz')))
    have e : ∀ z : Fin n → ℂ, lap (fun _ => (0:ℝ)) z = 0 := fun z => lap_zero (by simp [tsupport])
    simpa [e] using this
  refine ⟨pos, ?_⟩
  have pt : ∀ (x y : Fin n → ℝ), cm 1 (s • x) + cm Complex.I (τ • y) =
      cm Complex.I (τ • y) + s • cm 1 x + (0 : ℝ) • cm Complex.I x := fun x y => by
    rw [map_smul, zero_smul, add_zero, add_comm]
  have e2 : ∫ y, lapR φ₀ y * ∫ x, χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)) =
      T2 χ φ₀ u τ s := by
    simp only [T2, PP, pav, pt]
  have cin : Continuous fun y => ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)) :=
    continuous_cutoff_integral (f := fun y x => u (cm 1 (s • x) + cm Complex.I (τ • y))) l1 s1
      (by fun_prop)
  have e1 : ∫ y, φ₀ y * ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)) ≤
      C1 * K * (∫ y, φ₀ y) * Nr u x₀ ρ s 0 := by
    have : ∫ y, φ₀ y * ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y)) ≤
        ∫ y, φ₀ y * (C1 * (K * Nr u x₀ ρ s 0)) := by
      refine integral_mono (integrable_cutoff hφ.c2.continuous hφ.compact cin)
        (integrable_cutoff hφ.c2.continuous hφ.compact continuous_const) fun y => ?_
      dsimp only
      by_cases hy : φ₀ y = 0
      · simp [hy]
      refine mul_le_mul_of_nonneg_left ?_ (hφ.nonneg y)
      have := (hsb u hu ((s : ℂ) + (0:ℝ) * Complex.I) (by simpa using hs0)
        (by simp; linarith [hs.2]) (by simp) y (hφ.supp y hy) (τ / s) (by
          rw [abs_of_pos (by positivity), div_le_iff₀ hs0]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im]
          nlinarith [hs.1, mul_pos hρ hs0]) (lapR χ) K hK0 hK (fun x hx h => by
            have h2 : tsupport (lapR χ) ⊆ tsupport χ := closure_minimal (fun x hx => by
              by_contra h; exact hx (lapR_zero h)) (isClosed_tsupport χ)
            have := mem_closedBall.1 (hχ.supp (h2 h))
            linarith)).1 l1
      rw [← Nr_eq] at this
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans this)
      congr 1; ext x
      congr 2
      ext i
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      simp; field_simp
    rw [MeasureTheory.integral_mul_const] at this
    linarith
  rw [integral_PhiT dχ hw.compact hφ.c2 hφ.compact hu.c2 hs0 h0, e2] at pos ⊢
  have hN := Nr_nonneg hρ hu hs0.le 0
  have hs2 : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hs.1])
  set T1 := ∫ y, φ₀ y * ∫ x, lapR χ x * u (cm 1 (s • x) + cm Complex.I (τ • y))
  have b1 : (s ^ 2)⁻¹ * T1 ≤ C1 * K * (∫ y, φ₀ y) * Nr u x₀ ρ s 0 := by
    have h3 : 0 ≤ C1 * K * (∫ y, φ₀ y) * Nr u x₀ ρ s 0 := by positivity
    calc (s ^ 2)⁻¹ * T1 ≤ (s ^ 2)⁻¹ * (C1 * K * (∫ y, φ₀ y) * Nr u x₀ ρ s 0) := by gcongr
      _ ≤ 1 * _ := by gcongr
      _ = _ := one_mul _
  have b2 : 0 ≤ (s ^ 2)⁻¹ * T1 + (τ ^ 2)⁻¹ * T2 χ φ₀ u τ s :=
    nonneg_of_mul_nonneg_right pos (by positivity)
  calc s ^ n * τ ^ n * ((s ^ 2)⁻¹ * T1 + (τ ^ 2)⁻¹ * T2 χ φ₀ u τ s) ≤
      2 ^ n * τ ^ n * ((s ^ 2)⁻¹ * T1 + (τ ^ 2)⁻¹ * T2 χ φ₀ u τ s) := by
        gcongr; linarith [hs.2]
    _ ≤ 2 ^ n * τ ^ n * (C1 * K * (∫ y, φ₀ y) * Nr u x₀ ρ s 0 + (τ ^ 2)⁻¹ * T2 χ φ₀ u τ s) := by
        gcongr
    _ = _ := by ring

/-- The integral of the main term over the real scales. -/
lemma T2_bound (hχ : Tst x₀ ρ χ) (hρ : 0 < ρ) (hφ : Ev φ₀) (hu : Good u x₀ ρ) {τ B : ℝ}
    (hτ : 0 < τ) (hB : ∀ y : Fin n → ℝ, ‖y‖ ≤ τ → |sg (SS χ u y)| ≤ B) :
    ∫ s in (5/4 : ℝ)..(7/4), om s * T2 χ φ₀ u τ s ≤ (∫ y, |lapR φ₀ y|) * B := by
  have hw := hχ.wt hρ
  have cP := continuous_PPy hw hu
  have com := continuous_om
  have l2 := continuous_lapR hφ.c2
  have s2 := lapR_compact hφ.compact
  have q0 : ∀ y, lapR φ₀ y ≠ 0 → ‖y‖ ≤ 1 := fun y hy => by
    have h1 : y ∈ tsupport φ₀ := by by_contra h; exact hy (lapR_zero h)
    have h2 : tsupport φ₀ ⊆ closedBall 0 1 :=
      closure_minimal (fun x hx => by simpa using hφ.supp x hx) isClosed_closedBall
    simpa using h2 h1
  have q1 : ∀ y, lapR φ₀ (-y) = lapR φ₀ y := fun y => by
    have := lapR_scale hφ.c2 (-1) y
    simp only [neg_smul, one_smul, hφ.even] at this
    linarith
  have cP2 : Continuous fun p : ℝ × (Fin n → ℝ) => PP χ u (τ • p.2) p.1 0 :=
    cP.comp (g := fun p : (Fin n → ℝ) × ℝ => PP χ u p.1 p.2 0)
      (f := fun q : ℝ × (Fin n → ℝ) => (τ • q.2, q.1)) (by fun_prop)
  have cP3 : Continuous fun p : (Fin n → ℝ) × ℝ => PP χ u (τ • p.1) p.2 0 :=
    cP.comp (g := fun p : (Fin n → ℝ) × ℝ => PP χ u p.1 p.2 0)
      (f := fun q : (Fin n → ℝ) × ℝ => (τ • q.1, q.2)) (by fun_prop)
  have cP4 : Continuous (Function.uncurry fun (y : Fin n → ℝ) s => om s * PP χ u (τ • y) s 0) := by
    simp only [Function.uncurry_def]; fun_prop
  have cS : Continuous fun y => sg (PP χ u (τ • y)) := by
    unfold sg
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cP4 _ _
  have sw : ∫ s in (5/4 : ℝ)..(7/4), om s * T2 χ φ₀ u τ s =
      ∫ y, lapR φ₀ y * sg (PP χ u (τ • y)) := by
    have e : ∀ s, om s * T2 χ φ₀ u τ s = ∫ y, om s * (lapR φ₀ y * PP χ u (τ • y) s 0) := fun s => by
      rw [T2, MeasureTheory.integral_const_mul]
    simp_rw [e]
    rw [MeasureTheory.intervalIntegral_integral_swap]
    · congr 1; ext y
      rw [sg, ← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    · have hc : Continuous (Function.uncurry fun s y => om s * (lapR φ₀ y * PP χ u (τ • y) s 0)) := by
        simp only [Function.uncurry_def]; fun_prop
      have h1 := hc.continuousOn.integrableOn_compact (μ := volume)
        (isCompact_uIcc (a := (5/4 : ℝ)) (b := 7/4) |>.prod s2.isCompact)
      have h2 : Integrable (Function.uncurry fun s y => om s * (lapR φ₀ y * PP χ u (τ • y) s 0))
          ((volume.restrict (uIcc (5/4 : ℝ) (7/4))).prod volume) := by
        have h3 : (volume.restrict (uIcc (5/4 : ℝ) (7/4))).prod (volume : Measure (Fin n → ℝ)) =
            (volume : Measure (ℝ × (Fin n → ℝ))).restrict (uIcc (5/4 : ℝ) (7/4) ×ˢ univ) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [h3]
        refine h1.of_forall_sdiff_eq_zero ((isCompact_uIcc.measurableSet).prod MeasurableSet.univ)
          fun p hp => ?_
        have : p.2 ∉ tsupport (lapR φ₀) := fun h => hp.2 ⟨hp.1.1, h⟩
        simp [Function.uncurry, image_eq_zero_of_notMem_tsupport this]
      exact h2.mono_measure (Measure.prod_mono (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
        le_rfl)
  rw [sw, even_trick l2 s2 q1 (integral_lapR hφ.c2 hφ.compact) cS, ←
    MeasureTheory.integral_mul_const]
  have cS' : Continuous fun y => sg (PP χ u (τ • -y)) :=
    cS.comp (g := fun y => sg (PP χ u (τ • y))) (f := fun y => -y) continuous_neg
  refine integral_mono (integrable_cutoff l2 s2 (by fun_prop))
    ((l2.abs.integrable_of_hasCompactSupport s2.abs).mul_const B) fun y => ?_
  dsimp only
  rw [smul_neg, smul_zero, ← sg_SS hw hu]
  by_cases hy : lapR φ₀ y = 0
  · simp [hy]
  have h1 := hB (τ • y) (by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]; nlinarith [q0 y hy])
  calc _ ≤ |lapR φ₀ y| * |sg (SS χ u (τ • y))| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := by gcongr

/-- The mass of the Laplacian in thin boxes around the reals, at all dyadic scales. -/
theorem mass_bound (x₀ : Fin n → ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (M : ℝ) :
    ∃ C > 0, ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → JJ (Nr u x₀ ρ) ≤ M → ∃ A : ℕ → ℝ,
      (∀ k, 0 ≤ A k) ∧ (∀ N, ∑ k ∈ Finset.range N, A k ≤ C) ∧
      ∀ k, ∀ τ : ℝ, 0 < τ → τ ≤ ρ / 32 → ∀ φ : (Fin n → ℂ) → ℝ, ContDiff ℝ 2 φ →
        HasCompactSupport φ → (∀ z, φ z ≤ 1) → (∀ z, φ z ≠ 0 →
          dist (reV z) ((3/2 : ℝ) • x₀) ≤ ρ / 2 ∧ ‖imV z‖ ≤ τ / 2) →
        τ * ∫ z, uk u k z * lap φ z ≤ C * (τ ^ n * (√(A k) + τ)) := by
  obtain ⟨χ, hχ, hχ1⟩ := exists_tst x₀ hρ
  obtain ⟨φ₀, hφ₀⟩ := exists_even n
  obtain ⟨V, hV0, hV⟩ := PhiT_bound hχ hρ hρ1 hφ₀
  obtain ⟨C2, hC2, hseg⟩ := segment_bounds hχ hρ hρ1 M
  have hw := hχ.wt hρ
  have dχ : ContDiff ℝ 2 χ := hχ.smooth.of_le (by simp)
  set Q := ∫ y, |lapR φ₀ y| with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => abs_nonneg _
  set δ := min (1/8) (ρ / (8 * (‖x₀‖ + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1/8 := min_le_left _ _
  have hδx : δ * ‖x₀‖ ≤ ρ / 8 := by
    calc δ * ‖x₀‖ ≤ ρ / (8 * (‖x₀‖ + 1)) * (‖x₀‖ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ρ / 8 := by field_simp
  set I1 := ∫ s in (3/2 - δ)..(3/2 + δ), om s with hI1
  have hI1' : 0 < I1 := om_mass hδ0 hδ1
  refine ⟨C2 + 2 ^ n / I1 * (V * C2 + Q * C2), by positivity, fun u hu huM => ?_⟩
  obtain ⟨A, hA0, hAs, hk⟩ := hseg u hu huM
  have hE : 0 ≤ 2 ^ n / I1 * (V * C2 + Q * C2) := by positivity
  refine ⟨A, hA0, fun N => (hAs N).trans (by linarith), fun k τ h0 h1 φ hφ hc hφ1 hφs => ?_⟩
  obtain ⟨k1, k2⟩ := hk k
  have g := hu.uk k
  set v := uk u k
  set m := ∫ z, v z * lap φ z with hm
  have cN := continuous_Nr hρ g
  have com := continuous_om
  have cT := continuous_T2 hχ hρ hφ₀ g τ
  set R : ℝ → ℝ := fun s => om s * (τ ^ n * (V * Nr v x₀ ρ s 0 + (τ ^ 2)⁻¹ * T2 χ φ₀ v τ s))
    with hR
  have cR : Continuous R := by fun_prop
  have R0 : ∀ s ∈ Icc (5/4 : ℝ) (7/4), 0 ≤ R s := fun s hs => by
    have := hV v g s hs τ h0 h1
    exact mul_nonneg (om_nonneg hs) (nonneg_of_mul_nonneg_right (this.1.trans this.2)
      (by positivity))
  have R1 : ∀ s ∈ Icc (3/2 - δ) (3/2 + δ), om s * m ≤ 2 ^ n * R s := fun s hs => by
    have hs' : s ∈ Icc (5/4 : ℝ) (7/4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs0 : 0 < s := by linarith [hs'.1]
    have near : ∀ z, φ z ≠ 0 → dist (s⁻¹ • reV z) x₀ ≤ ρ / 2 := fun z hz => by
      have h3 := (hφs z hz).1
      rw [dist_eq_norm] at h3 ⊢
      have e : s⁻¹ • reV z - x₀ = s⁻¹ • ((reV z - (3/2 : ℝ) • x₀) + (3/2 - s) • x₀) := by
        ext i; simp; field_simp; ring
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0]
      have h4 : ‖(3/2 - s) • x₀‖ ≤ ρ / 8 := by
        rw [norm_smul, Real.norm_eq_abs]
        have : |3/2 - s| ≤ δ := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans hδx
      have := norm_add_le (reV z - (3/2 : ℝ) • x₀) ((3/2 - s) • x₀)
      nlinarith [hs'.1]
    have h2 := lap_mono (u := v) g.c2 hφ hc (PhiT_smooth dχ hφ₀.c2 s τ)
      (PhiT_compact hw.compact hφ₀.compact hs0 h0) (fun z => by
        by_cases hz : φ z = 0
        · rw [hz]; exact mul_nonneg (hχ.nonneg _) (hφ₀.nonneg _)
        · rw [PhiT, hχ1 _ (near z hz), hφ₀.one, one_mul]
          · exact hφ1 z
          · rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
            linarith [(hφs z hz).2]) (fun z hz w => by
        refine g.psh z s (s⁻¹ • reV z) ?_ hs0.le (by rw [smul_smul, mul_inv_cancel₀ hs0.ne',
          one_smul]) w
        rcases hz with hz | hz
        · exact mem_closedBall.2 ((near z hz).trans (by linarith))
        · exact mem_closedBall.2 (hw.supp _ (left_ne_zero_of_mul hz)))
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (hV v g s hs' τ h0 h1).2) (om_nonneg hs')
    rw [hR]; linarith
  have i1 : I1 * m ≤ 2 ^ n * ∫ s in (5/4 : ℝ)..(7/4), R s := by
    rw [hI1, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on (g := fun s => 2 ^ n * R s) (by linarith)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) R1).trans ?_
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
      (by apply Continuous.intervalIntegrable; fun_prop)
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
      mul_nonneg (by positivity) (R0 s (Ioc_subset_Icc_self hs)))
  have i2 : ∫ s in (5/4 : ℝ)..(7/4), R s = τ ^ n * (V * sg (Nr v x₀ ρ) +
      (τ ^ 2)⁻¹ * ∫ s in (5/4 : ℝ)..(7/4), om s * T2 χ φ₀ v τ s) := by
    rw [sg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_const_mul]
    · congr 1; ext s; rw [hR]; ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  have i3 := T2_bound hχ hρ hφ₀ g h0 (k2 τ h0 h1)
  have hq : 0 ≤ √(A k) := Real.sqrt_nonneg _
  have i4 : τ * ∫ s in (5/4 : ℝ)..(7/4), R s ≤ (V * C2 + Q * C2) * (τ ^ n * (√(A k) + τ)) := by
    rw [i2]
    have j1 : V * sg (Nr v x₀ ρ) ≤ V * C2 := by gcongr
    have j2 : (τ ^ 2)⁻¹ * ∫ s in (5/4 : ℝ)..(7/4), om s * T2 χ φ₀ v τ s ≤
        (τ ^ 2)⁻¹ * (Q * (C2 * (τ * (√(A k) + τ)))) := by gcongr
    calc _ ≤ τ * (τ ^ n * (V * C2 + (τ ^ 2)⁻¹ * (Q * (C2 * (τ * (√(A k) + τ)))))) := by gcongr
      _ = τ ^ n * (V * C2 * τ + Q * C2 * (√(A k) + τ)) := by field_simp
      _ ≤ τ ^ n * (V * C2 * (√(A k) + τ) + Q * C2 * (√(A k) + τ)) := by
          gcongr; linarith
      _ = _ := by ring
  have i5 : τ * m ≤ 2 ^ n / I1 * ((V * C2 + Q * C2) * (τ ^ n * (√(A k) + τ))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hI1']
    calc τ * m * I1 = τ * (I1 * m) := by ring
      _ ≤ τ * (2 ^ n * ∫ s in (5/4 : ℝ)..(7/4), R s) := by gcongr
      _ = 2 ^ n * (τ * ∫ s in (5/4 : ℝ)..(7/4), R s) := by ring
      _ ≤ _ := by gcongr
  have : 0 ≤ C2 * (τ ^ n * (√(A k) + τ)) := by positivity
  linarith

end BerndtssonZeros
