import Conjectures.BerndtssonZeros.Param
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Semiconvexity in the imaginary directions

Let `u ≤ 0` be smooth and plurisubharmonic at the points with real part in a cone over a ball. The
averages `∫ χ(x) u(λx + iy) dx` are semiconvex in `y`, with a constant that is controlled by
`∫ |u(λx)| dx`, uniformly in `λ` up to the imaginary axis.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace BerndtssonZeros

variable {n : ℕ}

/-- The smooth functions of Section 2: `u ≤ 0` and `u` is plurisubharmonic at all points whose real
part is in the closed cone over the ball of radius `3ρ` around `x₀`. -/
structure Good (u : (Fin n → ℂ) → ℝ) (x₀ : Fin n → ℝ) (ρ : ℝ) : Prop where
  c2 : ContDiff ℝ 2 u
  nonpos : ∀ z : Fin n → ℂ, ∀ s : ℝ, ∀ x ∈ closedBall x₀ (3 * ρ), 0 ≤ s → reV z = s • x → u z ≤ 0
  psh : ∀ z : Fin n → ℂ, ∀ s : ℝ, ∀ x ∈ closedBall x₀ (3 * ρ), 0 ≤ s → reV z = s • x →
    ∀ w, 0 ≤ levi u z w

/-- A continuous cutoff: `1` on the ball of radius `a`, `0` outside the ball of radius `b`. -/
noncomputable def ct (x₀ : Fin n → ℝ) (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  max 0 (min 1 ((b - dist x x₀) / (b - a)))

section ct

variable {x₀ x : Fin n → ℝ} {a b : ℝ}

lemma continuous_ct : Continuous (ct x₀ a b) := by unfold ct; fun_prop
lemma ct_nonneg : 0 ≤ ct x₀ a b x := le_max_left _ _
lemma ct_le_one : ct x₀ a b x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma ct_one (hab : a < b) (h : dist x x₀ ≤ a) : ct x₀ a b x = 1 := by
  have : 1 ≤ (b - dist x x₀) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [ct, min_eq_left this]; simp
lemma ct_zero (hab : a < b) (h : b ≤ dist x x₀) : ct x₀ a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
lemma ct_compact (hab : a < b) : HasCompactSupport (ct x₀ a b) :=
  HasCompactSupport.intro (isCompact_closedBall x₀ b) fun x hx => ct_zero hab (by
    rw [mem_closedBall, not_le] at hx; exact hx.le)
lemma ct_dist (hab : a < b) (h : ct x₀ a b x ≠ 0) : dist x x₀ ≤ b := by
  by_contra! hc; exact h (ct_zero hab hc.le)

end ct

/-- The weighted norm `∫ |u(ζx)| dx`. -/
noncomputable def NN (u : (Fin n → ℂ) → ℝ) (x₀ : Fin n → ℝ) (ρ : ℝ) (ζ : ℂ) : ℝ :=
  ∫ x, ct x₀ (9 / 4 * ρ) (5 / 2 * ρ) x * -u (cm ζ x)

variable {u : (Fin n → ℂ) → ℝ} {x₀ : Fin n → ℝ} {ρ : ℝ}

/-- Points near `ζ x` in the complex direction `ζ h`. -/
lemma Good.at (hu : Good u x₀ ρ) {ζ : ℂ} (hs : 0 < ζ.re) (hτ : |ζ.im| ≤ 2) {h x : Fin n → ℝ}
    (hh : ‖h‖ ≤ 1) {a b : ℝ} (ha : |a| ≤ ρ / 4) (hb : |b| ≤ ρ / 8 * ζ.re)
    (hx : dist x x₀ ≤ 5 / 2 * ρ) :
    u (cm ζ x + a • cm ζ h + b • cm (Complex.I * ζ) h) ≤ 0 ∧
      ∀ w, 0 ≤ levi u (cm ζ x + a • cm ζ h + b • cm (Complex.I * ζ) h) w := by
  have e : reV (cm ζ x + a • cm ζ h + b • cm (Complex.I * ζ) h) =
      ζ.re • (x + (a - b * ζ.im / ζ.re) • h) := by
    ext i
    simp [reV]
    field_simp
    ring
  have hm : x + (a - b * ζ.im / ζ.re) • h ∈ closedBall x₀ (3 * ρ) := by
    rw [mem_closedBall, dist_eq_norm] at *
    have h1 : |b * ζ.im / ζ.re| ≤ ρ / 4 := by
      rw [abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ hs]
      calc |b| * |ζ.im| ≤ (ρ / 8 * ζ.re) * 2 := by gcongr; exact (abs_nonneg b).trans hb
        _ = _ := by ring
    have h2 : ‖(a - b * ζ.im / ζ.re) • h‖ ≤ ρ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ |a - b * ζ.im / ζ.re| * 1 := by gcongr
        _ ≤ |a| + |b * ζ.im / ζ.re| := by rw [mul_one]; exact abs_sub _ _
        _ ≤ _ := by linarith
    calc ‖x + (a - b * ζ.im / ζ.re) • h - x₀‖ = ‖(x - x₀) + (a - b * ζ.im / ζ.re) • h‖ := by
          congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖(a - b * ζ.im / ζ.re) • h‖ := norm_add_le _ _
      _ ≤ 3 * ρ := by linarith
  exact ⟨hu.nonpos _ _ _ hm hs.le e, hu.psh _ _ _ hm hs.le e⟩

lemma Good.neg_c2 (hu : Good u x₀ ρ) : ContDiff ℝ 2 fun z => -u z := hu.c2.neg

lemma NN_nonneg (hu : Good u x₀ ρ) (hρ : 0 < ρ) {ζ : ℂ} (hs : 0 ≤ ζ.re) : 0 ≤ NN u x₀ ρ ζ := by
  refine integral_nonneg fun x => ?_
  by_cases hx : ct x₀ (9 / 4 * ρ) (5 / 2 * ρ) x = 0
  · simp [hx]
  have hd := ct_dist (by linarith) hx
  refine mul_nonneg ct_nonneg (neg_nonneg.2 (hu.nonpos _ ζ.re x ?_ hs (reV_cm ζ x)))
  rw [mem_closedBall]; linarith

/-- The average over a strip around the real points `ζx` is controlled by the real points. -/
lemma strip_n (hu : Good u x₀ ρ) (hρ : 0 < ρ) {ζ : ℂ} (hs : 0 < ζ.re) (hs2 : ζ.re ≤ 2)
    (hτ : |ζ.im| ≤ 2) {h : Fin n → ℝ} (hh : ‖h‖ ≤ 1) {η : ℝ} (hη : 0 < η) (hη2 : 16 * η ≤ ρ * ζ.re) :
    ∫ b in (-η)..η, ∫ x, ct x₀ (5 / 4 * ρ) (3 / 2 * ρ) x *
      -u (cm ζ x + b • cm (Complex.I * ζ) h) ≤ η * (8192 * NN u x₀ ρ ζ) := by
  have h8 : 8 * η ≤ ρ := by nlinarith
  set v : Fin n → ℂ := η • cm ζ h
  have hIv : Complex.I • v = η • cm (Complex.I * ζ) h := by
    simp only [v]; rw [smul_comm, cm_I_smul]
  set F := pav (ct x₀ (7 / 4 * ρ) (2 * ρ)) (fun z => -u z) (cm ζ) (fun _ => v)
    (fun _ => Complex.I • v)
  have hab : 7 / 4 * ρ < 2 * ρ := by linarith
  have cu := hu.c2.continuous
  have hF : C2 F _ _ _ _ := pav_C2 continuous_ct (ct_compact hab) hu.neg_c2 (cm ζ).continuous
    continuous_const continuous_const
  have pt : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, ∀ x, dist x x₀ ≤ 2 * ρ →
      u (cm ζ x + s • v + t • (Complex.I • v)) ≤ 0 ∧
        ∀ w, 0 ≤ levi u (cm ζ x + s • v + t • (Complex.I • v)) w := by
    intro s hs' t ht x hx
    have e : cm ζ x + s • v + t • (Complex.I • v) =
        cm ζ x + (s * η) • cm ζ h + (t * η) • cm (Complex.I * ζ) h := by
      rw [hIv]; simp only [v, smul_smul]
    rw [e]
    have a1 := abs_le.2 hs'; have a2 := abs_le.2 ht
    refine hu.at hs hτ hh ?_ ?_ (by linarith)
    · rw [abs_mul, abs_of_pos hη]; nlinarith
    · rw [abs_mul, abs_of_pos hη]; nlinarith
  have hst := strip hF (fun s hs' t ht => integral_nonneg fun x => by
      by_cases hx : ct x₀ (7 / 4 * ρ) (2 * ρ) x = 0
      · simp [hx]
      exact mul_nonneg ct_nonneg (neg_nonneg.2 (pt s hs' t ht x (ct_dist hab hx)).1))
    (fun s hs' t ht => by
      have c2 := continuous_fd2 hu.neg_c2
      rw [← integral_add (integrable_cutoff continuous_ct (ct_compact hab) (by fun_prop))
        (integrable_cutoff continuous_ct (ct_compact hab) (by fun_prop))]
      refine integral_nonpos fun x => ?_
      by_cases hx : ct x₀ (7 / 4 * ρ) (2 * ρ) x = 0
      · simp [hx]
      have h1 := (pt s hs' t ht x (ct_dist hab hx)).2 v
      have h2 : fderiv ℝ (fderiv ℝ fun z => -u z) = fun z => -fderiv ℝ (fderiv ℝ u) z := by
        have : (fderiv ℝ fun z => -u z) = fun z => -fderiv ℝ u z := by
          ext1 z; exact fderiv_fun_neg
        rw [this]; ext1 z; exact fderiv_fun_neg
      rw [← mul_add]
      refine mul_nonpos_of_nonneg_of_nonpos ct_nonneg ?_
      rw [h2]
      simp only [levi] at h1
      simp only [_root_.neg_apply]
      linarith)
  -- translation in the real direction
  have tr : ∀ s t : ℝ, F s t = ∫ x, ct x₀ (7 / 4 * ρ) (2 * ρ) (x - (s * η) • h) *
      -u (cm ζ x + (η * t) • cm (Complex.I * ζ) h) := fun s t => by
    rw [← integral_add_right_eq_self (fun x => ct x₀ (7 / 4 * ρ) (2 * ρ) (x - (s * η) • h) *
      -u (cm ζ x + (η * t) • cm (Complex.I * ζ) h)) ((s * η) • h)]
    simp only [F, pav]
    congr 1; ext x
    rw [add_sub_cancel_right, map_add, map_smul, hIv]
    simp only [v, smul_smul, mul_comm t η]
  have hd : ∀ (s : ℝ) (x : Fin n → ℝ), |s| ≤ 2 → dist (x - (s * η) • h) x ≤ ρ / 4 := fun s x hs => by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hη]
    have := abs_nonneg s
    calc |s| * η * ‖h‖ ≤ 2 * η * 1 := by gcongr
      _ ≤ _ := by linarith
  set RL : ℝ → ℝ := fun b => ∫ x, ct x₀ (5 / 4 * ρ) (3 / 2 * ρ) x *
      -u (cm ζ x + b • cm (Complex.I * ζ) h)
  have cRL : Continuous RL := continuous_cutoff_integral
    (f := fun (b : ℝ) x => -u (cm ζ x + b • cm (Complex.I * ζ) h)) continuous_ct
    (ct_compact (by linarith)) (by fun_prop)
  have low : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, RL (η * t) ≤ F s t := by
    intro s hs' t ht
    rw [tr]
    have a1 := abs_le.2 hs'; have a2 := abs_le.2 ht
    refine integral_mono (integrable_cutoff continuous_ct (ct_compact (by linarith)) (by fun_prop))
      ?_ fun x => ?_
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_ct.comp (by fun_prop)).mul (by fun_prop)
      · refine HasCompactSupport.mul_right ?_
        exact (ct_compact hab).comp_homeomorph (Homeomorph.subRight _)
    dsimp only
    have h0 := ct_nonneg (x₀ := x₀) (a := 7 / 4 * ρ) (b := 2 * ρ) (x := x - (s * η) • h)
    by_cases hx : dist x x₀ ≤ 5 / 2 * ρ
    · have hneg : u (cm ζ x + (η * t) • cm (Complex.I * ζ) h) ≤ 0 := by
        have := (hu.at hs hτ hh (a := 0) (b := η * t) (by simp; positivity) (by
          rw [abs_mul, abs_of_pos hη]; nlinarith) hx).1
        simpa using this
      refine mul_le_mul_of_nonneg_right ?_ (neg_nonneg.2 hneg)
      by_cases hx2 : ct x₀ (5 / 4 * ρ) (3 / 2 * ρ) x = 0
      · rw [hx2]; exact h0
      have := ct_dist (by linarith) hx2
      have h3 := dist_triangle (x - (s * η) • h) x x₀
      rw [ct_one hab (by linarith [hd s x (by linarith)])]
      exact ct_le_one
    · push Not at hx
      have h3 := dist_triangle x (x - (s * η) • h) x₀
      have h4 := hd s x (by linarith)
      rw [dist_comm] at h4
      rw [ct_zero (by linarith) (by linarith), ct_zero hab (by linarith)]
  have upp : ∀ s ∈ Icc (-2 : ℝ) 2, F s 0 ≤ NN u x₀ ρ ζ := by
    intro s hs'
    rw [tr]
    have a1 := abs_le.2 hs'
    simp only [mul_zero, zero_smul, add_zero]
    refine integral_mono ?_ (integrable_cutoff continuous_ct (ct_compact (by linarith))
      (by fun_prop)) fun x => ?_
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_ct.comp (by fun_prop)).mul (by fun_prop)
      · refine HasCompactSupport.mul_right ?_
        exact (ct_compact hab).comp_homeomorph (Homeomorph.subRight _)
    dsimp only
    by_cases hx : ct x₀ (7 / 4 * ρ) (2 * ρ) (x - (s * η) • h) = 0
    · rw [hx, zero_mul]
      by_cases hx2 : ct x₀ (9 / 4 * ρ) (5 / 2 * ρ) x = 0
      · simp [hx2]
      have h5 := ct_dist (by linarith) hx2
      exact mul_nonneg ct_nonneg (neg_nonneg.2 (hu.nonpos _ ζ.re x
        (by rw [mem_closedBall]; linarith) hs.le (reV_cm ζ x)))
    · have h5 := ct_dist hab hx
      have h3 := dist_triangle x (x - (s * η) • h) x₀
      have h4 := hd s x a1
      rw [dist_comm] at h4
      rw [ct_one (a := 9 / 4 * ρ) (by linarith) (by linarith)]
      refine mul_le_mul_of_nonneg_right ct_le_one (neg_nonneg.2 (hu.nonpos _ ζ.re x
        (by rw [mem_closedBall]; linarith) hs.le (reV_cm ζ x)))
  have i1 : bx (-1) 1 (-1) 1 (fun _ t => RL (η * t)) ≤ bx (-1) 1 (-1) 1 F :=
    bx_mono (by norm_num) (by norm_num) (by fun_prop) hF.c low
  have i2 : ∫ s in (-2 : ℝ)..2, F s 0 ≤ 4 * NN u x₀ ρ ζ := by
    have hc := hF.c
    calc _ ≤ ∫ _ in (-2 : ℝ)..2, NN u x₀ ρ ζ :=
          intervalIntegral.integral_mono_on (by norm_num)
            (by apply Continuous.intervalIntegrable; fun_prop) (by simp) upp
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have i3 : bx (-1) 1 (-1) 1 (fun _ t => RL (η * t)) = 2 * (η⁻¹ * ∫ b in (-η)..η, RL b) := by
    have := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) RL hη.ne'
    rw [bx, this, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_neg, mul_one]; norm_num
  rw [i3] at i1
  have i4 : η⁻¹ * ∫ b in (-η)..η, RL b ≤ 8192 * NN u x₀ ρ ζ := by linarith
  rwa [inv_mul_le_iff₀ hη] at i4

section deriv

variable {χ : (Fin n → ℝ) → ℝ}

lemma hasDerivAt_avg (hχ : Continuous χ) (hc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u)
    (ζ : ℂ) (v : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, χ x * u (cm ζ x + t • v))
      (∫ x, χ x * fderiv ℝ u (cm ζ x + t • v) v) t ∧
    HasDerivAt (fun t : ℝ => ∫ x, χ x * fderiv ℝ u (cm ζ x + t • v) v)
      (∫ x, χ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + t • v) v v) t := by
  have h := pav_C2 hχ hc hu (cm ζ).continuous (continuous_const (y := v))
    (continuous_const (y := (0 : Fin n → ℂ)))
  exact ⟨by simpa [pav] using h.ds t 0, by simpa using h.dss t 0⟩

lemma continuous_avg (hχ : Continuous χ) (hc : HasCompactSupport χ) {g : (Fin n → ℂ) → ℝ}
    (hg : Continuous g) (ζ : ℂ) (v : Fin n → ℂ) :
    Continuous fun t : ℝ => ∫ x, χ x * g (cm ζ x + t • v) :=
  continuous_cutoff_integral (f := fun (t : ℝ) x => g (cm ζ x + t • v)) hχ hc (by fun_prop)

/-- Two integrations by parts in `x`. -/
lemma parts_x2 (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u)
    (ζ : ℂ) (c : Fin n → ℂ) (h : Fin n → ℝ) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + c) (cm ζ h) (cm ζ h) =
      ∫ x, fderiv ℝ (fderiv ℝ χ) x h h * u (cm ζ x + c) := by
  have hχ1 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hχ2 : ContDiff ℝ 1 fun x => fderiv ℝ χ x h := hχ1.clm_apply contDiff_const
  have a := parts_x (hχ.of_le (by norm_num)) hc (contDiff_fderiv_apply hu (cm ζ h)) ζ c h
  have b := parts_x hχ2 (hc.fderiv_apply ℝ h) (hu.of_le (by norm_num)) ζ c h
  simp only [fderiv_fderiv_apply hu] at a
  rw [a, b, neg_neg]
  congr 1; ext x
  have := ((hχ1.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const h x)).fderiv
  rw [this]; simp

end deriv

/-- Bounds for the averages near the real points, uniform in the weight. -/
lemma weight_bound (hu : Good u x₀ ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {ζ : ℂ} (hs : 0 < ζ.re)
    (hs2 : ζ.re ≤ 2) (hτ : |ζ.im| ≤ 2) {h : Fin n → ℝ} (hh : ‖h‖ ≤ 1) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) {B : ℝ}
    (hB : ∀ x, dist x x₀ ≤ 5 / 4 * ρ → ψ x ≤ B ∧ -B ≤ fderiv ℝ (fderiv ℝ ψ) x h h)
    (h0 : ∀ x, 0 ≤ ψ x) (hsupp : ∀ x ∈ tsupport ψ, dist x x₀ ≤ 5 / 4 * ρ) {b : ℝ}
    (hb : |b| ≤ ρ * ζ.re / 32) :
    -∫ x, ψ x * u (cm ζ x + b • cm (Complex.I * ζ) h) ≤ 819200 * (B * NN u x₀ ρ ζ) ∧
    |∫ x, ψ x * fderiv ℝ u (cm ζ x + b • cm (Complex.I * ζ) h) (cm (Complex.I * ζ) h)| ≤
      6553600 * (B * NN u x₀ ρ ζ) / (ρ * ζ.re) := by
  set w : Fin n → ℂ := cm (Complex.I * ζ) h with hw
  have cu := hu.c2.continuous
  set RL : ℝ → ℝ := fun b => ∫ x, ct x₀ (5 / 4 * ρ) (3 / 2 * ρ) x * -u (cm ζ x + b • w)
  have cRL : Continuous RL :=
    continuous_avg (g := fun z => -u z) continuous_ct (ct_compact (by linarith)) (by fun_prop) ζ w
  have hη : 0 < ρ * ζ.re / 16 := by positivity
  have sgn : ∀ b ∈ Icc (-(ρ * ζ.re / 16)) (ρ * ζ.re / 16), ∀ x, dist x x₀ ≤ 3 / 2 * ρ →
      u (cm ζ x + b • w) ≤ 0 ∧ 0 ≤ levi u (cm ζ x + b • w) (cm ζ h) := by
    intro b hb x hx
    have := hu.at hs hτ hh (a := 0) (b := b) (by simp; positivity)
      (by have := abs_le.2 hb; nlinarith) (x := x) (by linarith)
    simp only [zero_smul, add_zero] at this
    exact ⟨this.1, this.2 _⟩
  have hB0 : 0 ≤ B := (h0 x₀).trans (hB x₀ (by simp; positivity)).1
  have dom : ∀ t ∈ Icc (-(ρ * ζ.re / 16)) (ρ * ζ.re / 16), ∀ (x : Fin n → ℝ) (r : ℝ),
      (dist x x₀ ≤ 5 / 4 * ρ → r ≤ B) → (¬ dist x x₀ ≤ 5 / 4 * ρ → r = 0) →
      r * -u (cm ζ x + t • w) ≤
        B * (ct x₀ (5 / 4 * ρ) (3 / 2 * ρ) x * -u (cm ζ x + t • w)) := by
    intro t ht x r h1 h2
    by_cases hx : dist x x₀ ≤ 5 / 4 * ρ
    · rw [ct_one (by linarith) hx, one_mul]
      exact mul_le_mul_of_nonneg_right (h1 hx) (neg_nonneg.2 (sgn t ht x (by linarith)).1)
    · rw [h2 hx, zero_mul]
      by_cases hx2 : ct x₀ (5 / 4 * ρ) (3 / 2 * ρ) x = 0
      · simp [hx2]
      exact mul_nonneg hB0 (mul_nonneg ct_nonneg
        (neg_nonneg.2 (sgn t ht x (ct_dist (by linarith) hx2)).1))
  have out : ∀ x, ¬ dist x x₀ ≤ 5 / 4 * ρ → x ∉ tsupport ψ := fun x hx h => hx (hsupp x h)
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have cψ2 : Continuous fun x => fderiv ℝ (fderiv ℝ ψ) x h h :=
    ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have sψ2 : HasCompactSupport fun x => fderiv ℝ (fderiv ℝ ψ) x h h :=
    HasCompactSupport.intro hc fun x hx => by
      have : x ∉ tsupport (fderiv ℝ (fderiv ℝ ψ)) := fun h =>
        hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport this]; simp
  have D := fun t => hasDerivAt_avg hψ.continuous hc hu.c2 ζ w t
  have cD2 : Continuous fun t : ℝ => ∫ x, ψ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + t • w) w w := by
    have c2 := continuous_fd2 hu.c2
    exact continuous_avg (g := fun z => fderiv ℝ (fderiv ℝ u) z w w) hψ.continuous hc
      (by fun_prop) ζ w
  have key := semiconcave_bound (η := ρ * ζ.re / 16) (I := 8192 * (B * NN u x₀ ρ ζ))
    (f := fun t => -∫ x, ψ x * u (cm ζ x + t • w)) (g := fun t => B * RL t) hη (by nlinarith)
    (fun t => (D t).1.neg) (fun t => (D t).2.neg) cD2.neg (by fun_prop) ?_ ?_ ?_ ?_ b
    (by rw [mem_Icc, ← abs_le]; linarith)
  · refine ⟨by linarith [key.1], ?_⟩
    have := key.2
    rw [abs_neg] at this
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  · intro t ht
    rw [← integral_neg]
    refine integral_nonneg fun x => ?_
    by_cases hx : dist x x₀ ≤ 5 / 4 * ρ
    · have := mul_nonneg (h0 x) (neg_nonneg.2 (sgn t ht x (by linarith)).1)
      simpa using this
    · simp [image_eq_zero_of_notMem_tsupport (out x hx)]
  · intro t ht
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrable_cutoff hψ.continuous hc (by fun_prop)).neg
      ((integrable_cutoff continuous_ct (ct_compact (by linarith)) (by fun_prop)).const_mul B)
      fun x => ?_
    have := dom t ht x (ψ x) (fun hx => (hB x hx).1) (fun hx =>
      image_eq_zero_of_notMem_tsupport (out x hx))
    linarith
  · intro t ht
    have c2 := continuous_fd2 hu.c2
    have e1 := parts_x2 hψ hc hu.c2 ζ (t • w) h
    have e2 : -∫ x, ψ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + t • w) w w ≤
        ∫ x, ψ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + t • w) (cm ζ h) (cm ζ h) := by
      rw [← integral_neg]
      refine integral_mono (integrable_cutoff hψ.continuous hc (by fun_prop)).neg
        (integrable_cutoff hψ.continuous hc (by fun_prop)) fun x => ?_
      dsimp only
      by_cases hx : dist x x₀ ≤ 5 / 4 * ρ
      · have h1 := (sgn t ht x (by linarith)).2
        rw [levi, cm_I_smul, ← hw] at h1
        nlinarith [mul_nonneg (h0 x) h1]
      · simp [image_eq_zero_of_notMem_tsupport (out x hx)]
    refine e2.trans ?_
    rw [e1, ← integral_const_mul]
    refine integral_mono ((cψ2.mul (by fun_prop)).integrable_of_hasCompactSupport sψ2.mul_right)
      ((integrable_cutoff continuous_ct (ct_compact (by linarith)) (by fun_prop)).const_mul B)
      fun x => ?_
    have := dom t ht x (-fderiv ℝ (fderiv ℝ ψ) x h h) (fun hx => by linarith [(hB x hx).2])
      (fun hx => by
        have h1 : x ∉ tsupport (fderiv ℝ (fderiv ℝ ψ)) := fun h =>
          out x hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
        rw [image_eq_zero_of_notMem_tsupport h1]; simp)
    linarith
  · rw [intervalIntegral.integral_const_mul]
    have := mul_le_mul_of_nonneg_left (strip_n hu hρ hs hs2 hτ hh hη (by linarith)) hB0
    linarith

/-- Second derivatives of compactly supported functions are bounded. -/
lemma second_bound {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hcf : HasCompactSupport f) :
    ∃ K, 0 ≤ K ∧ ∀ x, ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → |fderiv ℝ (fderiv ℝ f) x h h| ≤ K := by
  have e1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have e2 : Continuous (fderiv ℝ (fderiv ℝ f)) := e1.continuous_fderiv one_ne_zero
  obtain ⟨L, hL⟩ := (hcf.isCompact.prod (isCompact_closedBall (0 : Fin n → ℝ) 1)
    ).exists_bound_of_continuousOn
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ (fderiv ℝ f) p.1 p.2 p.2)
    (by fun_prop : Continuous _).continuousOn
  refine ⟨|L|, abs_nonneg L, fun x h hh => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hL (x, h) ⟨hx, by simpa using hh⟩).trans (le_abs_self L)
  · have : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
      hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport this]; simp

lemma exists_bump (x₀ : Fin n → ℝ) (hρ : 0 < ρ) : ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 ψ ∧
    HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
    (∀ x, dist x x₀ ≤ 9 / 8 * ρ → ψ x = 1) ∧ (∀ x ∈ tsupport ψ, dist x x₀ ≤ 5 / 4 * ρ) ∧
    ∃ L, 0 ≤ L ∧ ∀ x, ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → |fderiv ℝ (fderiv ℝ ψ) x h h| ≤ L := by
  let ψb : ContDiffBump x₀ := ⟨9 / 8 * ρ, 5 / 4 * ρ, by positivity, by linarith⟩
  refine ⟨ψb, ψb.contDiff, ψb.hasCompactSupport, fun x => ψb.nonneg, fun x => ψb.le_one,
    fun x hx => ψb.one_of_mem_closedBall hx, fun x hx => ?_,
    second_bound ψb.contDiff ψb.hasCompactSupport⟩
  rw [ψb.tsupport_eq] at hx; exact hx

/-- The bound for signed weights. -/
lemma signed_bound (x₀ : Fin n → ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C > 0, ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → ∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ 2 → |ζ.im| ≤ 2 →
      ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ b : ℝ, |b| ≤ ρ * ζ.re / 32 → ∀ θ : (Fin n → ℝ) → ℝ, ∀ K > 0,
      (∀ x, |θ x| ≤ K) → (∀ x, ¬ dist x x₀ ≤ 9 / 8 * ρ → x ∉ tsupport θ) →
      (Continuous θ → |∫ x, θ x * u (cm ζ x + b • cm (Complex.I * ζ) h)| ≤
        C * (K * NN u x₀ ρ ζ)) ∧
      (ContDiff ℝ 2 θ → (∀ x, |fderiv ℝ (fderiv ℝ θ) x h h| ≤ K) →
        |∫ x, θ x * fderiv ℝ u (cm ζ x + b • cm (Complex.I * ζ) h) (cm (Complex.I * ζ) h)| ≤
          C * (K * NN u x₀ ρ ζ) / ζ.re) := by
  obtain ⟨ψ, hψ, cψ, ψ0, ψle, ψ1, sψ, L, hL0, hψ2'⟩ := exists_bump x₀ hρ
  have e1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  refine ⟨2 * 6553600 * (L + 2) / ρ, by positivity, ?_⟩
  intro u hu ζ hs hs2 hτ h hh b hb θ K hK hθ hθs
  have cu := hu.c2.continuous
  have cu1 := continuous_fd hu.c2
  set N := NN u x₀ ρ ζ with hN
  have hN0 : 0 ≤ N := NN_nonneg hu hρ hs.le
  have hψ2 := fun x => hψ2' x h hh
  have W1 := weight_bound hu hρ hρ1 hs hs2 hτ hh hψ cψ (B := L + 2) (fun x _ =>
    ⟨(ψle x).trans (by linarith), by have := abs_le.1 (hψ2 x); linarith⟩) ψ0 sψ hb
  rw [← hN] at W1
  refine ⟨fun cθ => ?_, fun dθ hθ2 => ?_⟩
  · have cs : HasCompactSupport θ := HasCompactSupport.intro (isCompact_closedBall x₀ (9 / 8 * ρ))
      fun x hx => image_eq_zero_of_notMem_tsupport (hθs x hx)
    have h1 : |∫ x, θ x * u (cm ζ x + b • cm (Complex.I * ζ) h)| ≤
        ∫ x, K * (ψ x * -u (cm ζ x + b • cm (Complex.I * ζ) h)) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le
        ((integrable_cutoff hψ.continuous cψ (by fun_prop)).const_mul K)
        (Eventually.of_forall fun x => ?_)
      have hneg : dist x x₀ ≤ 5 / 4 * ρ → u (cm ζ x + b • cm (Complex.I * ζ) h) ≤ 0 := fun hx => by
        have := (hu.at hs hτ hh (a := 0) (b := b) (by simp; positivity) (by nlinarith)
          (x := x) (by linarith)).1
        simpa using this
      by_cases hx : dist x x₀ ≤ 9 / 8 * ρ
      · rw [ψ1 x hx, one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonpos (hneg (by linarith))]
        exact mul_le_mul_of_nonneg_right (hθ x) (neg_nonneg.2 (hneg (by linarith)))
      · rw [image_eq_zero_of_notMem_tsupport (hθs x hx), zero_mul, norm_zero]
        by_cases hx2 : x ∈ tsupport ψ
        · exact mul_nonneg hK.le (mul_nonneg (ψ0 x) (neg_nonneg.2 (hneg (sψ x hx2))))
        · simp [image_eq_zero_of_notMem_tsupport hx2]
    have h2 : ∫ x, K * (ψ x * -u (cm ζ x + b • cm (Complex.I * ζ) h)) =
        K * -∫ x, ψ x * u (cm ζ x + b • cm (Complex.I * ζ) h) := by
      rw [integral_const_mul, ← integral_neg]; simp
    rw [h2] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_left W1.1 hK.le)).trans ?_
    have h3 : 819200 * (L + 2) ≤ 2 * 6553600 * (L + 2) / ρ := by
      rw [le_div_iff₀ hρ]; nlinarith
    calc K * (819200 * ((L + 2) * N)) = 819200 * (L + 2) * (K * N) := by ring
      _ ≤ _ := by gcongr
  · have cs : HasCompactSupport θ := HasCompactSupport.intro (isCompact_closedBall x₀ (9 / 8 * ρ))
      fun x hx => image_eq_zero_of_notMem_tsupport (hθs x hx)
    have cθ := dθ.continuous
    have dθ1 : ContDiff ℝ 1 (fderiv ℝ θ) := dθ.fderiv_right (by norm_num)
    have F1 : fderiv ℝ (fun x => K * ψ x + θ x) = fun x => K • fderiv ℝ ψ x + fderiv ℝ θ x := by
      ext1 x
      have a1 := (hψ.differentiable two_ne_zero x).hasFDerivAt
      have a2 := (dθ.differentiable two_ne_zero x).hasFDerivAt
      exact ((a1.const_mul K).add a2).fderiv
    have F2 : ∀ x, fderiv ℝ (fderiv ℝ fun x => K * ψ x + θ x) x h h =
        K * fderiv ℝ (fderiv ℝ ψ) x h h + fderiv ℝ (fderiv ℝ θ) x h h := fun x => by
      rw [F1]
      have a1 := (e1.differentiable one_ne_zero x).hasFDerivAt
      have a2 := (dθ1.differentiable one_ne_zero x).hasFDerivAt
      rw [HasFDerivAt.fderiv (f := fun x => K • fderiv ℝ ψ x + fderiv ℝ θ x)
        ((a1.const_smul K).add a2)]; simp
    have W2 := weight_bound hu hρ hρ1 hs hs2 hτ hh (ψ := fun x => K * ψ x + θ x)
      ((contDiff_const.mul hψ).add dθ) (cψ.mul_left.add cs) (B := K * (L + 2)) (fun x _ => by
        have i1 := abs_le.1 (hθ x); have i2 := abs_le.1 (hθ2 x); have i3 := abs_le.1 (hψ2 x)
        have i4 : ψ x ≤ 1 := ψle x
        rw [F2]
        constructor <;> nlinarith) (fun x => by
        by_cases hx : dist x x₀ ≤ 9 / 8 * ρ
        · rw [ψ1 x hx]; linarith [(abs_le.1 (hθ x)).1]
        · rw [image_eq_zero_of_notMem_tsupport (hθs x hx), add_zero]
          exact mul_nonneg hK.le (ψ0 x)) (fun x hx => by
        by_contra hc
        refine absurd hx ?_
        have i1 : x ∉ tsupport ψ := fun h => hc (sψ x h)
        have i2 : x ∉ tsupport θ := hθs x (by linarith)
        rw [notMem_tsupport_iff_eventuallyEq] at i1 i2 ⊢
        filter_upwards [i1, i2] with y h1 h2
        simp [h1, h2]) hb
    rw [← hN] at W2
    have E : ∫ x, θ x * fderiv ℝ u (cm ζ x + b • cm (Complex.I * ζ) h) (cm (Complex.I * ζ) h) =
        (∫ x, (K * ψ x + θ x) *
          fderiv ℝ u (cm ζ x + b • cm (Complex.I * ζ) h) (cm (Complex.I * ζ) h)) -
        K * ∫ x, ψ x *
          fderiv ℝ u (cm ζ x + b • cm (Complex.I * ζ) h) (cm (Complex.I * ζ) h) := by
      rw [← integral_const_mul, ← integral_sub]
      · congr 1; ext x; ring
      · exact integrable_cutoff (by fun_prop) (cψ.mul_left.add cs) (by fun_prop)
      · exact (integrable_cutoff hψ.continuous cψ (by fun_prop)).const_mul K
    rw [E]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hK]
    refine (add_le_add W2.2 (mul_le_mul_of_nonneg_left W1.2 hK.le)).trans (le_of_eq ?_)
    field_simp; ring

/-- Uniform bounds for the directional derivatives of a test function. -/
lemma deriv_bounds {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ K > 0, ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ x, |fderiv ℝ χ x h| ≤ K ∧
      |fderiv ℝ (fderiv ℝ χ) x h h| ≤ K ∧
      |fderiv ℝ (fderiv ℝ fun x => fderiv ℝ χ x h) x h h| ≤ K := by
  have d1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  obtain ⟨K1, hK1⟩ := (hc.fderiv ℝ).exists_bound_of_continuous d1.continuous
  have hK10 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  obtain ⟨K2, hK20, hK2⟩ := second_bound (hχ.of_le (by simp)) hc
  set e : Fin n → (Fin n → ℝ) → ℝ := fun i x => fderiv ℝ χ x (Pi.single i 1)
  have de : ∀ i, ContDiff ℝ ∞ (e i) := fun i => d1.clm_apply contDiff_const
  choose K3 hK30 hK3 using fun i => second_bound ((de i).of_le (by simp)) (hc.fderiv_apply ℝ (Pi.single i 1))
  refine ⟨1 + K1 + |K2| + ∑ i, |K3 i|, by positivity, fun h hh x => ?_⟩
  have s0 : 0 ≤ ∑ i, |K3 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have : |fderiv ℝ χ x h| ≤ K1 := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ χ x‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K1 * 1 := by gcongr; exact hK1 x
        _ = _ := mul_one _
    linarith [abs_nonneg K2]
  · linarith [hK2 x h hh, le_abs_self K2]
  · have E0 : (fun x => fderiv ℝ χ x h) = fun x => ∑ i, h i * e i x := by
      ext x
      conv_lhs => rw [show h = ∑ i, h i • (Pi.single i 1 : Fin n → ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [e]
    have E1 : fderiv ℝ (fun x => fderiv ℝ χ x h) = fun x => ∑ i, h i • fderiv ℝ (e i) x := by
      rw [E0]; ext1 x
      refine HasFDerivAt.fderiv ?_
      exact HasFDerivAt.fun_sum fun i _ =>
        (((de i).differentiable (by simp) x).hasFDerivAt).const_mul (h i)
    have E2 : fderiv ℝ (fderiv ℝ fun x => fderiv ℝ χ x h) x =
        ∑ i, h i • fderiv ℝ (fderiv ℝ (e i)) x := by
      rw [E1]
      refine HasFDerivAt.fderiv ?_
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have : ContDiff ℝ 1 (fderiv ℝ (e i)) := (de i).fderiv_right (by simp)
      exact ((this.differentiable one_ne_zero x).hasFDerivAt).const_smul (h i)
    rw [E2]
    have : |(∑ i, h i • fderiv ℝ (fderiv ℝ (e i)) x) h h| ≤ ∑ i, |K3 i| := by
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have h1 : |h i| ≤ 1 := (norm_le_pi_norm h i).trans hh
      calc _ ≤ 1 * |K3 i| :=
            mul_le_mul h1 ((hK3 i x h hh).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    linarith [abs_nonneg K2]

set_option maxHeartbeats 800000 in
/-- **Semiconvexity.** The averages are semiconvex in the imaginary directions, uniformly up to the
imaginary axis of `ζ`. -/
theorem semiconvex (x₀ : Fin n → ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {χ : (Fin n → ℝ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχs : tsupport χ ⊆ closedBall x₀ ρ) :
    ∃ C > 0, ∀ u : (Fin n → ℂ) → ℝ, Good u x₀ ρ → ∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ 2 → |ζ.im| ≤ 2 →
      1 ≤ ‖ζ‖ → ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 → ∀ σ : ℝ, |σ| ≤ ρ / 32 →
      -(C * NN u x₀ ρ ζ) ≤ ∫ x, χ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + σ • cm Complex.I h)
        (cm Complex.I h) (cm Complex.I h) := by
  have cχ : HasCompactSupport χ := (isCompact_closedBall x₀ ρ).of_isClosed_subset
    (isClosed_tsupport χ) hχs
  obtain ⟨K, hK, hKb⟩ := deriv_bounds hχ cχ
  obtain ⟨C, hC, hCb⟩ := signed_bound x₀ hρ hρ1
  refine ⟨3 * (C * K), by positivity, ?_⟩
  intro u hu ζ hs hs2 hτ hζ h hh σ hσ
  have c2 := continuous_fd2 hu.c2
  set N := NN u x₀ ρ ζ with hN
  have hN0 : 0 ≤ N := NN_nonneg hu hρ hs.le
  have n2 : 0 < ζ.re ^ 2 + ζ.im ^ 2 := by positivity
  have n1 : 1 ≤ ζ.re ^ 2 + ζ.im ^ 2 := by
    have := Complex.sq_norm ζ
    rw [Complex.normSq_apply] at this
    nlinarith
  set α := ζ.im / (ζ.re ^ 2 + ζ.im ^ 2) with hα
  set β := ζ.re / (ζ.re ^ 2 + ζ.im ^ 2) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβs : β ≤ ζ.re := div_le_self hs.le n1
  have hαβ : α ^ 2 + β ^ 2 ≤ 1 := by
    have : α ^ 2 + β ^ 2 = 1 / (ζ.re ^ 2 + ζ.im ^ 2) := by rw [hα, hβ]; field_simp; ring
    rw [this, div_le_one n2]; exact n1
  have hα1 : |α| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hI : Complex.I = α * ζ + β * (Complex.I * ζ) := by
    apply Complex.ext
    · simp; rw [hα, hβ]; field_simp; ring
    · simp; rw [hα, hβ]; field_simp; ring
  set v : Fin n → ℂ := cm ζ h with hv
  set w : Fin n → ℂ := cm (Complex.I * ζ) h with hw
  have he : cm Complex.I h = α • v + β • w := by
    rw [hv, hw, cm_real_smul, cm_real_smul, ← cm_add_left, ← hI]
  set a := σ * α with ha
  have ha' : |a| ≤ ρ / 8 := by
    rw [ha, abs_mul]; nlinarith [abs_nonneg σ, abs_nonneg α]
  have hb' : |σ * β| ≤ ρ * ζ.re / 32 := by
    rw [abs_mul, abs_of_nonneg hβ0]
    calc |σ| * β ≤ ρ / 32 * ζ.re := by gcongr
      _ = _ := by ring
  have hshift : ∀ x, dist x x₀ ≤ dist (x - a • h) x₀ + ρ / 8 := fun x => by
    have h1 := dist_triangle x (x - a • h) x₀
    have h2 : dist x (x - a • h) ≤ ρ / 8 := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg a, norm_nonneg h]
    linarith
  -- translated weights
  set χa : (Fin n → ℝ) → ℝ := fun x => χ (x - a • h) with hχa
  have cχa : HasCompactSupport χa := cχ.comp_homeomorph (Homeomorph.subRight (a • h))
  have dχa : ContDiff ℝ ∞ χa := hχ.comp (contDiff_id.sub contDiff_const)
  have sχa : ∀ x, ¬ dist x x₀ ≤ 9 / 8 * ρ → x ∉ tsupport χa := fun x hx h' => by
    have h3 : tsupport χa ⊆ (fun x => x - a • h) ⁻¹' tsupport χ :=
      tsupport_comp_subset_preimage χ (by fun_prop)
    have := hχs (h3 h')
    rw [mem_closedBall] at this
    linarith [hshift x]
  have f1 : fderiv ℝ χa = fun x => fderiv ℝ χ (x - a • h) := funext fun x => fderiv_comp_sub _
  have f2 : ∀ x, fderiv ℝ (fderiv ℝ χa) x = fderiv ℝ (fderiv ℝ χ) (x - a • h) := fun x => by
    rw [f1]; exact fderiv_comp_sub _
  have f3 : ∀ x, fderiv ℝ (fderiv ℝ fun x => fderiv ℝ χa x h) x =
      fderiv ℝ (fderiv ℝ fun x => fderiv ℝ χ x h) (x - a • h) := fun x => by
    have : fderiv ℝ (fun x => fderiv ℝ χa x h) =
        fun x => fderiv ℝ (fun x => fderiv ℝ χ x h) (x - a • h) := by
      ext1 x; rw [f1]; exact fderiv_comp_sub (f := fun x => fderiv ℝ χ x h) _
    rw [this]; exact fderiv_comp_sub _
  have d1 : ContDiff ℝ ∞ (fderiv ℝ χa) := dχa.fderiv_right (by simp)
  have B1 := (hCb u hu ζ hs hs2 hτ h hh _ hb' (fun x => fderiv ℝ (fderiv ℝ χa) x h h) K hK
    (fun x => by rw [f2]; exact (hKb h hh _).2.1) (fun x hx => by
      have h1 : x ∉ tsupport (fderiv ℝ (fderiv ℝ χa)) := fun h =>
          sχa x hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
      rw [notMem_tsupport_iff_eventuallyEq] at h1 ⊢
      filter_upwards [h1] with y hy; rw [hy]; simp)).1
    (((d1.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const)
  have B2 := (hCb u hu ζ hs hs2 hτ h hh _ hb' (fun x => fderiv ℝ χa x h) K hK
    (fun x => by rw [f1]; exact (hKb h hh _).1) (fun x hx => by
      have h1 : x ∉ tsupport (fderiv ℝ χa) := fun h => sχa x hx (tsupport_fderiv_subset ℝ h)
      rw [notMem_tsupport_iff_eventuallyEq] at h1 ⊢
      filter_upwards [h1] with y hy; rw [hy]; simp)).2
    ((d1.clm_apply contDiff_const).of_le (by simp)) (fun x => by rw [f3]; exact (hKb h hh _).2.2)
  rw [← parts_x2 (dχa.of_le (by simp)) cχa hu.c2] at B1
  have P := parts_x (dχa.of_le (by simp)) cχa (contDiff_fderiv_apply hu.c2 w) ζ ((σ * β) • w) h
  simp only [fderiv_fderiv_apply hu.c2] at P
  rw [← abs_neg, ← P] at B2
  rw [← hv, ← hN] at B1
  rw [← hv, ← hN] at B2
  have T : ∫ x, χ x * fderiv ℝ (fderiv ℝ u) (cm ζ x + σ • cm Complex.I h)
        (cm Complex.I h) (cm Complex.I h) =
      ∫ x, χa x * fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w)
        (cm Complex.I h) (cm Complex.I h) := by
    rw [← integral_add_right_eq_self (fun x => χa x * fderiv ℝ (fderiv ℝ u)
      (cm ζ x + (σ * β) • w) (cm Complex.I h) (cm Complex.I h)) (a • h)]
    congr 1; ext x
    have : cm ζ (x + a • h) + (σ * β) • w = cm ζ x + σ • cm Complex.I h := by
      rw [map_add, map_smul, he, ← hv, smul_add, smul_smul, smul_smul, ← ha, add_assoc]
    rw [this, hχa]; simp
  rw [T]
  have low : (α ^ 2 - β ^ 2) * (∫ x, χa x * fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w) v v) +
      2 * α * β * (∫ x, χa x * fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w) v w) ≤
      ∫ x, χa x * fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w)
        (cm Complex.I h) (cm Complex.I h) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine integral_mono ?_ (integrable_cutoff dχa.continuous cχa (by fun_prop)) fun x => ?_
      · exact ((integrable_cutoff dχa.continuous cχa (by fun_prop)).const_mul _).add
          ((integrable_cutoff dχa.continuous cχa (by fun_prop)).const_mul _)
      dsimp only
      by_cases hx : dist x x₀ ≤ 9 / 8 * ρ
      · have h1 := (hu.at hs hτ hh (a := 0) (b := σ * β) (by simp; positivity) (by nlinarith)
          (x := x) (by linarith)).2 v
        rw [zero_smul, add_zero, ← hw] at h1
        rw [levi, hv, cm_I_smul, ← hw, ← hv] at h1
        have sy : fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w) w v =
            fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w) v w :=
          (hu.c2.contDiffAt.isSymmSndFDerivAt (by simp)) w v
        have h2 : 0 ≤ χa x := hχ0 _
        rw [he]
        simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
        rw [sy]
        nlinarith [mul_nonneg (mul_nonneg h2 (sq_nonneg β)) h1]
      · simp [image_eq_zero_of_notMem_tsupport (sχa x hx)]
    · exact (integrable_cutoff dχa.continuous cχa (by fun_prop)).const_mul _
    · exact (integrable_cutoff dχa.continuous cχa (by fun_prop)).const_mul _
  refine le_trans ?_ low
  set I1 := ∫ x, χa x * fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w) v v
  set I2 := ∫ x, χa x * fderiv ℝ (fderiv ℝ u) (cm ζ x + (σ * β) • w) v w
  have t1 : |(α ^ 2 - β ^ 2) * I1| ≤ C * (K * N) := by
    rw [abs_mul]
    calc _ ≤ 1 * (C * (K * N)) := by
          gcongr
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg β]
      _ = _ := one_mul _
  have t2 : |2 * α * β * I2| ≤ 2 * (C * (K * N)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hβ0]
    calc 2 * |α| * β * |I2| ≤ 2 * 1 * ζ.re * (C * (K * N) / ζ.re) := by gcongr
      _ = _ := by field_simp
  have := (abs_le.1 t1).1; have := (abs_le.1 t2).1
  linarith

end BerndtssonZeros
