import Conjectures.KrooLAlphaSpheres.Construction
import Conjectures.KrooLAlphaSpheres.HalfPlane
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Limits vanish at the points with a zero coordinate

Let `0 < α < 1`. If homogeneous polynomials whose degrees tend to infinity converge uniformly on
`lpSphere d α`, then the limit is zero at every point with a zero coordinate
(`limit_eq_zero_of_coord_eq_zero`). The same holds for limits of sums of two homogeneous
polynomials of degrees `N` and `N + 1`, along any family with `N → ∞`
(`pair_limit_eq_zero_of_coord_eq_zero`).

The restrictions of the polynomials to a line through the point, rescaled by `N ^ (-1 / α)`, are
bounded on the disc of radius `2` by Jensen's inequality in a half-plane. By the Schwarz lemma they
satisfy a Lipschitz condition at `0` that does not depend on `N`. The limit on the real line is a
multiple of `exp (|s| ^ α / α)`, so this multiple is zero.
-/

open Filter Topology Set MeasureTheory Real

namespace KrooLAlphaSpheres

variable {d : ℕ}

/-! ## Growth of polynomials bounded by `exp (|t| ^ α / α)` -/

/-- Polynomials bounded by `A * exp (|t| ^ α / α)` on the real line are bounded on the disc of
radius `2`, by a constant that depends only on `A` and `α`. -/
lemma exists_disc_bound {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {A : ℝ} (hA : 1 ≤ A) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Polynomial ℂ,
      (∀ t : ℝ, ‖P.eval (t : ℂ)‖ ≤ A * Real.exp (|t| ^ α / α)) →
      ∀ s : ℂ, ‖s‖ ≤ 2 → ‖P.eval s‖ ≤ M := by
  have hA0 : 0 < A := one_pos.trans_le hA
  set g : ℝ → ℝ := fun τ ↦ Real.log A * (1 + τ ^ 2)⁻¹ +
    4 ^ α / α * (1 + ‖τ‖ ^ 2) ^ (-(2 - α) / 2) with hg
  have hgi : Integrable g :=
    (integrable_inv_one_add_sq.const_mul _).add
      ((integrable_rpow_neg_one_add_norm_sq (by simp; linarith)).const_mul _)
  refine ⟨Real.exp (π⁻¹ * ∫ τ, g τ) + A * Real.exp (2 ^ α / α), by positivity, fun P hP s hs ↦ ?_⟩
  have hx : |s.re| ≤ 2 := (Complex.abs_re_le_norm s).trans hs
  have hy : |s.im| ≤ 2 := (Complex.abs_im_le_norm s).trans hs
  by_cases him : s.im = 0
  · have h1 : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [h1]
    refine (hP s.re).trans (le_add_of_nonneg_of_le (Real.exp_pos _).le ?_)
    gcongr
  by_cases h0 : P.eval s = 0
  · rw [h0, norm_zero]; positivity
  have hP0 : P ≠ 0 := by rintro rfl; simp at h0
  have hs' : (s.re : ℂ) + s.im * Complex.I = s := Complex.re_add_im s
  obtain ⟨h1, h2⟩ := jensen_tau hP0 s.re him
  rw [hs'] at h2
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 h0)]
  refine (h2 h0).trans (mul_le_mul_of_nonneg_left (integral_mono h1 hgi fun τ ↦ ?_) (by positivity))
  have h3 : 0 < 1 + τ ^ 2 := by positivity
  have h4 : Real.log ‖P.eval ((s.re + s.im * τ : ℝ) : ℂ)‖ ≤
      Real.log A + |s.re + s.im * τ| ^ α / α := by
    rcases eq_or_ne (P.eval ((s.re + s.im * τ : ℝ) : ℂ)) 0 with h | h
    · rw [h, norm_zero, Real.log_zero]
      have := Real.log_nonneg hA
      positivity
    · refine (Real.log_le_log (norm_pos_iff.2 h) (hP _)).trans_eq ?_
      rw [Real.log_mul hA0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h5 : |s.re + s.im * τ| ≤ 4 * (1 + τ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have e1 : 1 ≤ √(1 + τ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg τ])
    have e2 : |τ| ≤ √(1 + τ ^ 2) := Real.abs_le_sqrt (by linarith)
    calc _ ≤ |s.re| + |s.im * τ| := abs_add_le _ _
      _ ≤ 2 + 2 * |τ| := by rw [abs_mul]; gcongr
      _ ≤ _ := by linarith
  have h6 : |s.re + s.im * τ| ^ α ≤ 4 ^ α * (1 + τ ^ 2) ^ (α / 2) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) h5 hα.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h3.le]
    congr 2
    ring
  have h7 : (1 + τ ^ 2) ^ (α / 2) * (1 + τ ^ 2)⁻¹ = (1 + ‖τ‖ ^ 2) ^ (-(2 - α) / 2) := by
    rw [Real.norm_eq_abs, sq_abs, ← Real.rpow_neg_one (1 + τ ^ 2), ← Real.rpow_add h3]
    congr 1
    ring
  calc Real.log ‖P.eval ((s.re + s.im * τ : ℝ) : ℂ)‖ * (1 + τ ^ 2)⁻¹
      ≤ (Real.log A + 4 ^ α * (1 + τ ^ 2) ^ (α / 2) / α) * (1 + τ ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (h4.trans ?_) (by positivity)
        gcongr
    _ = g τ := by rw [hg]; dsimp only; rw [← h7]; ring

/-- A bound on the disc of radius `2` gives a Lipschitz condition at `0`. -/
lemma dist_eval_le {P : Polynomial ℂ} {M : ℝ} (hM : ∀ s : ℂ, ‖s‖ ≤ 2 → ‖P.eval s‖ ≤ M)
    {s : ℂ} (hs : ‖s‖ < 2) : ‖P.eval s - P.eval 0‖ ≤ M * ‖s‖ := by
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun s ↦ P.eval s) (c := 0) (R₁ := 2)
    (R₂ := 2 * M) (z := s) P.differentiable.differentiableOn (fun w hw ↦ ?_) (by simpa using hs)
  · rw [dist_eq_norm, dist_zero_right] at h1
    refine h1.trans_eq ?_
    ring
  · rw [Metric.mem_closedBall, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [hM w (by simpa using (Metric.mem_ball.1 hw).le), hM 0 (by simp)]

/-! ## Restriction to a line -/

/-- The restriction of a polynomial to the line through `z` in direction `j`, with step `δ`. -/
lemma exists_line_polynomial (p : MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) {j : Fin d}
    (hz : z j = 0) (δ : ℝ) :
    ∃ P : Polynomial ℂ, ∀ s : ℝ, P.eval (s : ℂ) =
      ((MvPolynomial.eval (Function.update z j (s * δ)) p : ℝ) : ℂ) := by
  set Q : Polynomial ℝ := MvPolynomial.aeval
    (fun k ↦ Polynomial.C (z k) + if k = j then Polynomial.C δ * Polynomial.X else 0) p with hQ
  refine ⟨Q.map (algebraMap ℝ ℂ), fun s ↦ ?_⟩
  have h1 : Q.eval s = MvPolynomial.eval (Function.update z j (s * δ)) p := by
    have h2 : ((Polynomial.aeval s).comp (MvPolynomial.aeval fun k ↦ Polynomial.C (z k) +
        if k = j then Polynomial.C δ * Polynomial.X else 0) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) =
        MvPolynomial.aeval (Function.update z j (s * δ)) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      rcases eq_or_ne k j with rfl | hk
      · simp only [hz, map_zero, ite_true, zero_add, AlgHom.comp_apply, MvPolynomial.aeval_X,
          map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Function.update_self]
        exact mul_comm _ _
      · simp [hk]
    have h3 := DFunLike.congr_fun h2 p
    rw [AlgHom.comp_apply, ← hQ, MvPolynomial.aeval_eq_eval] at h3
    simpa using h3
  rw [← h1]
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) s

lemma sum_abs_update_rpow {α : ℝ} (hα : 0 < α) {z : Fin d → ℝ} (hz : z ∈ lpSphere d α) {j : Fin d}
    (hzj : z j = 0) (t : ℝ) : ∑ i, |Function.update z j t i| ^ α = 1 + |t| ^ α := by
  have h1 : ∑ i, |z i| ^ α = 1 := hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1 ⊢
  rw [hzj, abs_zero, Real.zero_rpow hα.ne', zero_add] at h1
  rw [Function.update_self, add_comm, ← h1]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-! ## The limit -/

/-- Let `0 < α < 1`. A uniform limit on `lpSphere d α` of homogeneous polynomials whose degrees
tend to infinity is zero at all points with a zero coordinate. -/
theorem limit_eq_zero_of_coord_eq_zero {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {ι : Type*}
    {l : Filter ι} [l.NeBot] {N : ι → ℕ} (hN : Tendsto N l atTop)
    {p : ι → MvPolynomial (Fin d) ℝ} (hp : ∀ i, (p i).IsHomogeneous (N i))
    {f : lpSphere d α → ℝ}
    (hf : TendstoUniformly (fun i (x : lpSphere d α) ↦ MvPolynomial.eval (x : Fin d → ℝ) (p i)) f l)
    (z : lpSphere d α) {j : Fin d} (hz : (z : Fin d → ℝ) j = 0) : f z = 0 := by
  have hcomp : CompactSpace (lpSphere d α) := isCompact_iff_compactSpace.1 (isCompact_lpSphere d hα)
  have hfc : Continuous f := hf.continuous (Frequently.of_forall fun i ↦
    (restrict (lpSphere d α) (p i)).continuous)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  set A := |B| + 1 with hA
  have hA1 : 1 ≤ A := by linarith [abs_nonneg B]
  obtain ⟨M, hM0, hM⟩ := exists_disc_bound hα hα1 hA1
  -- the rescaled restrictions to the line
  set δ : ι → ℝ := fun i ↦ (N i : ℝ) ^ (-(1 / α)) with hδ
  choose P hP using fun i ↦ exists_line_polynomial (p i) (z : Fin d → ℝ) hz (δ i)
  set u : ℝ → ι → Fin d → ℝ := fun s i ↦ Function.update (z : Fin d → ℝ) j (s * δ i) with hu
  have hNpos : ∀ᶠ i in l, 0 < N i := hN.eventually (eventually_gt_atTop 0)
  have hsum : ∀ s i, 0 < N i → ∑ k, |u s i k| ^ α = 1 + |s| ^ α / N i := by
    intro s i hi
    have h0 : (0 : ℝ) < N i := by exact_mod_cast hi
    have h1 : |δ i| ^ α = (N i : ℝ)⁻¹ := by
      have h2 : 0 ≤ δ i := Real.rpow_nonneg h0.le _
      rw [abs_of_nonneg h2, hδ, ← Real.rpow_mul h0.le, show -(1 / α) * α = -1 by field_simp,
        Real.rpow_neg_one]
    rw [hu, sum_abs_update_rpow hα z.2 hz, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _), h1, div_eq_mul_inv]
  have hsum0 : ∀ s i, 0 < N i → 0 < ∑ k, |u s i k| ^ α := fun s i hi ↦ by
    rw [hsum s i hi]; positivity
  have hgauge : ∀ s i, 0 < N i → lpGauge α (u s i) ^ N i =
      ((1 + |s| ^ α / N i) ^ N i) ^ (1 / α) := by
    intro s i hi
    rw [lpGauge, hsum s i hi, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
  have heval : ∀ s i, 0 < N i → MvPolynomial.eval (u s i) (p i) =
      ((1 + |s| ^ α / N i) ^ N i) ^ (1 / α) *
        MvPolynomial.eval ((lpGauge α (u s i))⁻¹ • u s i) (p i) := fun s i hi ↦ by
    rw [← hgauge s i hi]
    exact eval_eq_gauge_pow_mul (hp i) (hsum0 s i hi)
  -- the bound on the real line
  have hbound : ∀ᶠ i in l, ∀ t : ℝ, ‖(P i).eval (t : ℂ)‖ ≤ A * Real.exp (|t| ^ α / α) := by
    filter_upwards [hNpos, Metric.tendstoUniformly_iff.1 hf 1 one_pos] with i hi h1 t
    have h0 : (0 : ℝ) < N i := by exact_mod_cast hi
    rw [hP, Complex.norm_real, Real.norm_eq_abs, show Function.update (z : Fin d → ℝ) j (t * δ i) =
      u t i from rfl, heval t i hi, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    have h2 : |MvPolynomial.eval ((lpGauge α (u t i))⁻¹ • u t i) (p i)| ≤ A := by
      have h3 := h1 ⟨_, inv_lpGauge_smul_mem hα (hsum0 t i hi)⟩
      have h4 := hB ⟨_, inv_lpGauge_smul_mem hα (hsum0 t i hi)⟩ (mem_univ _)
      rw [dist_comm, Real.dist_eq] at h3
      rw [Real.norm_eq_abs] at h4
      have h5 := abs_sub_abs_le_abs_sub
        (MvPolynomial.eval ((lpGauge α (u t i))⁻¹ • u t i) (p i))
        (f ⟨_, inv_lpGauge_smul_mem hα (hsum0 t i hi)⟩)
      have h6 := h5.trans h3.le
      linarith [le_abs_self B]
    have h7 : ((1 + |t| ^ α / N i) ^ N i) ^ (1 / α) ≤ Real.exp (|t| ^ α / α) := by
      have h8 : (1 + |t| ^ α / N i) ^ N i ≤ Real.exp (|t| ^ α) := by
        have h9 := Real.add_one_le_exp (|t| ^ α / N i)
        refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le h9) (N i)).trans_eq ?_
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0.ne']
      refine (Real.rpow_le_rpow (by positivity) h8 (by positivity)).trans_eq ?_
      rw [← Real.exp_mul, mul_one_div]
    exact mul_le_mul h2 h7 (by positivity) (by positivity)
  -- the limit on the real line
  have hδ0 : Tendsto δ l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp (tendsto_natCast_atTop_atTop.comp hN)
  have hlim : ∀ s : ℝ, Tendsto (fun i ↦ MvPolynomial.eval (u s i) (p i)) l
      (𝓝 (Real.exp (|s| ^ α / α) * f z)) := by
    intro s
    have hu0 : Tendsto (u s) l (𝓝 (z : Fin d → ℝ)) := by
      have h1 : Tendsto (fun i ↦ s * δ i) l (𝓝 ((z : Fin d → ℝ) j)) := by
        rw [hz]; simpa using hδ0.const_mul s
      have h2 := (tendsto_const_nhds (x := (z : Fin d → ℝ)) (f := l)).update j h1
      rwa [Function.update_eq_self] at h2
    have hg : Tendsto (fun i ↦ (lpGauge α (u s i))⁻¹) l (𝓝 1) := by
      have h1 : Continuous fun x : Fin d → ℝ ↦ lpGauge α x := by
        refine (Real.continuous_rpow_const (by positivity)).comp ?_
        exact continuous_finsetSum _ fun i _ ↦
          (Real.continuous_rpow_const hα.le).comp (continuous_apply i).abs
      have h2 : lpGauge α (z : Fin d → ℝ) = 1 := by
        rw [lpGauge, show ∑ i, |(z : Fin d → ℝ) i| ^ α = 1 from z.2, Real.one_rpow]
      have h3 := (h1.tendsto (z : Fin d → ℝ)).comp hu0
      rw [h2] at h3
      simpa using h3.inv₀ one_ne_zero
    have hy : Tendsto (fun i ↦ (lpGauge α (u s i))⁻¹ • u s i) l (𝓝 (z : Fin d → ℝ)) := by
      simpa using hg.smul hu0
    have hval : Tendsto (fun i ↦ MvPolynomial.eval ((lpGauge α (u s i))⁻¹ • u s i) (p i)) l
        (𝓝 (f z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨V, hV, hVf⟩ := mem_nhds_subtype _ z _ |>.1
        (hfc.continuousAt.eventually (Metric.ball_mem_nhds (f z) (half_pos hε)))
      filter_upwards [hy.eventually hV, hNpos,
        Metric.tendstoUniformly_iff.1 hf (ε / 2) (half_pos hε)] with i h1 hi h2
      have h3 := hVf (a := ⟨_, inv_lpGauge_smul_mem hα (hsum0 s i hi)⟩) h1
      have h4 := h2 ⟨_, inv_lpGauge_smul_mem hα (hsum0 s i hi)⟩
      rw [dist_comm] at h4
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add h4 h3).trans_eq (add_halves ε))
    have hexp : Tendsto (fun i ↦ ((1 + |s| ^ α / N i) ^ N i) ^ (1 / α)) l
        (𝓝 (Real.exp (|s| ^ α / α))) := by
      have h1 := ((Real.tendsto_one_add_div_pow_exp (|s| ^ α)).comp hN).rpow_const
        (p := 1 / α) (Or.inl (Real.exp_pos _).ne')
      rwa [← Real.exp_mul, mul_one_div] at h1
    refine (hexp.mul hval).congr' ?_
    filter_upwards [hNpos] with i hi
    exact (heval s i hi).symm
  -- comparison near zero
  have hkey : ∀ s ∈ Ioo (0 : ℝ) 1, |f z| ≤ α * M * s ^ (1 - α) := by
    intro s hs
    have h1 : |Real.exp (|s| ^ α / α) * f z - f z| ≤ M * s := by
      have h0 := hlim 0
      rw [abs_zero, Real.zero_rpow hα.ne', zero_div, Real.exp_zero, one_mul] at h0
      refine le_of_tendsto ((hlim s).sub h0).abs ?_
      filter_upwards [hbound] with i hi
      have h2 := dist_eval_le (hM (P i) hi) (s := (s : ℂ))
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; linarith [hs.2])
      rw [hP, ← Complex.ofReal_zero, hP, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1] at h2
      exact h2
    rw [abs_of_pos hs.1, ← sub_one_mul, abs_mul] at h1
    have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs.1 _
    have h3 : s ^ α / α ≤ |Real.exp (s ^ α / α) - 1| :=
      (le_sub_iff_add_le.2 (Real.add_one_le_exp _)).trans (le_abs_self _)
    have h4 : s ^ α / α * |f z| ≤ M * s :=
      (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans h1
    have h5 : s = s ^ α * s ^ (1 - α) := by
      rw [← Real.rpow_add hs.1, add_sub_cancel, Real.rpow_one]
    have h6 : s ^ α * |f z| ≤ s ^ α * (α * M * s ^ (1 - α)) := by
      have h7 : s ^ α * |f z| ≤ α * (M * s) := by
        have := mul_le_mul_of_nonneg_left h4 hα.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hα.ne'] at this
      refine h7.trans_eq ?_
      nth_rewrite 1 [h5]
      ring
    exact le_of_mul_le_mul_left h6 hsα
  have hlast : Tendsto (fun s : ℝ ↦ α * M * s ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - α)).tendsto 0).const_mul (α * M)
    rw [Real.zero_rpow (by linarith), mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h1 : |f z| ≤ 0 := by
    refine ge_of_tendsto hlast ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    exact hkey s hs
  exact abs_nonpos_iff.1 h1

lemma eval_neg_of_isHomogeneous {n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (x : Fin d → ℝ) : MvPolynomial.eval (-x) h = (-1) ^ n * MvPolynomial.eval x h := by
  rw [← eval_smul_of_isHomogeneous hh, neg_one_smul]

/-- Let `0 < α < 1`. A uniform limit on `lpSphere d α` of sums `g i + h i` of homogeneous
polynomials of degrees `N i` and `N i + 1`, where `N i → ∞`, is zero at all points with a zero
coordinate. -/
theorem pair_limit_eq_zero_of_coord_eq_zero {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {ι : Type*}
    {l : Filter ι} [l.NeBot] {N : ι → ℕ} (hN : Tendsto N l atTop)
    {g h : ι → MvPolynomial (Fin d) ℝ} (hg : ∀ i, (g i).IsHomogeneous (N i))
    (hh : ∀ i, (h i).IsHomogeneous (N i + 1)) {f : lpSphere d α → ℝ}
    (hf : TendstoUniformly (fun i (x : lpSphere d α) ↦
      MvPolynomial.eval (x : Fin d → ℝ) (g i) + MvPolynomial.eval (x : Fin d → ℝ) (h i)) f l)
    (z : lpSphere d α) {j : Fin d} (hz : (z : Fin d → ℝ) j = 0) : f z = 0 := by
  classical
  have hneg : ∀ x : lpSphere d α, -(x : Fin d → ℝ) ∈ lpSphere d α := fun x ↦ by
    change ∑ i, |(-(x : Fin d → ℝ)) i| ^ α = 1
    simpa using (show ∑ i, |(x : Fin d → ℝ) i| ^ α = 1 from x.2)
  set ν : lpSphere d α → lpSphere d α := fun x ↦ ⟨-(x : Fin d → ℝ), hneg x⟩ with hν
  have hf' := hf.comp ν
  -- the parts of even and of odd degree
  set e : ι → MvPolynomial (Fin d) ℝ := fun i ↦ if Even (N i) then g i else h i with he
  set o : ι → MvPolynomial (Fin d) ℝ := fun i ↦ if Even (N i) then h i else g i with ho
  have hE : TendstoUniformly (fun i (x : lpSphere d α) ↦ MvPolynomial.eval (x : Fin d → ℝ) (e i))
      (fun x ↦ 2⁻¹ * (f x + f (ν x))) l := by
    rw [Metric.tendstoUniformly_iff] at hf hf' ⊢
    intro ε hε
    filter_upwards [hf ε hε, hf' ε hε] with i h1 h2 x
    have h3 := h1 x
    have h4 := h2 x
    simp only [Function.comp_apply, hν, eval_neg_of_isHomogeneous (hg i),
      eval_neg_of_isHomogeneous (hh i), Real.dist_eq, he] at h3 h4 ⊢
    rw [abs_lt] at h3 h4 ⊢
    split_ifs with hi
    · rw [hi.neg_one_pow, hi.add_one.neg_one_pow] at h4
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · rw [Nat.not_even_iff_odd] at hi
      rw [hi.neg_one_pow, hi.add_one.neg_one_pow] at h4
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hO : TendstoUniformly (fun i (x : lpSphere d α) ↦ MvPolynomial.eval (x : Fin d → ℝ) (o i))
      (fun x ↦ 2⁻¹ * (f x - f (ν x))) l := by
    rw [Metric.tendstoUniformly_iff] at hf hf' ⊢
    intro ε hε
    filter_upwards [hf ε hε, hf' ε hε] with i h1 h2 x
    have h3 := h1 x
    have h4 := h2 x
    simp only [Function.comp_apply, hν, eval_neg_of_isHomogeneous (hg i),
      eval_neg_of_isHomogeneous (hh i), Real.dist_eq, ho] at h3 h4 ⊢
    rw [abs_lt] at h3 h4 ⊢
    split_ifs with hi
    · rw [hi.neg_one_pow, hi.add_one.neg_one_pow] at h4
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · rw [Nat.not_even_iff_odd] at hi
      rw [hi.neg_one_pow, hi.add_one.neg_one_pow] at h4
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h1 := limit_eq_zero_of_coord_eq_zero hα hα1
    (N := fun i ↦ if Even (N i) then N i else N i + 1)
    (tendsto_atTop_mono (fun i ↦ by split_ifs <;> omega) hN)
    (fun i ↦ by simp only [he]; split_ifs; exacts [hg i, hh i]) hE z hz
  have h2 := limit_eq_zero_of_coord_eq_zero hα hα1
    (N := fun i ↦ if Even (N i) then N i + 1 else N i)
    (tendsto_atTop_mono (fun i ↦ by split_ifs <;> omega) hN)
    (fun i ↦ by simp only [ho]; split_ifs; exacts [hh i, hg i]) hO z hz
  linarith

end KrooLAlphaSpheres
