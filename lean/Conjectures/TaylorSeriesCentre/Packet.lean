import Conjectures.TaylorSeriesCentre.Compression
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 2: wave packets with a small norm for all other strengths of the chirp

`hat F` is the Fourier transform with the normalization of the text, `chirpNorm c F` is
`𝒩_c(F)`. The main result is `exists_packet` (Lemma 2).
-/

namespace TaylorSeriesCentre

open MeasureTheory Real FourierTransform SchwartzMap

noncomputable section

/-- The Fourier transform `(1 / 2π) ∫ F(x) e^{-iξx} dx`. -/
def hat (F : ℝ → ℂ) (ξ : ℝ) : ℂ := (2 * π : ℂ)⁻¹ * ∫ x : ℝ, F x * Complex.exp (-(Complex.I * ξ * x))

/-- The function `e_c(x) = e^{-icx²/2}`. -/
def chirp (c x : ℝ) : ℂ := Complex.exp (-(Complex.I * c * x ^ 2 / 2))

/-- The norm `𝒩_c(F)`: the integral of `|hat (F e_c)|`. -/
def chirpNorm (c : ℝ) (F : ℝ → ℂ) : ℝ := ∫ ξ : ℝ, ‖hat (fun x => F x * chirp c x) ξ‖

lemma hat_eq (F : ℝ → ℂ) (ξ : ℝ) : hat F ξ = (2 * π : ℂ)⁻¹ * 𝓕 F (ξ / (2 * π)) := by
  rw [hat, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

lemma norm_hat (F : ℝ → ℂ) (ξ : ℝ) : ‖hat F ξ‖ = (2 * π)⁻¹ * ‖𝓕 F (ξ / (2 * π))‖ := by
  rw [hat_eq, norm_mul, norm_inv]
  congr 2
  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma integral_norm_hat (F : ℝ → ℂ) : ∫ ξ, ‖hat F ξ‖ = ∫ u, ‖𝓕 F u‖ := by
  simp_rw [norm_hat]
  rw [integral_const_mul, Measure.integral_comp_div (fun u => ‖𝓕 F u‖) (2 * π),
    abs_of_pos (by positivity), smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

/-! ### Oscillating factors -/

lemma hasTemperateGrowth_exp : (fun x : ℝ => Complex.exp (Complex.I * x)).HasTemperateGrowth := by
  have hd : ∀ n : ℕ, iteratedDeriv n (fun x : ℝ => Complex.exp (Complex.I * x)) =
      fun x : ℝ => Complex.I ^ n * Complex.exp (Complex.I * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
      have := (h1.cexp.const_mul (Complex.I ^ n)).deriv
      rw [this]; ring
  refine ⟨(contDiff_const.mul Complex.ofRealCLM.contDiff).cexp, fun n => ⟨0, 1, fun x => ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd]
  simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

lemma hasTemperateGrowth_phase (p c : ℝ) :
    (fun x : ℝ => Complex.exp (Complex.I * ((p * x - c * x ^ 2 / 2 : ℝ) : ℂ))).HasTemperateGrowth := by
  have h : (fun x : ℝ => p * x - c * x ^ 2 / 2).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact hasTemperateGrowth_exp.comp h

/-- The Schwartz function `e^{i(px - cx²/2)} G(x - a)`. -/
def piece (G : 𝓢(ℝ, ℂ)) (a p c : ℝ) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun x : ℝ => Complex.exp (Complex.I * ((p * x - c * x ^ 2 / 2 : ℝ) : ℂ)))
    (compSubConstCLM ℂ a G)

lemma piece_apply (G : 𝓢(ℝ, ℂ)) (a p c x : ℝ) : piece G a p c x =
    Complex.exp (Complex.I * ((p * x - c * x ^ 2 / 2 : ℝ) : ℂ)) * G (x - a) := by
  rw [piece, smulLeftCLM_apply_apply (hasTemperateGrowth_phase p c), compSubConstCLM_apply,
    smul_eq_mul]

lemma norm_phase (y : ℝ) : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y

lemma norm_piece (G : 𝓢(ℝ, ℂ)) (a p c x : ℝ) : ‖piece G a p c x‖ = ‖G (x - a)‖ := by
  rw [piece_apply, norm_mul, norm_phase, one_mul]

lemma norm_deriv_piece_le (G : 𝓢(ℝ, ℂ)) (a p c x : ℝ) : ‖deriv (piece G a p c) x‖ ≤
    |p - c * x| * ‖G (x - a)‖ + ‖deriv G (x - a)‖ := by
  have h0 : HasDerivAt (fun x : ℝ => p * x - c * x ^ 2 / 2) (p - c * x) x := by
    have h1 := ((hasDerivAt_id' x).const_mul p).fun_sub
      ((((hasDerivAt_id' x).fun_pow 2).const_mul c).div_const 2)
    convert h1 using 1
    norm_num; ring
  have h2 := (h0.ofReal_comp.const_mul Complex.I).cexp
  have h3 : HasDerivAt (fun x => G (x - a)) (deriv G (x - a)) x :=
    (G.differentiableAt (x := x - a)).hasDerivAt.comp_sub_const x a
  have h4 : (piece G a p c : ℝ → ℂ) = fun x =>
      Complex.exp (Complex.I * ((p * x - c * x ^ 2 / 2 : ℝ) : ℂ)) * G (x - a) :=
    funext fun x => piece_apply G a p c x
  rw [h4, (h2.fun_mul h3).deriv]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_phase, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs]
  ring

/-! ### A weighted inequality -/

lemma integral_norm_fourier_le (H : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ u, ‖𝓕 (H : ℝ → ℂ) u‖ ≤ π / 2 * t + 1 / (2 * t) * ((∫ x, ‖H x‖ ^ 2) + ∫ x, ‖deriv H x‖ ^ 2) := by
  have hsq : ∀ K : 𝓢(ℝ, ℂ), Integrable fun x => ‖K x‖ ^ 2 := fun K =>
    (K.memLp 2).integrable_norm_pow (by norm_num)
  have e1 : ∫ x, ‖H x‖ ^ 2 = ∫ u, ‖𝓕 H u‖ ^ 2 := (integral_norm_sq_fourier H).symm
  have e2 : ∫ x, ‖deriv H x‖ ^ 2 = ∫ u, ‖𝓕 (derivCLM ℂ ℂ H) u‖ ^ 2 := by
    rw [integral_norm_sq_fourier]; rfl
  have e3 : ∀ u, ‖𝓕 (derivCLM ℂ ℂ H) u‖ = 2 * π * |u| * ‖𝓕 H u‖ := by
    intro u
    have h := congrFun (Real.fourier_deriv H.integrable H.differentiable
      (derivCLM ℂ ℂ H).integrable) u
    have h' : 𝓕 (derivCLM ℂ ℂ H) u = 𝓕 (deriv H) u := by
      rw [SchwartzMap.fourier_coe]; rfl
    rw [h', h, ← SchwartzMap.fourier_coe]
    simp [abs_of_pos pi_pos]
  rw [e1, e2, ← integral_add (hsq _) (hsq _), ← SchwartzMap.fourier_coe]
  have hint : ∫ u : ℝ, t / 2 * (1 + u ^ 2)⁻¹ = π / 2 * t := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  rw [← hint, ← integral_const_mul, ← integral_add]
  · refine integral_mono (𝓕 H).integrable.norm ?_ fun u => ?_
    · exact (integrable_inv_one_add_sq.const_mul _).add (((hsq _).add (hsq _)).const_mul _)
    · simp only [e3]
      set g := ‖𝓕 H u‖
      have hg : 0 ≤ g := norm_nonneg _
      have hpi : 1 ≤ 2 * π := by linarith [pi_gt_three]
      have h1 : (1 + u ^ 2) * g ^ 2 ≤ g ^ 2 + (2 * π * |u| * g) ^ 2 := by
        have : (2 * π * |u| * g) ^ 2 = (2 * π) ^ 2 * (u ^ 2 * g ^ 2) := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        rw [this]
        have h2 : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ hpi
        have h3 : 0 ≤ u ^ 2 * g ^ 2 := by positivity
        nlinarith
      have hW : 0 < 1 + u ^ 2 := by positivity
      have h4 : g ≤ t / 2 * (1 + u ^ 2)⁻¹ + 1 / (2 * t) * ((1 + u ^ 2) * g ^ 2) := by
        have : t / 2 * (1 + u ^ 2)⁻¹ + 1 / (2 * t) * ((1 + u ^ 2) * g ^ 2) - g =
            ((1 + u ^ 2) * g - t) ^ 2 / (2 * t * (1 + u ^ 2)) := by
          field_simp; ring
        have h5 : 0 ≤ ((1 + u ^ 2) * g - t) ^ 2 / (2 * t * (1 + u ^ 2)) := by positivity
        linarith
      refine h4.trans ?_
      gcongr
  · exact integrable_inv_one_add_sq.const_mul _
  · exact ((hsq _).add (hsq _)).const_mul _

/-- Multiplication with `e^{-imx}` only translates the Fourier transform. -/
lemma integral_norm_fourier_modulate (H : ℝ → ℂ) (m : ℝ) :
    ∫ u, ‖𝓕 (fun x : ℝ => Complex.exp (Complex.I * ((-(m * x) : ℝ) : ℂ)) * H x) u‖ =
      ∫ u, ‖𝓕 H u‖ := by
  have : ∀ u, 𝓕 (fun x : ℝ => Complex.exp (Complex.I * ((-(m * x) : ℝ) : ℂ)) * H x) u =
      𝓕 H (u + m / (2 * π)) := by
    intro u
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  simp_rw [this]
  exact integral_add_right_eq_self (fun u => ‖𝓕 H u‖) _

/-! ### Blocks of pieces -/

lemma lattice_sum_le : ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) (S : Finset ι) (b : ι → ℤ),
    Function.Injective b → ∀ t : ℝ, ∑ d ∈ S, (1 + ((b d : ℝ) - t) ^ 2)⁻¹ ≤ K := by
  have hs : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)) ?_
    refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
    by_contra h0
    have h0' : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast h0
      positivity
    apply hn
    change ‖(1 + (n : ℝ) ^ 2)⁻¹‖ ≤ 1 / (n : ℝ) ^ 2
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ h0' (by linarith)
  refine ⟨3 * ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹ + 1, ?_, ?_⟩
  · have : 0 ≤ ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹ := tsum_nonneg fun n => by positivity
    linarith
  intro ι S b hb t
  have h1 : ∀ d, (1 + ((b d : ℝ) - t) ^ 2)⁻¹ ≤ 3 * (1 + ((b d - ⌊t⌋ : ℤ) : ℝ) ^ 2)⁻¹ := by
    intro d
    have e : ((b d - ⌊t⌋ : ℤ) : ℝ) = ((b d : ℝ) - t) + Int.fract t := by
      push_cast; rw [Int.fract]; ring
    have f0 := Int.fract_nonneg t
    have f1 := Int.fract_lt_one t
    rw [e, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (((b d : ℝ) - t) - Int.fract t)]
  have hinj : Function.Injective fun d => b d - ⌊t⌋ := fun d d' h => hb (by simpa using h)
  calc ∑ d ∈ S, (1 + ((b d : ℝ) - t) ^ 2)⁻¹
      ≤ ∑ d ∈ S, 3 * (1 + ((b d - ⌊t⌋ : ℤ) : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun d _ => h1 d
    _ = 3 * ∑ n ∈ S.map ⟨_, hinj⟩, (1 + (n : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_map, Finset.mul_sum]; rfl
    _ ≤ 3 * ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹ := by
        gcongr
        exact hs.sum_le_tsum _ fun n _ => by positivity
    _ ≤ _ := by linarith

lemma decay_bound (G : 𝓢(ℝ, ℂ)) {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
    (1 + B * |y|) * ‖G y‖ + ‖deriv G y‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  have hd : ∀ (K : 𝓢(ℝ, ℂ)) (k : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ y, |y| ^ k * ‖K y‖ ≤ C := by
    intro K k
    obtain ⟨C, hC, h⟩ := K.decay k 0
    exact ⟨C, hC, fun y => by simpa using h y⟩
  obtain ⟨c0, p0, h0⟩ := hd G 0
  obtain ⟨c1, p1, h1⟩ := hd G 1
  obtain ⟨c2, p2, h2⟩ := hd G 2
  obtain ⟨c3, p3, h3⟩ := hd G 3
  obtain ⟨d0, q0, k0⟩ := hd (derivCLM ℂ ℂ G) 0
  obtain ⟨d2, q2, k2⟩ := hd (derivCLM ℂ ℂ G) 2
  refine ⟨c0 + c2 + B * (c1 + c3) + d0 + d2, by positivity, fun y => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← sq_abs y]
  have g0 := h0 y
  have g1 := mul_le_mul_of_nonneg_left (h1 y) hB
  have g2 := h2 y
  have g3 := mul_le_mul_of_nonneg_left (h3 y) hB
  have l0 : |y| ^ 0 * ‖deriv G y‖ ≤ d0 := k0 y
  have l2 : |y| ^ 2 * ‖deriv G y‖ ≤ d2 := k2 y
  nlinarith

lemma block_bound (G : 𝓢(ℝ, ℂ)) {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type) (S : Finset ι) (b : ι → ℤ) (a : ι → ℝ) (c : ℝ) (m : ℤ),
      Function.Injective b → |c| ≤ B →
      (∀ d ∈ S, (m : ℝ) ≤ b d - c * a d ∧ (b d : ℝ) - c * a d < m + 1) →
      ∫ u, ‖𝓕 (∑ d ∈ S, piece G (a d) (b d) c) u‖ ≤ C * √(S.card : ℝ) := by
  obtain ⟨K, hK, hlat⟩ := lattice_sum_le
  obtain ⟨C, hC, hdec⟩ := decay_bound G (by linarith : 0 ≤ B)
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set M := C * (3 * B ^ 2 * K) with hM
  have hMpos : 0 < M := by positivity
  refine ⟨π / 2 + M * C * π, by positivity, ?_⟩
  intro ι S b a c m hb hc hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set H : 𝓢(ℝ, ℂ) := ∑ d ∈ S, piece G (a d) (b d - m) c with hH
  have hmod : ∫ u, ‖𝓕 (∑ d ∈ S, piece G (a d) (b d) c) u‖ = ∫ u, ‖𝓕 (H : ℝ → ℂ) u‖ := by
    rw [← integral_norm_fourier_modulate H (-m)]
    have hfun : ((∑ d ∈ S, piece G (a d) (b d) c : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
        fun x : ℝ => Complex.exp (Complex.I * ((-(-(m : ℝ) * x) : ℝ) : ℂ)) * H x := ?_
    · rw [SchwartzMap.fourier_coe, hfun]
    ext x
    simp only [hH, sum_apply, Finset.mul_sum, piece_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hmod]
  set E : ι → ℝ → ℝ := fun d x => C * (1 + (x - a d) ^ 2)⁻¹ with hE
  have hE0 : ∀ d x, 0 ≤ E d x := fun d x => by positivity
  have hsumE : ∀ x, ∑ d ∈ S, E d x ≤ M := by
    intro x
    have h1 : ∀ d ∈ S, (1 + (x - a d) ^ 2)⁻¹ ≤
        3 * B ^ 2 * (1 + ((b d : ℝ) - (m + c * x)) ^ 2)⁻¹ := by
      intro d hd
      obtain ⟨h1, h2⟩ := hS d hd
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      set r := (b d : ℝ) - c * a d - m
      have e : (b d : ℝ) - (m + c * x) = r - c * (x - a d) := by ring
      have hr0 : 0 ≤ r := by simp only [r]; linarith
      have hr1 : r ≤ 1 := by simp only [r]; linarith
      have hc2 : c ^ 2 ≤ B ^ 2 := by rw [← sq_abs c]; gcongr
      have h3 : c ^ 2 * (x - a d) ^ 2 ≤ B ^ 2 * (x - a d) ^ 2 := by gcongr
      rw [e]
      nlinarith [sq_nonneg (r + c * (x - a d))]
    calc ∑ d ∈ S, E d x ≤ ∑ d ∈ S, C * (3 * B ^ 2 *
          (1 + ((b d : ℝ) - (m + c * x)) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact mul_le_mul_of_nonneg_left (h1 d hd) hC.le
      _ = C * (3 * B ^ 2 * ∑ d ∈ S, (1 + ((b d : ℝ) - (m + c * x)) ^ 2)⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ M := by
          rw [hM]
          gcongr
          exact hlat ι S b hb _
  have hb1 : ∀ d ∈ S, ∀ x, |(b d : ℝ) - m - c * x| ≤ 1 + B * |x - a d| := by
    intro d hd x
    obtain ⟨h1, h2⟩ := hS d hd
    have e : (b d : ℝ) - m - c * x = ((b d : ℝ) - c * a d - m) - c * (x - a d) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h3 : |(b d : ℝ) - c * a d - m| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := mul_le_mul_of_nonneg_right hc (abs_nonneg (x - a d))
    linarith
  have hH0 : ∀ x, ‖H x‖ ≤ ∑ d ∈ S, E d x := by
    intro x
    rw [hH, sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_piece]
    refine le_trans ?_ (hdec (x - a d))
    have h1 : 0 ≤ B * |x - a d| * ‖G (x - a d)‖ := by positivity
    have h2 := norm_nonneg (deriv G (x - a d))
    nlinarith
  have hH1 : ∀ x, ‖deriv H x‖ ≤ ∑ d ∈ S, E d x := by
    intro x
    have : deriv H x = ∑ d ∈ S, deriv (piece G (a d) (b d - m) c) x := by
      have h1 : derivCLM ℂ ℂ H = ∑ d ∈ S, derivCLM ℂ ℂ (piece G (a d) (b d - m) c) := by
        rw [hH, map_sum]
      have h2 := congrArg (fun K : 𝓢(ℝ, ℂ) => K x) h1
      simpa [sum_apply] using h2
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    refine (norm_deriv_piece_le _ _ _ _ _).trans (le_trans ?_ (hdec (x - a d)))
    have := mul_le_mul_of_nonneg_right (hb1 d hd x) (norm_nonneg (G (x - a d)))
    linarith
  have hEint : ∀ d, Integrable (E d) := fun d =>
    (integrable_inv_one_add_sq.comp_sub_right (a d)).const_mul C
  have hEval : ∀ d, ∫ x, E d x = C * π := by
    intro d
    rw [hE, integral_const_mul,
      integral_sub_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) (a d), integral_univ_inv_one_add_sq]
  have hint : ∀ f : ℝ → ℂ, (∀ x, ‖f x‖ ≤ ∑ d ∈ S, E d x) →
      ∫ x, ‖f x‖ ^ 2 ≤ M * (C * π) * S.card := by
    intro f hf
    have h1 : ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, M * ∑ d ∈ S, E d x := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
        ((integrable_finsetSum _ fun d _ => hEint d).const_mul M)
        (Filter.Eventually.of_forall fun x => ?_)
      have h2 := hf x
      have h3 := hsumE x
      have h4 := norm_nonneg (f x)
      change ‖f x‖ ^ 2 ≤ M * ∑ d ∈ S, E d x
      nlinarith
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_finsetSum _ fun d _ => hEint d,
      Finset.sum_congr rfl fun d _ => hEval d, Finset.sum_const, nsmul_eq_mul]
    ring
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hs : 0 < √(S.card : ℝ) := Real.sqrt_pos.2 hn
  refine (integral_norm_fourier_le H hs).trans ?_
  have h1 := hint H hH0
  have h2 := hint (deriv H) hH1
  have hsq : √(S.card : ℝ) ^ 2 = S.card := Real.sq_sqrt hn.le
  calc π / 2 * √(S.card : ℝ) + 1 / (2 * √(S.card : ℝ)) *
        ((∫ x, ‖H x‖ ^ 2) + ∫ x, ‖deriv H x‖ ^ 2)
      ≤ π / 2 * √(S.card : ℝ) + 1 / (2 * √(S.card : ℝ)) *
        (M * (C * π) * √(S.card : ℝ) ^ 2 + M * (C * π) * √(S.card : ℝ) ^ 2) := by
        rw [hsq]; gcongr
    _ = _ := by field_simp; ring

/-! ### The packet -/

lemma exists_profile : ∃ G : 𝓢(ℝ, ℂ), (∀ u, 𝓕 G u ≠ 0 → 0 < 2 * π * u ∧ 2 * π * u < 1) ∧
    ∫ u, ‖𝓕 G u‖ = 1 := by
  have hpi := pi_pos
  let f : ContDiffBump (1 / (4 * π)) := ⟨1 / (16 * π), 1 / (8 * π), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  let ψ : ℝ → ℂ := fun x => (f.normed volume x : ℂ)
  have hs : HasCompactSupport ψ := (f.hasCompactSupport_normed (μ := volume)).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hd : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp f.contDiff_normed
  refine ⟨𝓕⁻ (hs.toSchwartzMap hd), ?_, ?_⟩
  · intro u hu
    rw [FourierTransform.fourier_fourierInv_eq] at hu
    have h1 : f.normed volume u ≠ 0 := by
      intro h0; apply hu; simp [ψ, h0]
    have h2 : u ∈ Function.support (f.normed volume) := h1
    rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h2
    have e : (f.rOut : ℝ) = 1 / (8 * π) := rfl
    rw [e] at h2
    obtain ⟨h3, h4⟩ := h2
    have h5 := mul_lt_mul_of_pos_left h3 (by positivity : 0 < 2 * π)
    have h6 := mul_lt_mul_of_pos_left h4 (by positivity : 0 < 2 * π)
    have e1 : 2 * π * -(1 / (8 * π)) = -(1 / 4) := by field_simp; norm_num
    have e2 : 2 * π * (1 / (8 * π)) = 1 / 4 := by field_simp; norm_num
    have e3 : 2 * π * (u - 1 / (4 * π)) = 2 * π * u - 1 / 2 := by field_simp; ring
    rw [e1, e3] at h5
    rw [e2, e3] at h6
    constructor <;> linarith
  · rw [FourierTransform.fourier_fourierInv_eq]
    have : ∀ u, ‖hs.toSchwartzMap hd u‖ = f.normed volume u := by
      intro u
      simp [ψ, abs_of_nonneg (f.nonneg_normed u)]
    simp_rw [this]
    exact f.integral_normed

lemma fourier_piece (G : 𝓢(ℝ, ℂ)) (a b u : ℝ) :
    𝓕 (piece G a b 0) u =
      Complex.exp (Complex.I * ((-(2 * π * a * (u - b / (2 * π))) : ℝ) : ℂ)) *
        𝓕 G (u - b / (2 * π)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq',
    ← integral_const_mul, ← integral_add_right_eq_self _ a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, piece_apply]
  rw [← mul_assoc, ← Complex.exp_add,
    ← mul_assoc (Complex.exp _) (Complex.exp _) (G x), ← Complex.exp_add, add_sub_cancel_right]
  congr 2
  push_cast
  field_simp
  ring

lemma piece_mul_chirp (G : 𝓢(ℝ, ℂ)) (a b c x : ℝ) :
    piece G a b 0 x * chirp c x = piece G a b c x := by
  rw [piece_apply, piece_apply, chirp, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- **Lemma 2.** For `0 < η`, `1 ≤ B` and `ε > 0` there is a Schwartz function `F` whose Fourier
transform has compact support, with `𝒩_0(F) = 1` and `𝒩_c(F) ≤ ε` whenever `η ≤ |c| ≤ B`. -/
theorem exists_packet {η B ε : ℝ} (hη : 0 < η) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ F : 𝓢(ℝ, ℂ), HasCompactSupport (hat F) ∧ chirpNorm 0 F = 1 ∧
      ∀ c : ℝ, η ≤ |c| → |c| ≤ B → chirpNorm c F ≤ ε := by
  classical
  obtain ⟨G, hG, hG1⟩ := exists_profile
  obtain ⟨C, hC, hblock⟩ := block_bound G hB
  set δ : ℝ := (ε / (C + 1)) ^ 2 / 6 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, Q, hQ, b, a, hb, hcomp⟩ := compression (B := B) hη (by linarith) hδ0
  set J : ℝ := (Q : ℝ) ^ n with hJ
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hJ0 : 0 < J := by positivity
  have hcard : ((Finset.univ : Finset (Fin n → Fin Q)).card : ℝ) = J := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  set F : 𝓢(ℝ, ℂ) := ((J⁻¹ : ℝ) : ℂ) • ∑ d, piece G (a d) (b d) 0 with hF
  have hnJ : ‖((J⁻¹ : ℝ) : ℂ)‖ = J⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsupp : ∀ d u, 𝓕 (piece G (a d) (b d) 0) u ≠ 0 → b d = ⌊2 * π * u⌋ := by
    intro d u hu
    rw [fourier_piece] at hu
    obtain ⟨h1, h2⟩ := hG _ (right_ne_zero_of_mul hu)
    have e : 2 * π * (u - b d / (2 * π)) = 2 * π * u - b d := by field_simp
    rw [e] at h1 h2
    symm
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hFF : ∀ u, 𝓕 F u = ((J⁻¹ : ℝ) : ℂ) * ∑ d, 𝓕 (piece G (a d) (b d) 0) u := by
    intro u
    have : 𝓕 F = ((J⁻¹ : ℝ) : ℂ) • ∑ d, 𝓕 (piece G (a d) (b d) 0) := by
      simp only [← fourierTransformCLM_apply (𝕜 := ℂ)]
      rw [hF, map_smul, map_sum]
    rw [this]; simp [sum_apply]
  have hnorm : ∀ u, ‖𝓕 F u‖ = J⁻¹ * ∑ d, ‖𝓕 (piece G (a d) (b d) 0) u‖ := by
    intro u
    rw [hFF, norm_mul, hnJ]
    congr 1
    by_cases h : ∃ d, 𝓕 (piece G (a d) (b d) 0) u ≠ 0
    · obtain ⟨d, hd⟩ := h
      have h0 : ∀ d' ∈ Finset.univ, d' ≠ d → 𝓕 (piece G (a d') (b d') 0) u = 0 := by
        intro d' _ hne
        by_contra h'
        exact hne (hb ((hsupp d' u h').trans (hsupp d u hd).symm))
      rw [Finset.sum_eq_single d h0 (by simp),
        Finset.sum_eq_single d (fun d' h1 h2 => by rw [h0 d' h1 h2, norm_zero]) (by simp)]
    · push Not at h
      simp [h]
  refine ⟨F, ?_, ?_, ?_⟩
  · -- compact support
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ d, |(b d : ℝ)| ≤ R := by
      obtain ⟨R, hR⟩ := (Set.finite_range fun d => |(b d : ℝ)|).bddAbove
      exact ⟨R, fun d => hR ⟨d, rfl⟩⟩
    refine HasCompactSupport.intro (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun ξ hξ => ?_
    rw [hat_eq, ← SchwartzMap.fourier_coe, hFF]
    have : ∀ d ∈ Finset.univ, 𝓕 (piece G (a d) (b d) 0) (ξ / (2 * π)) = 0 := by
      intro d _
      by_contra h
      have h1 := hsupp d _ h
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      have h2 := Int.floor_le ξ
      have h3 := Int.lt_floor_add_one ξ
      rw [← h1] at h2 h3
      have h4 := abs_le.1 (hR d)
      exact hξ ⟨by linarith, by linarith⟩
    rw [Finset.sum_eq_zero this, mul_zero, mul_zero]
  · have h0 : (fun x => F x * chirp 0 x) = F := by ext x; simp [chirp]
    rw [chirpNorm, h0, integral_norm_hat, ← SchwartzMap.fourier_coe]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_finsetSum _ fun d _ => (𝓕 _ : 𝓢(ℝ, ℂ)).integrable.norm]
    have : ∀ d, ∫ u, ‖𝓕 (piece G (a d) (b d) 0) u‖ = 1 := by
      intro d
      simp_rw [fourier_piece, norm_mul, norm_phase, one_mul]
      rw [integral_sub_right_eq_self (fun u => ‖𝓕 G u‖), hG1]
    rw [Finset.sum_congr rfl fun d _ => this d, Finset.sum_const, nsmul_eq_mul, hcard, mul_one,
      inv_mul_cancel₀ hJ0.ne']
  · intro c hc1 hc2
    set y : (Fin n → Fin Q) → ℤ := fun d => ⌊(b d : ℝ) - c * a d⌋ with hy
    set Ms := Finset.univ.image y with hMs
    set Θ : ℤ → 𝓢(ℝ, ℂ) := fun m => ∑ d with y d = m, piece G (a d) (b d) c with hΘ
    have h0 : (fun x => F x * chirp c x) = (((J⁻¹ : ℝ) : ℂ) • ∑ m ∈ Ms, Θ m : 𝓢(ℝ, ℂ)) := by
      ext x
      have h1 : ∑ m ∈ Ms, Θ m = ∑ d, piece G (a d) (b d) c :=
        Finset.sum_fiberwise_of_maps_to (fun d _ => Finset.mem_image_of_mem y (Finset.mem_univ d)) _
      rw [h1, hF]
      simp only [smul_apply, sum_apply, smul_eq_mul, mul_assoc, Finset.sum_mul, piece_mul_chirp]
    have h2 : ∀ u, 𝓕 (((J⁻¹ : ℝ) : ℂ) • ∑ m ∈ Ms, Θ m) u =
        ((J⁻¹ : ℝ) : ℂ) * ∑ m ∈ Ms, 𝓕 (Θ m) u := by
      intro u
      have : 𝓕 (((J⁻¹ : ℝ) : ℂ) • ∑ m ∈ Ms, Θ m) = ((J⁻¹ : ℝ) : ℂ) • ∑ m ∈ Ms, 𝓕 (Θ m) := by
        simp only [← fourierTransformCLM_apply (𝕜 := ℂ)]
        rw [map_smul, map_sum]
      rw [this]; simp [sum_apply]
    rw [chirpNorm, h0, integral_norm_hat, ← SchwartzMap.fourier_coe]
    have h3 : ∀ m ∈ Ms, ∫ u, ‖𝓕 (Θ m) u‖ ≤
        C * √((Finset.univ.filter fun d => y d = m).card : ℝ) := by
      intro m _
      refine hblock _ _ b a c m hb hc2 fun d hd => ?_
      have := (Finset.mem_filter.1 hd).2
      exact Int.floor_eq_iff.1 this
    have h4 : ∑ m ∈ Ms, ((Finset.univ.filter fun d => y d = m).card : ℝ) = J := by
      rw [← hcard]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise
        (fun d _ => Finset.mem_image_of_mem y (Finset.mem_univ d))).symm
    have h5 : ∑ m ∈ Ms, √((Finset.univ.filter fun d => y d = m).card : ℝ) ≤ ε / (C + 1) * J := by
      have h6 := sq_sum_le_card_mul_sum_sq (s := Ms)
        (f := fun m => √((Finset.univ.filter fun d => y d = m).card : ℝ))
      simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h6
      rw [h4] at h6
      have h7 : (Ms.card : ℝ) ≤ 6 * δ * J := hcomp c hc1 hc2
      refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (by positivity) two_ne_zero).1 ?_
      calc _ ≤ (Ms.card : ℝ) * J := h6
        _ ≤ 6 * δ * J * J := by gcongr
        _ = _ := by rw [hδ]; ring
    calc ∫ u, ‖𝓕 (((J⁻¹ : ℝ) : ℂ) • ∑ m ∈ Ms, Θ m) u‖
        ≤ ∫ u, J⁻¹ * ∑ m ∈ Ms, ‖𝓕 (Θ m) u‖ := by
          refine integral_mono (𝓕 _ : 𝓢(ℝ, ℂ)).integrable.norm
            ((integrable_finsetSum _ fun m _ => (𝓕 _ : 𝓢(ℝ, ℂ)).integrable.norm).const_mul _)
            fun u => ?_
          change ‖𝓕 (((J⁻¹ : ℝ) : ℂ) • ∑ m ∈ Ms, Θ m) u‖ ≤ _
          rw [h2, norm_mul, hnJ]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = J⁻¹ * ∑ m ∈ Ms, ∫ u, ‖𝓕 (Θ m) u‖ := by
          rw [integral_const_mul,
            integral_finsetSum _ fun m _ => (𝓕 _ : 𝓢(ℝ, ℂ)).integrable.norm]
      _ ≤ J⁻¹ * ∑ m ∈ Ms, C * √((Finset.univ.filter fun d => y d = m).card : ℝ) := by
          gcongr with m hm
          exact h3 m hm
      _ ≤ J⁻¹ * (C * (ε / (C + 1) * J)) := by
          rw [← Finset.mul_sum]; gcongr
      _ = C / (C + 1) * ε := by field_simp
      _ ≤ 1 * ε := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = ε := one_mul ε

end

end TaylorSeriesCentre
