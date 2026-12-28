import Conjectures.DurenTauberianCoefficients.Growth
import Conjectures.DurenTauberianCoefficients.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Koebe transforms of a function with a radial rate

For `f` in the class `S` with `(1-r)² f(r) = λ + O((1-r)^δ)` and `0 ≤ ρ < 1`, `s = 1 - ρ`, the
function `f` is compared with a Koebe function at the scale `s`:
`f(z) = f(ρ) + Λ (k(z) - k(ρ)) exp (g(ζ(z)))`, where `ζ(z) = (z-ρ)/(1-ρz)`. The energy of `g` is
`O(s^d)` and `Λ - λ = O(s^(d/2))` with `d = min δ 1`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter Asymptotics
open scoped Topology
noncomputable section

/-- Duren's hypothesis `(1-r)² f(r) = lam + O((1-r)^δ)` as `r → 1-`. -/
def RadialRate (f : ℂ → ℂ) (lam : ℂ) (δ : ℝ) : Prop :=
  (fun r : ℝ => (1 - (r : ℂ)) ^ 2 * f r - lam) =O[𝓝[<] 1] fun r : ℝ => (1 - r) ^ δ

variable {f : ℂ → ℂ} {lam : ℂ} {δ : ℝ}

theorem mem_ball_of_neg_half {r : ℝ} (h0 : -1 / 2 ≤ r) (h1 : r < 1) : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- The rate holds with one constant on `[-1/2, 1)`. -/
theorem RadialRate.uniform (h : RadialRate f lam δ) (hf : IsS f) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, -1 / 2 ≤ r → r < 1 →
      ‖(1 - (r : ℂ)) ^ 2 * f r - lam‖ ≤ K * (1 - r) ^ (min δ 1) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨η₀, hη1, hη⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hC.bound
  set η := max η₀ 0 with hηdef
  have hη1' : η < 1 := max_lt hη1 one_pos
  have hc : ContinuousOn (fun r : ℝ => (1 - (r : ℂ)) ^ 2 * f r - lam) (Icc (-1 / 2) η) := by
    refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) continuousOn_const
    exact hf.hol.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun r hr => mem_ball_of_neg_half hr.1 (hr.2.trans_lt hη1')
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hd0 : 0 ≤ min δ 1 := (lt_min hδ one_pos).le
  have hpos : 0 < (1 - η) ^ (min δ 1) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨C + |M| / (1 - η) ^ (min δ 1), by positivity, fun r h0 h1 => ?_⟩
  have h1r : 0 < 1 - r := by linarith
  have hp : 0 ≤ (1 - r) ^ (min δ 1) := (Real.rpow_pos_of_pos h1r _).le
  by_cases hr : r ≤ η
  · refine (hM r ⟨h0, hr⟩).trans ?_
    have h2 : (1 - η) ^ (min δ 1) ≤ (1 - r) ^ (min δ 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hd0
    calc M ≤ |M| := le_abs_self M
      _ = |M| / (1 - η) ^ (min δ 1) * (1 - η) ^ (min δ 1) := by field_simp
      _ ≤ |M| / (1 - η) ^ (min δ 1) * (1 - r) ^ (min δ 1) := by gcongr
      _ ≤ _ := by nlinarith
  · push Not at hr
    have hr1 : 1 - r ≤ 1 := by linarith [(le_max_right η₀ 0).trans_lt hr]
    have h2 : ‖(1 - (r : ℂ)) ^ 2 * f r - lam‖ ≤ C * ‖(1 - r) ^ δ‖ :=
      hη (show r ∈ Ioo η₀ 1 from ⟨(le_max_left _ _).trans_lt hr, h1⟩)
    refine h2.trans ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1r.le _)]
    have h3 : (1 - r) ^ δ ≤ (1 - r) ^ (min δ 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1r hr1 (min_le_left _ _)
    have h4 : 0 ≤ |M| / (1 - η) ^ (min δ 1) * (1 - r) ^ (min δ 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hC0]

/-- The disc automorphism that sends `0` to `ρ`. -/
def mob (ρ : ℝ) (z : ℂ) : ℂ := (z + ρ) / (1 + ρ * z)

/-- Its inverse. -/
def mobInv (ρ : ℝ) (z : ℂ) : ℂ := (z - ρ) / (1 - ρ * z)

section mobius
variable {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {z : ℂ}
include h0 h1

theorem mob_den (hz : z ∈ ball (0 : ℂ) 1) : 1 + (ρ : ℂ) * z ≠ 0 := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  intro h
  have h2 : (ρ : ℂ) * z = -1 := by linear_combination h
  have h3 := congrArg norm h2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_neg, norm_one] at h3
  nlinarith [norm_nonneg z]

theorem mobInv_den (hz : z ∈ ball (0 : ℂ) 1) : 1 - (ρ : ℂ) * z ≠ 0 := by
  have := mob_den h0 h1 (z := -z) (by simpa using hz)
  simpa [sub_eq_add_neg] using this

private theorem norm_mob_aux (hz : ‖z‖ < 1) : ‖z + ρ‖ < ‖1 + (ρ : ℂ) * z‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h2 : z.re * z.re + z.im * z.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [mul_pos (show 0 < 1 - ρ ^ 2 by nlinarith) (sub_pos.2 h2)]

theorem mob_mem (hz : z ∈ ball (0 : ℂ) 1) : mob ρ z ∈ ball (0 : ℂ) 1 := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  rw [mem_ball_zero_iff, mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_den h0 h1 hz))]
  exact norm_mob_aux h0 h1 hz'

theorem mobInv_mem (hz : z ∈ ball (0 : ℂ) 1) : mobInv ρ z ∈ ball (0 : ℂ) 1 := by
  have := mob_mem h0 h1 (z := -z) (by simpa using hz)
  rw [mem_ball_zero_iff] at this ⊢
  rwa [show mobInv ρ z = -mob ρ (-z) by rw [mob, mobInv, ← neg_div]; congr 1 <;> ring, norm_neg]

theorem mob_mobInv (hz : z ∈ ball (0 : ℂ) 1) : mob ρ (mobInv ρ z) = z := by
  have h2 := mobInv_den h0 h1 hz
  have h3 := mob_den h0 h1 (mobInv_mem h0 h1 hz)
  have h4 : mobInv ρ z * (1 - ρ * z) = z - ρ := div_mul_cancel₀ _ h2
  rw [mob, div_eq_iff h3]
  refine mul_right_cancel₀ h2 ?_
  linear_combination (1 - (ρ : ℂ) * z) * h4

theorem mobInv_mob (hz : z ∈ ball (0 : ℂ) 1) : mobInv ρ (mob ρ z) = z := by
  have h2 := mob_den h0 h1 hz
  have h3 := mobInv_den h0 h1 (mob_mem h0 h1 hz)
  have h4 : mob ρ z * (1 + ρ * z) = z + ρ := div_mul_cancel₀ _ h2
  rw [mobInv, div_eq_iff h3]
  refine mul_right_cancel₀ h2 ?_
  linear_combination (1 + (ρ : ℂ) * z) * h4

theorem hasDerivAt_mob (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (mob ρ) ((1 - (ρ : ℂ) ^ 2) / (1 + ρ * z) ^ 2) z := by
  have h2 := mob_den h0 h1 hz
  have := ((hasDerivAt_id' z).add_const (ρ : ℂ)).div
    (((hasDerivAt_id' z).const_mul (ρ : ℂ)).const_add 1) h2
  refine HasDerivAt.congr_deriv (f := mob ρ) this ?_
  congr 1; ring

/-- The Koebe transform of a function of the class `S` belongs to `S`. -/
theorem IsS.transform (hf : IsS f) :
    IsS fun z => (f (mob ρ z) - f ρ) / ((1 - (ρ : ℂ) ^ 2) * deriv f ρ) := by
  have hρ := ofReal_mem_ball h0 h1
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : deriv f ρ ≠ 0 :=
    (Grinshpan.Flow.Radial.Loewner.DiskMap.mk hf.hol hf.inj).regular hρ
  have hs : (1 : ℂ) - (ρ : ℂ) ^ 2 ≠ 0 := by
    have : (1 : ℝ) - ρ ^ 2 ≠ 0 := by nlinarith
    exact_mod_cast this
  have hM : (1 - (ρ : ℂ) ^ 2) * deriv f ρ ≠ 0 := mul_ne_zero hs hd
  have hm0 : mob ρ 0 = ρ := by simp [mob]
  refine ⟨?_, ?_, by simp [hm0], ?_⟩
  · refine DifferentiableOn.div_const (DifferentiableOn.sub_const ?_ _) _
    exact hf.hol.comp (fun z hz => (hasDerivAt_mob h0 h1 hz).differentiableAt.differentiableWithinAt)
      fun z hz => mob_mem h0 h1 hz
  · intro x hx y hy hxy
    have h2 := hf.inj (mob_mem h0 h1 hx) (mob_mem h0 h1 hy)
      (sub_left_inj.1 ((div_left_inj' hM).1 hxy))
    rw [← mobInv_mob h0 h1 hx, ← mobInv_mob h0 h1 hy, h2]
  · have h2 := (hf.hol.differentiableAt (isOpen_ball.mem_nhds hρ)).hasDerivAt
    rw [← hm0] at h2
    have h3 := ((h2.comp 0 (hasDerivAt_mob h0 h1 h00)).sub_const (f ρ)).div_const
      ((1 - (ρ : ℂ) ^ 2) * deriv f ρ)
    have h4 := h3.deriv
    simp only [Function.comp_def] at h4
    rw [h4, hm0]
    field_simp
    simp

end mobius

/-- A bound for the value at `-1/2` by the energy. -/
theorem norm_neg_half_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0) {E : ℝ}
    (hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ E) :
    ‖g (-1 / 2)‖ ≤ Real.sqrt E := by
  have hm : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  refine le_of_tendsto (ser_coef hg _ hm).tendsto_sum_nat.norm (Eventually.of_forall fun N => ?_)
  refine (norm_sum_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun n : ℕ => Real.sqrt n * ‖coef g n‖) (fun n : ℕ => (1 / 2 : ℝ) ^ n / Real.sqrt n)
  have h2 : ∑ n ∈ Finset.range N, ‖coef g n * (-1 / 2 : ℂ) ^ n‖ = ∑ n ∈ Finset.range N,
      Real.sqrt n * ‖coef g n‖ * ((1 / 2 : ℝ) ^ n / Real.sqrt n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coef_zero, h0]
    · have : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
      rw [norm_mul, norm_pow, show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      field_simp
  rw [h2]
  refine h1.trans ?_
  have h3 : ∑ n ∈ Finset.range N, (Real.sqrt n * ‖coef g n‖) ^ 2 ≤ E := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (hE N)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h4 : ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n / Real.sqrt n) ^ 2 ≤ 1 := by
    have h5 := sum_geometric_two_le N
    calc _ ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n / 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · norm_num
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]
            have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
            linarith
      _ ≤ 1 := by rw [← Finset.sum_div]; linarith
  have h6 : 0 ≤ E := by simpa using hE 0
  calc _ ≤ E * 1 := mul_le_mul h3 h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) h6
    _ = E := mul_one E

private theorem norm_eq_of_real {a : ℂ} {r : ℝ} (h : a = r) (hr : 0 ≤ r) : ‖a‖ = r := by
  rw [h, Complex.norm_real, Real.norm_of_nonneg hr]

/-- `|e^w - 1| ≤ |w| e^|w|`. -/
theorem norm_exp_sub_one_le_mul (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1

/-- The algebra behind formula (3) of the proof. -/
private theorem key_identity {Λ e E₁ E₂ S T : ℂ} (hS : S ≠ 0) (hT : T ≠ 0)
    (hTS : T * (1 + S) = 3 * S) (hw : 2 * (2 - S) ^ 2 ≠ 0)
    (h : (lam + E₁) / T ^ 2 = (lam + E₂) / S ^ 2 + Λ * (((1 - T) / T ^ 2 - (1 - S) / S ^ 2) * e)) :
    Λ * e - lam = (3 * S * (2 - S) * lam - E₁ * (1 + S) ^ 2 + 9 * E₂) / (2 * (2 - S) ^ 2) := by
  rw [eq_div_iff hw]
  have h1 : (lam + E₁) * S ^ 2 = (lam + E₂) * T ^ 2 +
      Λ * (((1 - T) * S ^ 2 - (1 - S) * T ^ 2) * e) := by
    have h2 := congrArg (· * (T ^ 2 * S ^ 2)) h
    have a1 : (lam + E₁) / T ^ 2 * (T ^ 2 * S ^ 2) = (lam + E₁) * S ^ 2 := by field_simp
    have a2 : ((lam + E₂) / S ^ 2 + Λ * (((1 - T) / T ^ 2 - (1 - S) / S ^ 2) * e)) *
        (T ^ 2 * S ^ 2) = (lam + E₂) * T ^ 2 +
        Λ * (((1 - T) * S ^ 2 - (1 - S) * T ^ 2) * e) := by field_simp
    rw [a1, a2] at h2
    exact h2
  refine mul_left_cancel₀ (pow_ne_zero 2 hS) ?_
  linear_combination (1 + S) ^ 2 * h1 + ((lam + E₂) * (T * (1 + S) + 3 * S) -
    Λ * e * (S ^ 2 * (1 + S) + (1 - S) * (T * (1 + S) + 3 * S))) * hTS

private theorem key_bound {E₁ E₂ : ℂ} {s x K : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hx : s ≤ x)
    (hK : 0 ≤ K) (e4 : ‖E₁‖ ≤ 3 * (K * x)) (e3 : ‖E₂‖ ≤ K * x) :
    ‖(3 * (s : ℂ) * (2 - s) * lam - E₁ * (1 + s) ^ 2 + 9 * E₂) / (2 * (2 - s) ^ 2)‖ ≤
      (3 * ‖lam‖ + 18 * K) * x := by
  have h2s : 0 < 2 - s := by linarith
  rw [norm_div]
  have hnw : ‖(2 : ℂ) * (2 - s) ^ 2‖ = 2 * (2 - s) ^ 2 :=
    norm_eq_of_real (by push_cast; rfl) (by positivity)
  rw [hnw, div_le_iff₀ (by positivity)]
  have n1 : ‖3 * (s : ℂ) * (2 - s) * lam‖ = 3 * s * (2 - s) * ‖lam‖ := by
    rw [norm_mul, norm_eq_of_real (r := 3 * s * (2 - s)) (by push_cast; rfl)
      (mul_nonneg (by positivity) (by linarith))]
  have n2 : ‖E₁ * (1 + (s : ℂ)) ^ 2‖ = ‖E₁‖ * (1 + s) ^ 2 := by
    rw [norm_mul, norm_eq_of_real (a := (1 + (s : ℂ)) ^ 2) (r := (1 + s) ^ 2)
      (by push_cast; rfl) (by positivity)]
  have n3 : ‖9 * E₂‖ = 9 * ‖E₂‖ := by rw [norm_mul]; norm_num
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [n1, n2, n3]
  have b1 : 1 ≤ (2 - s) ^ 2 := by nlinarith
  have b2 : (1 + s) ^ 2 ≤ 4 := by nlinarith
  have hx0 : 0 < x := hs0.trans_le hx
  have b3 : s * (2 - s) * ‖lam‖ ≤ x * (2 * (2 - s) ^ 2) * ‖lam‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hx (by nlinarith) (by linarith) hx0.le) (norm_nonneg _)
  have hKs : 0 ≤ K * x := by positivity
  have b4 : ‖E₁‖ * (1 + s) ^ 2 ≤ 3 * (K * x) * 4 := mul_le_mul e4 b2 (by positivity) (by positivity)
  have b5 : K * x * 36 ≤ K * x * (36 * (2 - s) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hKs
  have b6 : (3 * ‖lam‖ + 18 * K) * x * (2 * (2 - s) ^ 2) =
      3 * (x * (2 * (2 - s) ^ 2) * ‖lam‖) + K * x * (36 * (2 - s) ^ 2) := by ring
  rw [b6]
  linarith

/-- **Lemma 1**, in the form used below. For each `ρ` the function `f` is `f(ρ)` plus the multiple
`Λ` of `(k - k(ρ)) exp (g ∘ ζ)`, where `g` has small energy and `Λ` is close to `lam`. -/
theorem transform_package (hf : IsS f) (hl : lam ≠ 0) (hδ : 0 < δ) (h : RadialRate f lam δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ (g : ℂ → ℂ) (Λ : ℂ),
      DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      (∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ C * (1 - ρ) ^ (min δ 1)) ∧
      ‖Λ - lam‖ ≤ C * (1 - ρ) ^ (min δ 1 / 2) ∧ ‖Λ‖ ≤ 2 ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        f z = f ρ + Λ * ((koebe z - koebe ρ) * Complex.exp (g (mobInv ρ z))) := by
  obtain ⟨K, hK0, hK⟩ := h.uniform hf hδ
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hlpos : 0 < ‖lam‖ := norm_pos_iff.2 hl
  set C₁ : ℝ := 3 * ‖lam‖ + 18 * K with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C₂ : ℝ := 4 * (C₁ / ‖lam‖) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C₃ : ℝ := Real.sqrt C₂ * Real.exp (Real.sqrt C₂) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₂ + (C₁ + 2 * C₃), by positivity, fun ρ h0 h1 => ?_⟩
  have hρ := ofReal_mem_ball h0 h1
  set s := 1 - ρ with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsd : 0 < s ^ d := Real.rpow_pos_of_pos hs0 _
  have hsd1 : s ≤ s ^ d := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hd1
  have hsd2 : s ^ d ≤ s ^ (d / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
  have hsd3 : s ^ d ≤ 1 := Real.rpow_le_one hs0.le hs1 hd0.le
  have hF := hf.transform h0 h1
  obtain ⟨g, hg, hg0, hgk, hgE⟩ := hF.exists_energy_le
  set M : ℂ := (1 - (ρ : ℂ) ^ 2) * deriv f ρ with hM
  have hρ2 : (0 : ℝ) < 1 - ρ ^ 2 := by nlinarith
  have hM0 : M ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hρ2.ne')
      ((Grinshpan.Flow.Radial.Loewner.DiskMap.mk hf.hol hf.inj).regular hρ)
  have hρ1 : (1 : ℂ) + ρ ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + ρ).ne'
  have hsC : (1 : ℂ) - ρ ≠ 0 := by exact_mod_cast hs0.ne'
  set Λ : ℂ := M * (1 - ρ) ^ 2 / (1 + ρ) ^ 2 with hΛ
  have hΛ0 : Λ ≠ 0 := div_ne_zero (mul_ne_zero hM0 (pow_ne_zero _ hsC)) (pow_ne_zero _ hρ1)
  -- the representation
  have hrep : ∀ z ∈ ball (0 : ℂ) 1,
      f z = f ρ + Λ * ((koebe z - koebe ρ) * Complex.exp (g (mobInv ρ z))) := by
    intro z hz
    have e1 := hgk _ (mobInv_mem h0 h1 hz)
    rw [mob_mobInv h0 h1 hz, div_eq_iff hM0] at e1
    have hz1 := one_sub_ne_zero hz
    have hz2 := mobInv_den h0 h1 hz
    have e2 : koebe (mobInv ρ z) * M = Λ * (koebe z - koebe ρ) := by
      have e3 : 1 - mobInv ρ z = (1 + ρ) * (1 - z) / (1 - ρ * z) := by
        rw [mobInv, eq_div_iff hz2, sub_mul, div_mul_cancel₀ _ hz2]; ring
      rw [koebe, e3, mobInv, hΛ, koebe, koebe]
      field_simp
      ring
    linear_combination e1 + Complex.exp (g (mobInv ρ z)) * e2
  have hΛ2 : ‖Λ‖ ≤ 2 := by
    have e1 := hf.norm_deriv_le hρ
    rw [Complex.norm_real, Real.norm_of_nonneg h0, le_div_iff₀ (by positivity)] at e1
    have e2 : ‖Λ‖ = (1 - ρ ^ 2) * ‖deriv f ρ‖ * (1 - ρ) ^ 2 / (1 + ρ) ^ 2 := by
      rw [hΛ, hM, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
      have a1 : ‖(1 : ℂ) - (ρ : ℂ) ^ 2‖ = 1 - ρ ^ 2 :=
        norm_eq_of_real (by push_cast; rfl) hρ2.le
      have a2 : ‖(1 : ℂ) - ρ‖ = 1 - ρ :=
        norm_eq_of_real (by push_cast; rfl) hs0.le
      have a3 : ‖(1 : ℂ) + ρ‖ = 1 + ρ :=
        norm_eq_of_real (by push_cast; rfl) (by linarith)
      rw [a1, a2, a3]
    rw [e2, div_le_iff₀ (by positivity)]
    have : (1 - ρ ^ 2) * ‖deriv f ρ‖ * (1 - ρ) ^ 2 = (1 + ρ) * (‖deriv f ρ‖ * (1 - ρ) ^ 3) := by
      ring
    rw [this]
    nlinarith
  -- the limit on the radius
  have hlim : Tendsto (fun x : ℝ => (1 - x) ^ 2 * ‖(f (mob ρ x) - f ρ) / M‖) (𝓝[<] 1)
      (𝓝 (‖lam‖ / ‖Λ‖)) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hx0 : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
        with x a b using ⟨b, a⟩
    let m : ℝ → ℝ := fun x => (x + ρ) / (1 + ρ * x)
    have hmc (x : ℝ) : mob ρ x = (m x : ℂ) := by simp [mob, m]
    have hm1 : ∀ x : ℝ, 0 < x → x < 1 → 1 - m x = (1 - ρ) * (1 - x) / (1 + ρ * x) := by
      intro x a b
      have : 1 + ρ * x ≠ 0 := by positivity
      simp only [m]; field_simp; ring
    have hmt : Tendsto m (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hid.add_const ρ).div ((hid.const_mul ρ).const_add 1) (by simp; linarith)
        simpa [m, div_self (by linarith : (1 : ℝ) + ρ ≠ 0)] using! this
      · filter_upwards [hx0] with x hx
        have := hm1 x hx.1 hx.2
        have h5 : 0 < (1 - ρ) * (1 - x) / (1 + ρ * x) :=
          div_pos (mul_pos hs0 (by linarith [hx.2])) (by nlinarith [hx.1])
        show m x < 1
        linarith
    have hrt : Tendsto (fun r : ℝ => (1 - (r : ℂ)) ^ 2 * f r) (𝓝[<] 1) (𝓝 lam) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hz : Tendsto (fun r : ℝ => K * (1 - r) ^ d) (𝓝[<] 1) (𝓝 0) := by
        have : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 0) := by simpa using hid.const_sub 1
        simpa [Real.zero_rpow hd0.ne'] using
          (this.rpow_const (Or.inr hd0.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ d)).const_mul K
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
      filter_upwards [hx0] with r hr
      exact hK r (by linarith [hr.1]) hr.2
    have hxC : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).comp hid
    have h6 : Tendsto (fun x : ℝ => (((1 - (m x : ℂ)) ^ 2 * f (m x)) * (1 + ρ * x) ^ 2 /
        (1 - ρ) ^ 2 - (1 - (x : ℂ)) ^ 2 * f ρ) / M) (𝓝[<] 1) (𝓝 (lam / Λ)) := by
      have a1 := ((hrt.comp hmt).mul (((hxC.const_mul (ρ : ℂ)).const_add 1).pow 2)).div_const
        ((1 - (ρ : ℂ)) ^ 2)
      have a2 := ((hxC.const_sub 1).pow 2).mul_const (f ρ)
      have a3 := (a1.sub a2).div_const M
      simp only [Function.comp_def] at a3
      convert a3 using 2
      rw [hΛ]
      field_simp
      ring
    have h7 := h6.norm
    rw [norm_div] at h7
    refine h7.congr' ?_
    filter_upwards [hx0] with x hx
    have h8 := hm1 x hx.1 hx.2
    have h9 : (1 : ℂ) + ρ * x ≠ 0 := by
      have : (0 : ℝ) < 1 + ρ * x := by nlinarith [hx.1]
      exact_mod_cast this.ne'
    have h10 : 1 - (m x : ℂ) = (1 - ρ) * (1 - x) / (1 + ρ * x) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h8]; push_cast; rfl
    have h11 : (1 - x) ^ 2 = ‖(1 - (x : ℂ)) ^ 2‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [h11, ← norm_mul, hmc, h10]
    congr 1
    field_simp
  -- the value at `-1/2`
  have hm : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  set e : ℂ := Complex.exp (g (-1 / 2)) with he
  have he1 : 1 ≤ ‖e‖ := by
    have e1 := hF.norm_neg_half
    rw [hgk _ hm, norm_mul, show ‖koebe (-1 / 2)‖ = 2 / 9 by norm_num [koebe], ← he] at e1
    linarith
  have hkey : ‖Λ * e - lam‖ ≤ C₁ * s ^ d := by
    set t : ℝ := 3 * s / (1 + s) with ht
    have ht0 : 0 < t := by positivity
    have ht3 : t ≤ 3 * s := by rw [ht, div_le_iff₀ (by linarith)]; nlinarith
    have ht32 : t ≤ 3 / 2 := by rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hz : ((1 - t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_of_neg_half (by linarith) (by linarith)
    have hinv : mobInv ρ ((1 - t : ℝ) : ℂ) = -1 / 2 := by
      rw [mobInv, div_eq_iff (mobInv_den h0 h1 hz)]
      have : (1 - t) - ρ = -1 / 2 * (1 - ρ * (1 - t)) := by
        have : 1 + s ≠ 0 := by positivity
        rw [ht, show ρ = 1 - s by ring]; field_simp; ring
      exact_mod_cast this
    have e1 := hrep _ hz
    rw [hinv, ← he] at e1
    have e2 := hK (1 - t) (by linarith) (by linarith)
    have e3 := hK ρ (by linarith) h1
    rw [show (1 : ℝ) - (1 - t) = t by ring, show (1 : ℂ) - ((1 - t : ℝ) : ℂ) = t by push_cast; ring]
      at e2
    rw [← hs] at e3
    set E₁ := (t : ℂ) ^ 2 * f ((1 - t : ℝ) : ℂ) - lam with hE₁
    set E₂ := (1 - (ρ : ℂ)) ^ 2 * f ρ - lam with hE₂
    have hsc : ((s : ℝ) : ℂ) = 1 - ρ := by rw [hs]; push_cast; rfl
    have hs1c : (1 : ℂ) + s ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + s ≠ 0)
    have hs0c : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have ht0c : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have htc : (t : ℂ) = 3 * s / (1 + s) := by rw [ht]; push_cast; rfl
    have hkz : koebe ((1 - t : ℝ) : ℂ) = (1 - t) / t ^ 2 := by
      rw [koebe, show (1 : ℂ) - ((1 - t : ℝ) : ℂ) = t by push_cast; ring]; push_cast; rfl
    have hkr : koebe ρ = (1 - s) / s ^ 2 := by
      rw [koebe, hsc]; congr 1; ring
    have hf1 : f ((1 - t : ℝ) : ℂ) = (lam + E₁) / t ^ 2 := by rw [hE₁]; field_simp; ring
    have hf2 : f ρ = (lam + E₂) / s ^ 2 := by rw [hE₂, hsc]; field_simp; ring
    have hw : (2 : ℂ) * (2 - s) ^ 2 ≠ 0 := by
      have : (2 : ℝ) * (2 - s) ^ 2 ≠ 0 := by
        have : 0 < 2 - s := by linarith
        positivity
      exact_mod_cast this
    have e4 : ‖E₁‖ ≤ 3 * (K * s ^ d) := by
      refine e2.trans ?_
      have a1 : t ^ d ≤ (3 * s) ^ d := Real.rpow_le_rpow ht0.le ht3 hd0.le
      have a2 : (3 : ℝ) ^ d ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hd1
      rw [Real.mul_rpow (by norm_num) hs0.le] at a1
      have a3 : t ^ d ≤ 3 * s ^ d := a1.trans (mul_le_mul_of_nonneg_right a2 hsd.le)
      nlinarith [mul_le_mul_of_nonneg_left a3 hK0]
    rw [hkz, hkr, hf1, hf2] at e1
    rw [key_identity hs0c ht0c (by rw [htc]; field_simp) hw e1]
    exact key_bound hs0 hs1 hsd1 hK0 e4 e3
  -- the size of `Λ`, hence of the energy
  have hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ C₂ * s ^ d := by
    intro N
    refine (hgE _ (div_pos hlpos (norm_pos_iff.2 hΛ0)) hlim N).trans ?_
    have a1 : ‖Λ‖ ≤ ‖lam‖ + C₁ * s ^ d := by
      have b1 : ‖Λ‖ ≤ ‖Λ * e‖ := by
        rw [norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) he1
      have b2 : ‖Λ * e‖ ≤ ‖Λ * e - lam‖ + ‖lam‖ := by
        simpa using norm_add_le (Λ * e - lam) lam
      linarith
    have a2 : Real.log (1 / (‖lam‖ / ‖Λ‖)) ≤ C₁ / ‖lam‖ * s ^ d := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [one_div_div, sub_le_iff_le_add, div_le_iff₀ hlpos]
      field_simp
      linarith
    rw [hC₂]; linarith
  have hE0 : 0 ≤ C₂ * s ^ d := by positivity
  have hen : ‖e - 1‖ ≤ C₃ * s ^ (d / 2) := by
    have a1 := norm_neg_half_le hg hg0 hE
    have a2 : Real.sqrt (C₂ * s ^ d) = Real.sqrt C₂ * s ^ (d / 2) := by
      rw [Real.sqrt_mul hC₂0.le, Real.sqrt_eq_rpow (s ^ d), ← Real.rpow_mul hs0.le]
      congr 2; ring
    have a3 : Real.sqrt (C₂ * s ^ d) ≤ Real.sqrt C₂ :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_right hC₂0.le hsd3)
    have a4 := norm_exp_sub_one_le_mul (g (-1 / 2))
    calc _ ≤ ‖g (-1 / 2)‖ * Real.exp ‖g (-1 / 2)‖ := a4
      _ ≤ (Real.sqrt C₂ * s ^ (d / 2)) * Real.exp (Real.sqrt C₂) := by
          refine mul_le_mul (a2 ▸ a1) (Real.exp_le_exp.2 (a1.trans a3)) (by positivity)
            (by positivity)
      _ = _ := by rw [hC₃]; ring
  have hsh : 0 < s ^ (d / 2) := Real.rpow_pos_of_pos hs0 _
  refine ⟨g, Λ, hg, hg0, fun N => (hE N).trans ?_, ?_, hΛ2, hrep⟩
  · nlinarith
  · have a1 : Λ - lam = (Λ * e - lam) - Λ * (e - 1) := by ring
    rw [a1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have a2 : ‖Λ‖ * ‖e - 1‖ ≤ 2 * (C₃ * s ^ (d / 2)) :=
      mul_le_mul hΛ2 hen (norm_nonneg _) (by norm_num)
    have a3 : C₁ * s ^ d ≤ C₁ * s ^ (d / 2) := mul_le_mul_of_nonneg_left hsd2 hC₁0.le
    nlinarith

end
end DurenTauberianCoefficients
