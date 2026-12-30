import Conjectures.TaylorSeriesCentre.Basic

/-!
# The kernel of a stage after a change of the centre

The Taylor coefficients of `z ↦ 1 / (1 + e^σ (1 - φ_a(z) conj ζ))` are computed in closed form
and compared with those of `z ↦ 1 / (1 + e^σ P⁻¹ (1 - z conj ξ))`, where `ξ = φ_{-a}(ζ)` and
`P = (1 - |a|²) / |ζ + a|²`. This `P` is the reciprocal of the number `P` in formula (6) of the text.
-/

namespace TaylorSeriesCentre

open ComplexConjugate

noncomputable section

/-- The denominator `ζ (1 + x) + a`. -/
def kden (a ζ : ℂ) (x : ℝ) : ℂ := ζ * (1 + x) + a

/-- The ratio of the geometric sequence of coefficients. -/
def kratio (a ζ : ℂ) (x : ℝ) : ℂ := (1 + conj a * (ζ * (1 + x))) / kden a ζ x

/-- The factor in front of the geometric sequence. -/
def kfac (a ζ : ℂ) (x : ℝ) : ℂ := ζ * (1 - ‖a‖ ^ 2 : ℝ) / kden a ζ x ^ 2

/-- The Taylor coefficients of the kernel after a change of the centre, with `x = e^{-σ}`. -/
def kcoeff (a ζ : ℂ) (x : ℝ) : ℕ → ℂ
  | 0 => x * ζ / kden a ζ x
  | n + 1 => x * kfac a ζ x * kratio a ζ x ^ n

/-- The number `P = (1 - |a|²) / |ζ + a|²`. It is the reciprocal of the number `P_ε` of the text. -/
def pois (a ζ : ℂ) : ℝ := (1 - ‖a‖ ^ 2) / ‖ζ + a‖ ^ 2

variable {a ζ : ℂ}

lemma one_sub_sq_pos (ha : a ∈ disc) : 0 < 1 - ‖a‖ ^ 2 := by
  have := mem_disc.1 ha
  nlinarith [norm_nonneg a]

lemma conj_mul_self (hζ : ‖ζ‖ = 1) : ζ * conj ζ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp

lemma kden_lower (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) : 1 - ‖a‖ ≤ ‖kden a ζ x‖ := by
  have h1 : ‖ζ * (1 + x : ℂ)‖ = 1 + x := by
    rw [norm_mul, hζ, one_mul]
    have : (1 + x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 := norm_sub_norm_le (ζ * (1 + x : ℂ)) (-a)
  rw [h1, norm_neg, sub_neg_eq_add] at h2
  rw [kden]; linarith

lemma kden_upper (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖kden a ζ x‖ ≤ 3 := by
  have h1 : ‖ζ * (1 + x : ℂ)‖ = 1 + x := by
    rw [norm_mul, hζ, one_mul]
    have : (1 + x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 := norm_add_le (ζ * (1 + x : ℂ)) a
  have := mem_disc.1 ha
  rw [kden]; linarith

lemma kden_ne_zero (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) : kden a ζ x ≠ 0 := by
  have h1 := kden_lower (a := a) hζ hx
  have := mem_disc.1 ha
  exact norm_pos_iff.1 (by linarith)

lemma norm_kratio_le (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖kratio a ζ x‖ ≤ 1 - (1 - ‖a‖ ^ 2) / 9 * x := by
  have h0 := norm_pos_iff.2 (kden_ne_zero ha hζ hx)
  have hp := one_sub_sq_pos ha
  have hy : ‖ζ * (1 + x : ℂ)‖ ^ 2 = (1 + x) ^ 2 := by
    rw [norm_mul, hζ, one_mul]
    have : (1 + x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 := normSq_identity (-a) (ζ * (1 + x))
  rw [norm_neg, hy, map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add] at h1
  have h3 : ‖kratio a ζ x‖ ^ 2 = 1 - (1 - ‖a‖ ^ 2) * (2 * x + x ^ 2) / ‖kden a ζ x‖ ^ 2 := by
    rw [kratio, norm_div, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity),
      kden]
    linarith
  have h4 : (1 - ‖a‖ ^ 2) * (2 * x + x ^ 2) / 9 ≤
      (1 - ‖a‖ ^ 2) * (2 * x + x ^ 2) / ‖kden a ζ x‖ ^ 2 := by
    have : ‖kden a ζ x‖ ^ 2 ≤ 9 := by nlinarith [kden_upper ha hζ hx hx1]
    gcongr
  nlinarith [sq_nonneg (‖kratio a ζ x‖ - 1), mul_nonneg hp.le (sq_nonneg x)]

/-- The power series of the kernel. -/
lemma hasSum_kcoeff (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : HasSum (fun n => kcoeff a ζ x n * z ^ n)
      (1 / (1 + (x : ℂ)⁻¹ * (1 - mob a z * conj ζ))) := by
  have hD := kden_ne_zero ha hζ hx.le
  have hr := norm_kratio_le ha hζ hx.le hx1
  have hp := one_sub_sq_pos ha
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hθ : ‖kratio a ζ x * z‖ < 1 := by
    rw [norm_mul]
    have : 0 < (1 - ‖a‖ ^ 2) / 9 * x := by positivity
    nlinarith [norm_nonneg z, norm_nonneg (kratio a ζ x)]
  have h1 := (hasSum_geometric_of_norm_lt_one hθ).mul_left (x * kfac a ζ x * z)
  have h2 : HasSum (fun n => kcoeff a ζ x (n + 1) * z ^ (n + 1))
      (x * kfac a ζ x * z * (1 - kratio a ζ x * z)⁻¹) := by
    convert h1 using 2 with n
    simp only [kcoeff]; ring
  rw [← hasSum_nat_add_iff' 1]
  convert h2 using 1
  have hz1 := den_ne_zero ha hz
  have hq : 1 - kratio a ζ x * z ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h] at hθ; simp at hθ
  have hc := conj_mul_self hζ
  have haa : (a : ℂ) * conj a = (‖a‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hqD : kden a ζ x * (1 - kratio a ζ x * z) =
      kden a ζ x - (1 + conj a * (ζ * (1 + x))) * z := by
    rw [mul_sub, mul_one, kratio, ← mul_assoc, mul_div_cancel₀ _ hD]
  have hker : (1 + (x : ℂ)⁻¹ * (1 - mob a z * conj ζ)) =
      kden a ζ x * (1 - kratio a ζ x * z) / (x * ζ * (1 - conj a * z)) := by
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hx0 hζ0) hz1), hqD]
    have e1 : mob a z * (1 - conj a * z) = z - a := div_mul_cancel₀ _ hz1
    have e2 : (x : ℂ)⁻¹ * x = 1 := inv_mul_cancel₀ hx0
    rw [kden]
    linear_combination (-(conj ζ * ζ * ((x : ℂ)⁻¹ * x))) * e1 +
      (ζ * (1 - conj a * z) - conj ζ * ζ * (z - a)) * e2 - (z - a) * hc
  rw [hker, one_div_div]
  have hsum : ∑ i ∈ Finset.range 1, kcoeff a ζ x i * z ^ i = x * ζ / kden a ζ x := by
    simp [kcoeff]
  rw [hsum, sub_eq_iff_eq_add, div_eq_iff (mul_ne_zero hD hq), add_mul]
  have e3 : x * kfac a ζ x * z * (1 - kratio a ζ x * z)⁻¹ * (kden a ζ x * (1 - kratio a ζ x * z)) =
      x * kfac a ζ x * z * kden a ζ x := by
    rw [mul_comm (kden a ζ x), ← mul_assoc, inv_mul_cancel_right₀ hq]
  have e4 : kfac a ζ x * kden a ζ x = ζ * (1 - ‖a‖ ^ 2 : ℝ) / kden a ζ x := by
    rw [kfac]; field_simp
  have e5 : x * ζ / kden a ζ x * (kden a ζ x * (1 - kratio a ζ x * z)) =
      x * ζ * (1 - kratio a ζ x * z) := by field_simp
  rw [e3, e5]
  have e6 : kratio a ζ x = conj a + (1 - ‖a‖ ^ 2 : ℝ) / kden a ζ x := by
    rw [kratio, div_eq_iff hD, add_mul, div_mul_cancel₀ _ hD, kden]
    push_cast
    linear_combination -haa
  linear_combination (-(x * z)) * e4 + x * ζ * z * e6

lemma norm_kfac_le (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖kfac a ζ x‖ ≤ 1 / (1 - ‖a‖) ^ 2 := by
  have hd : 0 < 1 - ‖a‖ := by have := mem_disc.1 ha; linarith
  have hp := one_sub_sq_pos ha
  rw [kfac, norm_div, norm_mul, hζ, one_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hp.le]
  have := kden_lower (a := a) hζ hx
  gcongr
  nlinarith [norm_nonneg a]

lemma norm_kcoeff_le (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    ‖kcoeff a ζ x n‖ ≤ 1 / (1 - ‖a‖) ^ 2 := by
  have hd : 0 < 1 - ‖a‖ := by have := mem_disc.1 ha; linarith
  have hd1 : 1 - ‖a‖ ≤ 1 := by linarith [norm_nonneg a]
  have hxn : ‖(x : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx]
  cases n with
  | zero =>
    rw [kcoeff, norm_div, norm_mul, hζ, mul_one]
    have := kden_lower (a := a) hζ hx
    calc ‖(x : ℂ)‖ / ‖kden a ζ x‖ ≤ 1 / (1 - ‖a‖) := by gcongr
      _ ≤ 1 / (1 - ‖a‖) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
  | succ n =>
    have h1 := norm_kratio_le ha hζ hx hx1
    have hp := one_sub_sq_pos ha
    have h2 : ‖kratio a ζ x‖ ≤ 1 := by
      have : 0 ≤ (1 - ‖a‖ ^ 2) / 9 * x := by positivity
      linarith
    rw [kcoeff, norm_mul, norm_mul, norm_pow]
    calc _ ≤ 1 * (1 / (1 - ‖a‖) ^ 2) * 1 := by
          gcongr
          · exact norm_kfac_le ha hζ hx
          · exact pow_le_one₀ (norm_nonneg _) h2
      _ = _ := by ring

lemma continuousOn_kcoeff (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) (n : ℕ) :
    ContinuousOn (fun x : ℝ => kcoeff a ζ x n) (Set.Ici 0) := by
  have h : ContinuousOn (fun x : ℝ => kden a ζ x) (Set.Ici 0) := by unfold kden; fun_prop
  have h0 : ∀ x ∈ Set.Ici (0 : ℝ), kden a ζ x ≠ 0 := fun x hx => kden_ne_zero ha hζ hx
  cases n with
  | zero => exact ContinuousOn.div (by fun_prop) h h0
  | succ n =>
    refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (ContinuousOn.pow ?_ n)
    · exact ContinuousOn.div (by fun_prop) (h.pow 2) fun x hx => pow_ne_zero 2 (h0 x hx)
    · exact ContinuousOn.div (by fun_prop) h h0

/-! ### Comparison with the model kernel -/

lemma sum_geometric_le {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ρ ^ n ≤ 1 / (1 - ρ) := by
  have := (summable_geometric_of_lt_one h0 hρ).sum_le_tsum (Finset.range N)
    fun n _ => by positivity
  rwa [tsum_geometric_of_lt_one h0 hρ, ← one_div] at this

/-- Partial sums of the differences of two geometric sequences. -/
lemma sum_pow_sub_le {θ θ' : ℂ} {ρ : ℝ} (h1 : ‖θ‖ ≤ ρ) (h2 : ‖θ'‖ ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖θ ^ n - θ' ^ n‖ ≤ ‖θ - θ'‖ / (1 - ρ) ^ 2 := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans h1
  have hρ' : 0 < 1 - ρ := by linarith
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_zero, pow_zero, sub_self, norm_zero, add_zero]
    calc ∑ n ∈ Finset.range N, ‖θ ^ (n + 1) - θ' ^ (n + 1)‖
        ≤ ∑ n ∈ Finset.range N, (ρ * ‖θ ^ n - θ' ^ n‖ + ‖θ - θ'‖ * ρ ^ n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have e : θ ^ (n + 1) - θ' ^ (n + 1) = θ * (θ ^ n - θ' ^ n) + (θ - θ') * θ' ^ n := by ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
      _ = ρ * ∑ n ∈ Finset.range N, ‖θ ^ n - θ' ^ n‖ + ‖θ - θ'‖ * ∑ n ∈ Finset.range N, ρ ^ n := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ρ * (‖θ - θ'‖ / (1 - ρ) ^ 2) + ‖θ - θ'‖ * (1 / (1 - ρ)) := by
          have := sum_geometric_le h0 hρ N
          gcongr
      _ = _ := by field_simp; ring

lemma pois_pos (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) : 0 < pois a ζ := by
  have h := kden_ne_zero ha hζ le_rfl
  have : ζ + a ≠ 0 := by simpa [kden] using h
  have := norm_pos_iff.2 this
  exact div_pos (one_sub_sq_pos ha) (by positivity)

/-- The Taylor coefficients of `1 / (1 + b⁻¹ (1 - z conj ξ))`. For `b = P e^{-σ}` this is
`1 / (1 + e^σ P⁻¹ (1 - z conj ξ))`. -/
def model (ξ : ℂ) (b : ℝ) (n : ℕ) : ℂ := (b / (1 + b) ^ (n + 1) : ℝ) * conj ξ ^ n

lemma conj_mob_neg (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) : conj (mob (-a) ζ) = kratio a ζ 0 := by
  have h1 := conj_mul_self (norm_mob_of_norm_one (neg_mem_disc ha) hζ)
  have h2 := kden_ne_zero ha hζ le_rfl
  have h3 := den_ne_zero (neg_mem_disc ha) hζ.le
  simp only [map_neg, neg_mul, sub_neg_eq_add] at h3
  have h4 : mob (-a) ζ * kratio a ζ 0 = 1 := by
    simp only [kden, Complex.ofReal_zero, add_zero, mul_one] at h2
    simp only [mob, kratio, kden, Complex.ofReal_zero, add_zero, mul_one, map_neg, neg_mul,
      sub_neg_eq_add]
    rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero h3 h2)]
  have h5 : mob (-a) ζ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact mul_left_cancel₀ h5 (h1.trans h4.symm)

lemma pois_mul_kratio (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) :
    (pois a ζ : ℂ) * kratio a ζ 0 = kfac a ζ 0 := by
  have h2 := kden_ne_zero ha hζ le_rfl
  have h3 : (‖ζ + a‖ ^ 2 : ℂ) = (ζ + a) * conj (ζ + a) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hc := conj_mul_self hζ
  simp only [kden, Complex.ofReal_zero, add_zero, mul_one] at h2
  have h4 : conj (ζ + a) ≠ 0 := (map_ne_zero _).2 h2
  have h5 : 1 + conj a * ζ = ζ * conj (ζ + a) := by
    rw [map_add]; linear_combination -hc
  simp only [pois, kratio, kfac, kden, Complex.ofReal_zero, add_zero, mul_one]
  rw [Complex.ofReal_div, Complex.ofReal_pow, h3, h5]
  field_simp

lemma pois_ge (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) : (1 - ‖a‖ ^ 2) / 4 ≤ pois a ζ := by
  have h := norm_pos_iff.2 (kden_ne_zero ha hζ le_rfl)
  simp only [kden, Complex.ofReal_zero, add_zero, mul_one] at h
  have hp := one_sub_sq_pos ha
  have h2 : ‖ζ + a‖ ≤ 2 := by
    have := norm_add_le ζ a
    have := mem_disc.1 ha
    linarith
  rw [pois]
  gcongr
  nlinarith

/-- **Formula (6).** The two kernels differ by `O(e^{-σ})` in the norm. Here `x = e^{-σ}`. -/
theorem kernel_compare (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ N : ℕ, ∑ n ∈ Finset.range N,
      ‖kcoeff a ζ x n - model (mob (-a) ζ) (pois a ζ * x) n‖ ≤ C * x := by
  have hd : 0 < 1 - ‖a‖ := by have := mem_disc.1 ha; linarith
  have hp := one_sub_sq_pos ha
  have hp1 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hP := pois_pos ha hζ
  have hPge := pois_ge ha hζ
  set d := 1 - ‖a‖ with hddef
  set P := pois a ζ with hPdef
  set c := (1 - ‖a‖ ^ 2) / 9 with hcdef
  have hc : 0 < c := by positivity
  have hc9 : c ≤ 1 / 9 := by rw [hcdef]; linarith
  set C1 := 6 / d ^ 4 + 2 * P / d ^ 2
  set C2 := 1 / d ^ 3 + P / d ^ 2
  refine ⟨1 / d + P + C1 / c + C2 / (d ^ 2 * c ^ 2), by positivity, fun x hx hx1 N => ?_⟩
  set b := P * x with hb
  have hb0 : 0 < b := by positivity
  set D := kden a ζ x with hD
  set D0 := kden a ζ 0 with hD0
  have hDn : D ≠ 0 := kden_ne_zero ha hζ hx.le
  have hD0n : D0 ≠ 0 := kden_ne_zero ha hζ le_rfl
  have hDl : d ≤ ‖D‖ := kden_lower hζ hx.le
  have hD0l : d ≤ ‖D0‖ := kden_lower hζ le_rfl
  have hDu : ‖D‖ ≤ 3 := kden_upper ha hζ hx.le hx1
  have hD0u : ‖D0‖ ≤ 3 := kden_upper ha hζ le_rfl zero_le_one
  have hDD : D = D0 + ζ * x := by simp only [hD, hD0, kden]; push_cast; ring
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hpn : ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le]; exact hp1
  set θ := kratio a ζ x with hθ
  set θ0 := kratio a ζ 0 with hθ0
  set K := kfac a ζ x with hK
  set K0 := kfac a ζ 0 with hK0
  have hPθ : (P : ℂ) * θ0 = K0 := pois_mul_kratio ha hζ
  have hK0n : ‖K0‖ ≤ 1 / d ^ 2 := norm_kfac_le ha hζ le_rfl
  set u : ℂ := (((1 + b)⁻¹ : ℝ) : ℂ) with hu
  have hbC : (1 + (b : ℂ)) ≠ 0 := by
    have : (1 + (b : ℂ)) = ((1 + b : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by positivity : (1 + b) ≠ 0)
  have huv : u = (1 + (b : ℂ))⁻¹ := by rw [hu]; push_cast; rfl
  have hun : ‖u‖ = (1 + b)⁻¹ := by
    rw [hu, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hun1 : ‖u‖ ≤ 1 := by rw [hun]; exact inv_le_one_of_one_le₀ (by linarith)
  have h1u : ‖1 - u‖ ≤ b := by
    have : 1 - u = ((1 - (1 + b)⁻¹ : ℝ) : ℂ) := by rw [hu]; push_cast; ring
    rw [this, Complex.norm_real]
    have e : 1 - (1 + b)⁻¹ = b / (1 + b) := by field_simp; ring
    rw [e, Real.norm_of_nonneg (by positivity)]
    exact div_le_self hb0.le (by linarith)
  -- the ratio of the model
  set θ' := θ0 * u with hθ'
  have hθ0n : ‖θ0‖ = 1 := by
    rw [hθ0, ← conj_mob_neg ha hζ, Complex.norm_conj]
    exact norm_mob_of_norm_one (neg_mem_disc ha) hζ
  have hr1 : ‖θ‖ ≤ 1 - c * x := norm_kratio_le ha hζ hx.le hx1
  have hr2 : ‖θ'‖ ≤ 1 - c * x := by
    rw [hθ', norm_mul, hθ0n, one_mul, hun, inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : 0 ≤ P * (1 - c * x) - c := by
      have : c * x ≤ 1 / 9 := by nlinarith
      nlinarith
    have h2 := mul_nonneg hx.le h1
    rw [hb]; nlinarith
  have hρ : 1 - c * x < 1 := by have := mul_pos hc hx; linarith
  -- the difference of the factors
  have b1 : ‖K - K0 * u ^ 2‖ ≤ C1 * x := by
    have e1 : K - K0 = ζ * (1 - ‖a‖ ^ 2 : ℝ) * (-(ζ * x) * (D0 + D)) / (D0 ^ 2 * D ^ 2) := by
      rw [hK, hK0, kfac, kfac, ← hD, ← hD0, div_sub_div _ _ (pow_ne_zero 2 hDn)
        (pow_ne_zero 2 hD0n), div_eq_div_iff (by positivity) (by positivity), hDD]
      ring
    have e2 : ‖K - K0‖ ≤ 6 / d ^ 4 * x := by
      rw [e1, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, hζ, hxn,
        norm_pow, norm_pow]
      calc _ ≤ 1 * 1 * (1 * x * (3 + 3)) / (d ^ 2 * d ^ 2) := by
            have := norm_add_le D0 D
            gcongr
            linarith
        _ = _ := by field_simp; norm_num
    have e3 : K - K0 * u ^ 2 = (K - K0) + K0 * ((1 - u) * (1 + u)) := by ring
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e4 : ‖1 + u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    calc _ ≤ 6 / d ^ 4 * x + 1 / d ^ 2 * (b * 2) := by gcongr
      _ = _ := by simp only [C1, hb]; ring
  -- the difference of the ratios
  have b2 : ‖θ - θ'‖ ≤ C2 * x ^ 2 := by
    have e1 : θ - θ' = x * ζ * (1 - ‖a‖ ^ 2 : ℝ) / D0 * (ζ * x / (D0 * D) - (1 - u) / D0) := by
      have f1 : θ - θ0 = -(ζ * x * (1 - ‖a‖ ^ 2 : ℝ)) / (D * D0) := by
        have haa : (a : ℂ) * conj a = (‖a‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [hθ, hθ0, kratio, kratio, ← hD, ← hD0, div_sub_div _ _ hDn hD0n]
        congr 1
        simp only [hD, hD0, kden]
        push_cast
        linear_combination (ζ * x) * haa
      have f2 : θ0 * (1 - u) = x * K0 * u := by
        rw [← hPθ, huv, hb]
        rw [hb] at hbC
        push_cast at hbC ⊢
        field_simp
        ring
      have f3 : K0 = ζ * (1 - ‖a‖ ^ 2 : ℝ) / D0 ^ 2 := by rw [hK0, kfac, ← hD0]
      have f4 : θ - θ' = (θ - θ0) + θ0 * (1 - u) := by rw [hθ']; ring
      rw [f4, f1, f2, f3, div_sub_div _ _ (mul_ne_zero hD0n hDn) hD0n]
      field_simp
      rw [hDD]; ring
    rw [e1, norm_mul, norm_div, norm_mul, norm_mul, hζ, hxn]
    have e2 : ‖ζ * x / (D0 * D) - (1 - u) / D0‖ ≤ x / (d * d) + b / d := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_mul, norm_mul, hζ, hxn, one_mul]
      gcongr
    calc _ ≤ x * 1 * 1 / d * (x / (d * d) + b / d) := by gcongr
      _ = _ := by simp only [C2, hb]; field_simp
  -- the terms
  have hterm : ∀ n, kcoeff a ζ x (n + 1) - model (mob (-a) ζ) b (n + 1) =
      x * ((K - K0 * u ^ 2) * θ ^ n + K0 * u ^ 2 * (θ ^ n - θ' ^ n)) := by
    intro n
    have e : model (mob (-a) ζ) b (n + 1) = x * (K0 * u ^ 2 * θ' ^ n) := by
      rw [model, conj_mob_neg ha hζ, ← hθ0, ← hPθ, hθ', huv, hb]
      push_cast
      rw [div_eq_mul_inv, ← inv_pow]
      ring
    rw [e, kcoeff]; ring
  have hterm0 : ‖kcoeff a ζ x 0 - model (mob (-a) ζ) b 0‖ ≤ (1 / d + P) * x := by
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖kcoeff a ζ x 0‖ ≤ x / d := by
      rw [kcoeff, norm_div, norm_mul, hζ, hxn, mul_one]; gcongr
    have e2 : ‖model (mob (-a) ζ) b 0‖ ≤ b := by
      rw [model, pow_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_self hb0.le (by simp; exact hb0.le)
    calc _ ≤ x / d + b := add_le_add e1 e2
      _ = _ := by rw [hb]; ring
  calc ∑ n ∈ Finset.range N, ‖kcoeff a ζ x n - model (mob (-a) ζ) b n‖
      ≤ ∑ n ∈ Finset.range (N + 1), ‖kcoeff a ζ x n - model (mob (-a) ζ) b n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun _ _ _ => norm_nonneg _
    _ = ∑ n ∈ Finset.range N, ‖kcoeff a ζ x (n + 1) - model (mob (-a) ζ) b (n + 1)‖ +
          ‖kcoeff a ζ x 0 - model (mob (-a) ζ) b 0‖ := Finset.sum_range_succ' _ _
    _ ≤ ∑ n ∈ Finset.range N, x * (C1 * x * (1 - c * x) ^ n + 1 / d ^ 2 * ‖θ ^ n - θ' ^ n‖) +
          (1 / d + P) * x := by
        refine add_le_add (Finset.sum_le_sum fun n _ => ?_) hterm0
        rw [hterm, norm_mul, hxn]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hx.le
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
        have : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hun1
        have h2 : ‖K0‖ * ‖u‖ ^ 2 ≤ 1 / d ^ 2 :=
          (mul_le_of_le_one_right (norm_nonneg _) this).trans hK0n
        gcongr
    _ = x * (C1 * x * ∑ n ∈ Finset.range N, (1 - c * x) ^ n +
          1 / d ^ 2 * ∑ n ∈ Finset.range N, ‖θ ^ n - θ' ^ n‖) + (1 / d + P) * x := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ x * (C1 * x * (1 / (c * x)) + 1 / d ^ 2 * (C2 * x ^ 2 / (c * x) ^ 2)) +
          (1 / d + P) * x := by
        have g1 := sum_geometric_le ((norm_nonneg _).trans hr1) hρ N
        have g2 := (sum_pow_sub_le hr1 hr2 hρ N).trans
          (div_le_div_of_nonneg_right b2 (by positivity))
        rw [sub_sub_cancel] at g1 g2
        have : 0 ≤ C1 := by positivity
        gcongr
    _ = _ := by field_simp; ring

end

end TaylorSeriesCentre
