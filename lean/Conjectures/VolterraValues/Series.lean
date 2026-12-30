import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Exponentials and logarithms of power series, with bounds

`expSeq a` and `logSeq f` are the coefficient sequences of `exp (∑ a k u ^ k)` and of the
logarithm of `∑ f k u ^ k` (with `a 0 = 0` and `f 0 = 1`), defined by the usual recursions. The
bounds are uniform in the sequences, because later the coefficients depend on a parameter.
-/

open Set Metric Filter Topology Finset

namespace VolterraValues

/-- The coefficients of the exponential of a power series without constant term. -/
noncomputable def expSeq (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => ((n : ℂ) + 1)⁻¹ * ∑ k : Fin (n + 1), ((k : ℕ) + 1 : ℂ) * a (k + 1) * expSeq a (n - k)

/-- The coefficients of the logarithm of a power series with constant term `1`. -/
noncomputable def logSeq (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f (n + 1) -
      ((n : ℂ) + 1)⁻¹ * ∑ k : Fin n, ((k : ℕ) + 1 : ℂ) * logSeq f (k + 1) * f (n - k)

/-- The Cauchy product. -/
def conv (c d : ℕ → ℂ) (n : ℕ) : ℂ := ∑ p ∈ antidiagonal n, c p.1 * d p.2

/-- The coefficients of the derivative. -/
def shiftD (c : ℕ → ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) * c (n + 1)

lemma conv_eq_range (c d : ℕ → ℂ) (n : ℕ) :
    conv c d n = ∑ k ∈ range (n + 1), c k * d (n - k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => c i * d j) n

lemma succ_ne (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n

lemma shiftD_expSeq (a : ℕ → ℂ) (n : ℕ) :
    shiftD (expSeq a) n = conv (shiftD a) (expSeq a) n := by
  rw [conv_eq_range, shiftD, expSeq, mul_inv_cancel_left₀ (succ_ne n),
    Finset.sum_range fun k => shiftD a k * expSeq a (n - k)]
  rfl

/-- The differential equation determines the exponential. -/
lemma eq_expSeq {a g : ℕ → ℂ} (h0 : g 0 = 1) (h : ∀ n, shiftD g n = conv (shiftD a) g n) :
    g = expSeq a := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [h0, expSeq]
    · have h1 : shiftD g n = shiftD (expSeq a) n := by
        rw [h, shiftD_expSeq, conv_eq_range, conv_eq_range]
        exact Finset.sum_congr rfl fun k _ => by rw [ih (n - k) (by omega)]
      exact mul_left_cancel₀ (succ_ne n) h1

lemma expSeq_logSeq {f : ℕ → ℂ} (hf : f 0 = 1) : expSeq (logSeq f) = f := by
  refine (eq_expSeq hf fun n => ?_).symm
  rw [conv_eq_range, Finset.sum_range_succ, Nat.sub_self, hf, mul_one, shiftD, shiftD, logSeq,
    mul_sub, mul_inv_cancel_left₀ (succ_ne n),
    Finset.sum_range fun k => shiftD (logSeq f) k * f (n - k)]
  simp only [shiftD]
  ring

lemma conv_expSeq (a b : ℕ → ℂ) : conv (expSeq a) (expSeq b) = expSeq (a + b) := by
  have e : ∀ c : ℕ → ℂ, PowerSeries.mk (shiftD c) = PowerSeries.derivative (PowerSeries.mk c) := by
    intro c; ext n
    simp [shiftD, PowerSeries.coeff_derivative, mul_comm]
  have m : ∀ c d : ℕ → ℂ, PowerSeries.mk (conv c d) = PowerSeries.mk c * PowerSeries.mk d := by
    intro c d; ext n
    simp [conv, PowerSeries.coeff_mul]
  have hE : ∀ c : ℕ → ℂ, PowerSeries.derivative (PowerSeries.mk (expSeq c)) =
      PowerSeries.derivative (PowerSeries.mk c) * PowerSeries.mk (expSeq c) := by
    intro c
    rw [← e, ← e, ← m]
    congr 1; funext n; exact shiftD_expSeq c n
  refine eq_expSeq (by simp [conv, expSeq]) fun n => ?_
  have h : PowerSeries.mk (shiftD (conv (expSeq a) (expSeq b))) =
      PowerSeries.mk (conv (shiftD (a + b)) (conv (expSeq a) (expSeq b))) := by
    rw [m, e, e, m, Derivation.leibniz, hE, hE]
    have : PowerSeries.mk (a + b) = PowerSeries.mk a + PowerSeries.mk b := by ext; simp
    rw [this, map_add]
    simp only [smul_eq_mul]
    ring
  simpa using congrArg (PowerSeries.coeff n) h

/-! ### Bounds -/

/-- A geometric bound for the coefficients of the exponential. It depends only on the bound for
the exponent. -/
lemma exists_expSeq_bound {C τ τ' : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hττ : τ < τ') :
    ∃ A, 0 ≤ A ∧ ∀ a : ℕ → ℂ, (∀ k, ‖a k‖ ≤ C * τ ^ k) → ∀ n, ‖expSeq a n‖ ≤ A * τ' ^ n := by
  have hτ' : 0 < τ' := hτ.trans hττ
  set q := τ / τ' with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one hτ').2 hττ
  have hsum : Summable fun k : ℕ => (k : ℝ) * q ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rwa [Real.norm_of_nonneg hq0.le])
  set S := ∑' k : ℕ, (k : ℝ) * q ^ k with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  set B := max 1 (C * S) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (C * S)
  refine ⟨B ^ n₀, by positivity, fun a ha n => ?_⟩
  suffices h : ‖expSeq a n‖ ≤ B ^ min n n₀ * τ' ^ n from
    h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (min_le_right _ _)) (by positivity))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [expSeq]
    have h1 : ∀ k ∈ range (n + 1), ‖shiftD a k * expSeq a (n - k)‖ ≤
        (B ^ min n n₀ * τ' ^ (n + 1) * C) * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [norm_mul, shiftD, norm_mul]
      have h2 : ‖((k : ℂ) + 1)‖ = ((k + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_add_one, Complex.norm_natCast]
      have h3 : ‖expSeq a (n - k)‖ ≤ B ^ min n n₀ * τ' ^ (n - k) :=
        (ih (n - k) (by omega)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hB1 (by omega)) (by positivity))
      have h4 : τ' ^ (n + 1) = τ' ^ (n - k) * τ' ^ (k + 1) := by rw [← pow_add]; congr 1; omega
      have h5 : q ^ (k + 1) * τ' ^ (k + 1) = τ ^ (k + 1) := by
        rw [← mul_pow, hq, div_mul_cancel₀ _ hτ'.ne']
      rw [h2]
      calc _ ≤ ((k + 1 : ℕ) : ℝ) * (C * τ ^ (k + 1)) * (B ^ min n n₀ * τ' ^ (n - k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ha _) (by positivity)) h3 (norm_nonneg _)
              (by positivity)
        _ = _ := by rw [h4, ← h5]; ring
    have h2 : ‖shiftD (expSeq a) n‖ ≤ B ^ min n n₀ * τ' ^ (n + 1) * (C * S) := by
      rw [shiftD_expSeq, conv_eq_range]
      refine (norm_sum_le_of_le _ h1).trans ?_
      rw [← Finset.mul_sum, mul_assoc _ C]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
      have h6 := hsum.sum_le_tsum (range (n + 2)) fun k _ => by positivity
      rw [Finset.sum_range_succ'] at h6
      simpa using h6
    rw [shiftD, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast] at h2
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h7 : ‖expSeq a (n + 1)‖ ≤ B ^ min n n₀ * τ' ^ (n + 1) * (C * S / ((n + 1 : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hn1]; linarith
    refine h7.trans ?_
    have hP : 0 ≤ B ^ min n n₀ * τ' ^ (n + 1) := by positivity
    rcases lt_or_ge n n₀ with h | h
    · rw [min_eq_left h.le, min_eq_left (by omega : n + 1 ≤ n₀), pow_succ B n]
      rw [mul_right_comm (B ^ n) B]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) (by positivity)
      exact div_le_self (by positivity) (by exact_mod_cast Nat.le_add_left 1 n)
    · rw [min_eq_right h, min_eq_right (by omega : n₀ ≤ n + 1)]
      rw [min_eq_right h] at hP
      refine mul_le_of_le_one_right hP ((div_le_one hn1).2 (hn₀.trans ?_))
      exact_mod_cast h.trans (Nat.le_succ n)

lemma exists_conv_bound {A B τ τ' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 < τ) (hττ : τ < τ') :
    ∃ C, 0 ≤ C ∧ ∀ c d : ℕ → ℂ, (∀ k, ‖c k‖ ≤ A * τ ^ k) → (∀ k, ‖d k‖ ≤ B * τ' ^ k) →
      ∀ n, ‖conv c d n‖ ≤ C * τ' ^ n := by
  have hτ' : 0 < τ' := hτ.trans hττ
  set q := τ / τ' with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one hτ').2 hττ
  have hsum := summable_geometric_of_lt_one hq0.le hq1
  refine ⟨A * B * (1 - q)⁻¹, by have := sub_pos.2 hq1; positivity, fun c d hc hd n => ?_⟩
  rw [conv_eq_range]
  have h1 : ∀ k ∈ range (n + 1), ‖c k * d (n - k)‖ ≤ A * B * τ' ^ n * q ^ k := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [norm_mul]
    have h4 : τ' ^ n = τ' ^ (n - k) * τ' ^ k := by rw [← pow_add]; congr 1; omega
    have h5 : q ^ k * τ' ^ k = τ ^ k := by rw [← mul_pow, hq, div_mul_cancel₀ _ hτ'.ne']
    calc _ ≤ (A * τ ^ k) * (B * τ' ^ (n - k)) :=
          mul_le_mul (hc _) (hd _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [h4, ← h5]; ring
  refine (norm_sum_le_of_le _ h1).trans ?_
  rw [← Finset.mul_sum, mul_right_comm _ (1 - q)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hq0.le hq1]
  exact hsum.sum_le_tsum _ fun k _ => by positivity

/-! ### Values -/

/-- The value of the power series with coefficients `c`. -/
noncomputable def ev (c : ℕ → ℂ) (u : ℂ) : ℂ := ∑' n, c n * u ^ n

lemma summable_ev {c : ℕ → ℂ} {A τ : ℝ} (hc : ∀ n, ‖c n‖ ≤ A * τ ^ n) (hτ : 0 < τ) {u : ℂ}
    (hu : τ * ‖u‖ < 1) : Summable fun n => ‖c n * u ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) hu).mul_left A)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

lemma ev_conv {c d : ℕ → ℂ} {A B τ : ℝ} (hc : ∀ n, ‖c n‖ ≤ A * τ ^ n)
    (hd : ∀ n, ‖d n‖ ≤ B * τ ^ n) (hτ : 0 < τ) {u : ℂ} (hu : τ * ‖u‖ < 1) :
    ev (conv c d) u = ev c u * ev d u := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_ev hc hτ hu)
    (summable_ev hd hτ hu)]
  refine tsum_congr fun n => ?_
  rw [conv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

lemma ev_zero (c : ℕ → ℂ) : ev c 0 = c 0 := by
  unfold ev
  rw [tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

lemma hasDerivAt_ev {c : ℕ → ℂ} {A τ : ℝ} (hc : ∀ n, ‖c n‖ ≤ A * τ ^ n) (hτ : 0 < τ) {u : ℂ}
    (hu : τ * ‖u‖ < 1) : HasDerivAt (ev c) (ev (shiftD c) u) u := by
  obtain ⟨s, hs1, hs2⟩ := exists_between ((lt_div_iff₀' hτ).2 hu)
  have hs0 : 0 < s := (norm_nonneg _).trans_lt hs1
  have hs2' : τ * s < 1 := (lt_div_iff₀' hτ).1 hs2
  have hsum : Summable fun n => A * (τ * s) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hs2').mul_left A
  have hle : ∀ n, ∀ w ∈ ball (0 : ℂ) s, ‖c n * w ^ n‖ ≤ A * (τ * s) ^ n := by
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    have hA : 0 ≤ A * τ ^ n := (norm_nonneg _).trans (hc n)
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (by positivity) hA
  have hdiff : ∀ n, DifferentiableOn ℂ (fun w : ℂ => c n * w ^ n) (ball 0 s) := fun n => by fun_prop
  have hmem : u ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 hs1
  have h1 := Complex.hasSum_deriv_of_summable_norm hsum hdiff isOpen_ball hle hmem
  have h2 : DifferentiableAt ℂ (ev c) u :=
    (Complex.differentiableOn_tsum_of_summable_norm hsum hdiff isOpen_ball hle).differentiableAt
      (isOpen_ball.mem_nhds hmem)
  have h3 : deriv (ev c) u = ev (shiftD c) u := by
    have h4 := (hasSum_nat_add_iff' 1).2 h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, deriv_const,
      sub_zero] at h4
    refine h4.tsum_eq.symm.trans (tsum_congr fun n => ?_)
    have h5 : HasDerivAt (fun w : ℂ => c (n + 1) * w ^ (n + 1))
        (c (n + 1) * (((n + 1 : ℕ) : ℂ) * u ^ n)) u := by
      simpa using (hasDerivAt_pow (n + 1) u).const_mul (c (n + 1))
    rw [h5.deriv, shiftD]
    push_cast
    ring
  rw [← h3]
  exact h2.hasDerivAt

lemma exists_shiftD_bound {A τ τ' : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) (hττ : τ < τ') :
    ∃ A', 0 ≤ A' ∧ ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ A * τ ^ n) → ∀ n, ‖shiftD c n‖ ≤ A' * τ' ^ n := by
  have hτ' : 0 < τ' := hτ.trans hττ
  set q := τ / τ' with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one hτ').2 hττ
  have hsum : Summable fun k : ℕ => (k : ℝ) * q ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rwa [Real.norm_of_nonneg hq0.le])
  refine ⟨A * τ' * ∑' k : ℕ, (k : ℝ) * q ^ k,
    mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity), fun c hc n => ?_⟩
  have h1 := hsum.le_tsum (n + 1) fun k _ => by positivity
  have h5 : q ^ (n + 1) * τ' ^ (n + 1) = τ ^ (n + 1) := by
    rw [← mul_pow, hq, div_mul_cancel₀ _ hτ'.ne']
  rw [shiftD, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast]
  calc _ ≤ ((n + 1 : ℕ) : ℝ) * (A * τ ^ (n + 1)) := mul_le_mul_of_nonneg_left (hc _) (by positivity)
    _ = A * τ' * (((n + 1 : ℕ) : ℝ) * q ^ (n + 1)) * τ' ^ n := by rw [← h5]; ring
    _ ≤ _ := by gcongr

lemma exists_rate {τ r : ℝ} (hr : 0 ≤ r) (h : τ * r < 1) : ∃ τ', τ < τ' ∧ τ' * r < 1 := by
  rcases hr.eq_or_lt with rfl | hr'
  · exact ⟨τ + 1, by linarith, by simp⟩
  · obtain ⟨s, h1, h2⟩ := exists_between ((lt_div_iff₀ hr').2 h)
    exact ⟨s, h1, (lt_div_iff₀ hr').1 h2⟩

lemma ev_expSeq {a : ℕ → ℂ} {C τ : ℝ} (h0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ C * τ ^ n) (hτ : 0 < τ)
    {u : ℂ} (hu : τ * ‖u‖ < 1) : ev (expSeq a) u = Complex.exp (ev a u) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
  obtain ⟨τ', hττ, hτu⟩ := exists_rate (norm_nonneg u) hu
  have hτ' : 0 < τ' := hτ.trans hττ
  obtain ⟨τ'', hττ', hτu'⟩ := exists_rate (norm_nonneg u) hτu
  have hτ'' : 0 < τ'' := hτ'.trans hττ'
  obtain ⟨A, hA, hE⟩ := exists_expSeq_bound hC hτ hττ
  obtain ⟨A', hA', hD⟩ := exists_shiftD_bound hC hτ hττ
  have hE' := hE a ha
  set U := ball (0 : ℂ) (1 / τ'') with hU
  have hmem : ∀ w ∈ U, τ' * ‖w‖ < 1 := fun w hw => by
    have : ‖w‖ < 1 / τ'' := mem_ball_zero_iff.1 hw
    rw [lt_div_iff₀ hτ''] at this
    nlinarith [norm_nonneg w]
  have hmem' : ∀ w ∈ U, τ * ‖w‖ < 1 := fun w hw => by
    nlinarith [norm_nonneg w, hmem w hw]
  have hd : ∀ w ∈ U, HasDerivAt (fun w => ev (expSeq a) w * Complex.exp (-ev a w)) 0 w := by
    intro w hw
    have h1 := hasDerivAt_ev hE' hτ' (hmem w hw)
    have h2 := hasDerivAt_ev ha hτ (hmem' w hw)
    have h3 := h1.mul h2.neg.cexp
    convert h3 using 1
    have h4 : shiftD (expSeq a) = conv (shiftD a) (expSeq a) := funext (shiftD_expSeq a)
    rw [h4, ev_conv (hD a ha) hE' hτ' (hmem w hw)]
    ring
  have hu' : u ∈ U := mem_ball_zero_iff.2 ((lt_div_iff₀' hτ'').2 hτu')
  have h0' : (0 : ℂ) ∈ U := mem_ball_self (by positivity)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hu' h0'
  simp only [ev_zero, h0, neg_zero, Complex.exp_zero, mul_one] at hconst
  have h5 : expSeq a 0 = 1 := by simp [expSeq]
  rw [h5, Complex.exp_neg] at hconst
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 hconst

/-- Uniqueness of the coefficients. -/
lemma ev_unique : ∀ (n : ℕ) {c d : ℕ → ℂ} {A τ : ℝ}, 0 < τ → (∀ n, ‖c n‖ ≤ A * τ ^ n) →
    (∀ n, ‖d n‖ ≤ A * τ ^ n) → ev c =ᶠ[𝓝 0] ev d → c n = d n := by
  intro n
  induction n with
  | zero =>
    intro c d A τ _ _ _ h
    simpa [ev_zero] using h.self_of_nhds
  | succ n ih =>
    intro c d A τ hτ hc hd h
    have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hc 0)
    obtain ⟨A', -, hD⟩ := exists_shiftD_bound hA hτ (by linarith : τ < 2 * τ)
    have hnear : ∀ᶠ w : ℂ in 𝓝 0, τ * ‖w‖ < 1 := by
      have : Tendsto (fun w : ℂ => τ * ‖w‖) (𝓝 0) (𝓝 (τ * ‖(0 : ℂ)‖)) := by
        exact (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.eventually_lt_const one_pos
    have h1 : ev (shiftD c) =ᶠ[𝓝 0] ev (shiftD d) := by
      filter_upwards [h.eventuallyEq_nhds, hnear] with w hw hτw
      rw [← (hasDerivAt_ev hc hτ hτw).deriv, ← (hasDerivAt_ev hd hτ hτw).deriv]
      exact hw.deriv_eq
    exact mul_left_cancel₀ (succ_ne n) (ih (by positivity : 0 < 2 * τ) (hD c hc) (hD d hd) h1)

/-- The coefficients of the logarithm of a function without zeros on a disc. -/
lemma norm_logSeq_le {f : ℕ → ℂ} {A τ s B : ℝ} (hf0 : f 0 = 1) (hf : ∀ n, ‖f n‖ ≤ A * τ ^ n)
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ * s < 1) (hne : ∀ u ∈ closedBall (0 : ℂ) s, ev f u ≠ 0)
    (hB : ∀ u ∈ closedBall (0 : ℂ) s, ‖ev (shiftD f) u / ev f u‖ ≤ B) (n : ℕ) :
    ‖logSeq f n‖ ≤ B * s * (1 / s) ^ n := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hf 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp [hs.le]))
  obtain ⟨τ', hττ, hτs'⟩ := exists_rate hs.le hτs
  have hτ' : 0 < τ' := hτ.trans hττ
  obtain ⟨A', hA', hD⟩ := exists_shiftD_bound hA hτ hττ
  have hDf := hD f hf
  have hlt : ∀ u ∈ closedBall (0 : ℂ) s, τ' * ‖u‖ < 1 := fun u hu =>
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) hτ'.le).trans_lt hτs'
  have hlt' : ∀ u ∈ closedBall (0 : ℂ) s, τ * ‖u‖ < 1 := fun u hu =>
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) hτ.le).trans_lt hτs
  set φ : ℂ → ℂ := fun u => ev (shiftD f) u / ev f u with hφ
  have hf' : ∀ n, ‖f n‖ ≤ (A + A') * τ' ^ n := fun n => (hf n).trans
    (mul_le_mul (by linarith) (pow_le_pow_left₀ hτ.le hττ.le _) (by positivity) (by positivity))
  have hDf' : ∀ n, ‖shiftD f n‖ ≤ (A + A') * τ' ^ n := fun n => (hDf n).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hφd : DifferentiableOn ℂ φ (closedBall 0 s) := fun u hu =>
    ((hasDerivAt_ev hDf' hτ' (hlt u hu)).differentiableAt.div
      (hasDerivAt_ev hf hτ (hlt' u hu)).differentiableAt (hne u hu)).differentiableWithinAt
  -- the Taylor coefficients of the logarithmic derivative
  have hps := hφd.hasFPowerSeriesOnBall (R := ⟨s, hs.le⟩) (c := 0) hs
  set p := cauchyPowerSeries φ 0 s with hp
  set c : ℕ → ℂ := fun n => p.coeff n with hc
  have hcb : ∀ n, ‖c n‖ ≤ B * (1 / s) ^ n := by
    intro n
    have h1 : ‖c n‖ ≤ ‖p n‖ := by
      have h2 := (p n).le_opNorm (1 : Fin n → ℂ)
      have h3 : ∏ i : Fin n, ‖(1 : Fin n → ℂ) i‖ = 1 := by simp
      rw [h3, mul_one] at h2
      exact h2
    refine h1.trans ((norm_cauchyPowerSeries_le φ 0 s n).trans ?_)
    rw [abs_of_pos hs, one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : ∫ θ : ℝ in 0..2 * Real.pi, ‖φ (circleMap 0 s θ)‖ ≤ B * |2 * Real.pi - 0| := by
      refine (Real.le_norm_self _).trans ?_
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_norm]
      exact hB _ (circleMap_mem_closedBall 0 hs.le θ)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h2
    rw [inv_mul_le_iff₀ Real.two_pi_pos]
    linarith
  have hsum : ∀ u ∈ ball (0 : ℂ) s, ev c u = φ u := by
    intro u hu
    have h1 := hps.hasSum (y := u) (by
      rw [mem_eball_zero_iff]
      have : ‖u‖ < s := mem_ball_zero_iff.1 hu
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg u)).2 this)
    rw [zero_add] at h1
    rw [← h1.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    rfl
  -- comparison of coefficients
  set σ := max τ' (1 / s) with hσ
  have hσ0 : 0 < σ := lt_max_of_lt_left hτ'
  have hcσ : ∀ n, ‖c n‖ ≤ B * σ ^ n := fun n => (hcb n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) hB0)
  have hfσ : ∀ n, ‖f n‖ ≤ (A + A') * σ ^ n := fun n => (hf' n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ'.le (le_max_left _ _) _) (by positivity))
  have hDσ : ∀ n, ‖shiftD f n‖ ≤ (A + A') * σ ^ n := fun n => (hDf' n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ'.le (le_max_left _ _) _) (by positivity))
  obtain ⟨C, hC, hconv⟩ := exists_conv_bound hB0 (by positivity : 0 ≤ A + A') hσ0
    (by linarith : σ < 2 * σ)
  have hcv := hconv c f hcσ fun n => (hfσ n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0.le (by linarith) _) (by positivity))
  have hcoef : ∀ n, shiftD f n = conv c f n := by
    intro n
    refine ev_unique n (A := A + A' + C) (by positivity : 0 < 2 * σ) (fun n => (hDσ n).trans ?_)
      (fun n => (hcv n).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) ?_
    · exact mul_le_mul (by linarith) (pow_le_pow_left₀ hσ0.le (by linarith) _) (by positivity)
        (by positivity)
    · have hball : ball (0 : ℂ) (min s (1 / σ)) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by positivity)
      filter_upwards [hball] with u hu
      have hu1 : ‖u‖ < s := (mem_ball_zero_iff.1 hu).trans_le (min_le_left _ _)
      have hu2 : σ * ‖u‖ < 1 := (lt_div_iff₀' hσ0).1
        ((mem_ball_zero_iff.1 hu).trans_le (min_le_right _ _))
      rw [ev_conv hcσ hfσ hσ0 hu2, hsum u (mem_ball_zero_iff.2 hu1), hφ]
      exact (div_mul_cancel₀ _ (hne u (mem_closedBall_zero_iff.2 hu1.le))).symm
  have hlog : ∀ n, shiftD (logSeq f) n = c n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 : shiftD f n = conv (shiftD (logSeq f)) f n := by
        conv_lhs => rw [← expSeq_logSeq hf0]
        rw [shiftD_expSeq, expSeq_logSeq hf0]
      have h2 := h1.symm.trans (hcoef n)
      rw [conv_eq_range, conv_eq_range, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.sub_self, hf0, mul_one, mul_one,
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.1 hk)]] at h2
      exact add_left_cancel h2
  rcases n with _ | n
  · simp only [logSeq, norm_zero]; positivity
  · have h1 := hcb n
    rw [← hlog n, shiftD, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast] at h1
    have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have h3 : B * s * (1 / s) ^ (n + 1) = B * (1 / s) ^ n := by
      rw [pow_succ]; field_simp
    rw [h3]
    nlinarith [norm_nonneg (logSeq f (n + 1))]

/-- The error of the partial sums. -/
lemma norm_ev_sub_sum_le {c : ℕ → ℂ} {A τ r : ℝ} (hc : ∀ n, ‖c n‖ ≤ A * τ ^ n) (hτ : 0 < τ)
    (hr : τ * r < 1) {u : ℂ} (hu : ‖u‖ ≤ r) (T : ℕ) :
    ‖ev c u - ∑ n ∈ range T, c n * u ^ n‖ ≤ A * (τ * r) ^ T * (1 - τ * r)⁻¹ := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hc 0)
  have hr0 : 0 ≤ r := (norm_nonneg u).trans hu
  have hsum := (summable_ev hc hτ ((mul_le_mul_of_nonneg_left hu hτ.le).trans_lt hr)).of_norm
  rw [ev, ← hsum.sum_add_tsum_nat_add T, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hr).mul_left _)
    fun n => ?_
  rw [norm_mul, norm_pow, mul_assoc A, ← pow_add, mul_pow, ← mul_assoc, add_comm T n]
  exact mul_le_mul (hc _) (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (by positivity)

lemma norm_ev_le {c : ℕ → ℂ} {A τ r : ℝ} (hc : ∀ n, ‖c n‖ ≤ A * τ ^ n) (hτ : 0 < τ)
    (hr : τ * r < 1) {u : ℂ} (hu : ‖u‖ ≤ r) : ‖ev c u‖ ≤ A * (1 - τ * r)⁻¹ := by
  simpa using norm_ev_sub_sum_le hc hτ hr hu 0

end VolterraValues
