import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Quantitative bounds for permutation group expanders

These are the scalar estimates used in the batching, Johnson action and rounding arguments.
-/

namespace PermExpanders

section Recurrence

/-- Level-batching recurrence (`README.md`): combining `a` block-reduction levels
with `2^a ≥ 2 * C` turns `T(n) ≤ C * B * n + C * T(m)` (for `m ≤ n / 2^a`) into
the linear bound `T(n) ≤ 2 * C * B * n`. -/
theorem level_recurrence_linear {C B : ℝ} {a : ℕ}
    (hC : 1 ≤ C) (hB : 0 ≤ B) (ha : 2 * C ≤ (2 : ℝ) ^ a)
    (T : ℕ → ℝ) (hT0 : T 0 ≤ 0)
    (hstep : ∀ n : ℕ, 0 < n →
      T n ≤ C * B * (n : ℝ) ∨
      ∃ m : ℕ, m < n ∧ (m : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ a ∧
        T n ≤ C * B * (n : ℝ) + C * T m) :
    ∀ n : ℕ, T n ≤ 2 * C * B * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hT0
    · rcases hstep n hn with hbase | ⟨m, hmn, hmdiv, hrec⟩
      · have hCBn : 0 ≤ C * B * (n : ℝ) := by positivity
        linarith
      · have hih : T m ≤ 2 * C * B * (m : ℝ) := ih m hmn
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
        have hC_nonneg : 0 ≤ C := by linarith
        have hCm : C * (m : ℝ) ≤ (n : ℝ) / 2 := by
          have h1 : C * (m : ℝ) ≤ C * ((n : ℝ) / (2 : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_left hmdiv hC_nonneg
          have h2 : C * ((n : ℝ) / (2 : ℝ) ^ a) ≤ (n : ℝ) / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
          exact h1.trans h2
        calc
          T n ≤ C * B * (n : ℝ) + C * T m := hrec
          _ ≤ C * B * (n : ℝ) + C * (2 * C * B * (m : ℝ)) := by gcongr
          _ = C * B * (n : ℝ) + 2 * C * B * (C * (m : ℝ)) := by ring
          _ ≤ C * B * (n : ℝ) + 2 * C * B * ((n : ℝ) / 2) := by gcongr
          _ = 2 * C * B * (n : ℝ) := by ring

end Recurrence

section DyadicAccounting

/-- Elementary inequality `j^2 ≤ 2^j` for all `j ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four : ∀ j : ℕ, 4 ≤ j → j ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    calc
      (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h1 _
      _ = 2 * n ^ 2 := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

/-- For any base `R ≥ 1`, `R^j` is bounded by a constant multiple of `2^(2^j)`. -/
theorem exp_le_const_mul_two_pow_two_pow (R : ℝ) (hR : 1 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : ℕ, R ^ j ≤ M * (2 : ℝ) ^ (2 ^ j) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.logb 2 R)
  have hRk : R ≤ (2 : ℝ) ^ k := by
    have h2 : R = (2 : ℝ) ^ (Real.logb 2 R) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    rw [h2, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk.le
  refine ⟨(2 : ℝ) ^ (k * (k + 4)), by positivity, fun j => ?_⟩
  have hlin : k * j ≤ k * (k + 4) + 2 ^ j := by
    by_cases hjk : j ≤ k + 4
    · exact (Nat.mul_le_mul_left k hjk).trans (Nat.le_add_right _ _)
    · push Not at hjk
      have hj4 : 4 ≤ j := by omega
      have hkj : k * j ≤ j ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right j (by omega)
      exact (hkj.trans (sq_le_two_pow_of_ge_four j hj4)).trans (Nat.le_add_left _ _)
  calc
    R ^ j ≤ ((2 : ℝ) ^ k) ^ j := pow_le_pow_left₀ (by linarith) hRk j
    _ = (2 : ℝ) ^ (k * j) := by rw [← pow_mul]
    _ ≤ (2 : ℝ) ^ (k * (k + 4) + 2 ^ j) := pow_le_pow_right₀ (by norm_num) hlin
    _ = (2 : ℝ) ^ (k * (k + 4)) * (2 : ℝ) ^ (2 ^ j) := by rw [pow_add]

/-- Dyadic block-size accounting (`primitive.md` §4): summing `b_j * C^(j+1) * 2^(K*j)`
over dyadic classes `2^j ≤ log₂ m < 2^(j+1)` is `O(n)`. -/
theorem dyadic_block_cost {C : ℝ} (hC : 1 ≤ C) (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (J : Finset ℕ) (b : ℕ → ℝ) (n : ℝ),
      (∀ j ∈ J, 0 ≤ b j) →
      (∑ j ∈ J, b j * (2 : ℝ) ^ (2 ^ j)) ≤ n →
      (∑ j ∈ J, b j * C ^ (j + 1) * (2 : ℝ) ^ (K * j)) ≤ M * n := by
  have hR : 1 ≤ C * (2 : ℝ) ^ K := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨M₀, hM₀, hbound⟩ := exp_le_const_mul_two_pow_two_pow (C * (2 : ℝ) ^ K) hR
  refine ⟨C * M₀, by positivity, fun J b n hb hsum => ?_⟩
  calc
    ∑ j ∈ J, b j * C ^ (j + 1) * (2 : ℝ) ^ (K * j)
        = ∑ j ∈ J, b j * (C * (C * (2 : ℝ) ^ K) ^ j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, ← pow_mul, pow_succ']
          ring
    _ ≤ ∑ j ∈ J, b j * (C * (M₀ * (2 : ℝ) ^ (2 ^ j))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := hbound j
          have hb0 := hb j hj
          have hC0 : 0 ≤ C := by linarith
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC0) hb0
    _ = (C * M₀) * ∑ j ∈ J, b j * (2 : ℝ) ^ (2 ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (C * M₀) * n := by gcongr

end DyadicAccounting

section PrimitiveAndJohnson

/-- Maróti threshold inequality (`primitive.md` §1): if `l ≥ t * log₂ r`, `l ≥ t * k`,
`t * log₂ t ≤ l^2`, and `64 * l^2 < t * r * log₂ r + t * log₂ t`, then `r > 63 * t * k`. -/
theorem maroti_r_gt_63tk {t k r : ℕ} {l logr logt : ℝ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hlogr : 0 < logr)
    (hl1 : (t : ℝ) * logr ≤ l) (hl2 : (t : ℝ) * (k : ℝ) ≤ l)
    (hlogt : (t : ℝ) * logt ≤ l ^ 2)
    (hord : 64 * l ^ 2 < (t : ℝ) * (r : ℝ) * logr + (t : ℝ) * logt) :
    63 * t * k < r := by
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_sq : (t : ℝ) ^ 2 * (k : ℝ) * logr ≤ l ^ 2 := by
    have h1 : 0 ≤ (t : ℝ) * logr := by positivity
    have h2 : 0 ≤ (t : ℝ) * (k : ℝ) := by positivity
    calc
      (t : ℝ) ^ 2 * (k : ℝ) * logr = ((t : ℝ) * (k : ℝ)) * ((t : ℝ) * logr) := by ring
      _ ≤ l * l := mul_le_mul hl2 hl1 h1 (h2.trans hl2)
      _ = l ^ 2 := (sq l).symm
  have h63 : 63 * l ^ 2 < (t : ℝ) * (r : ℝ) * logr := by linarith
  have h63' : 63 * ((t : ℝ) ^ 2 * (k : ℝ) * logr) < (t : ℝ) * (r : ℝ) * logr :=
    (mul_le_mul_of_nonneg_left hl_sq (by norm_num)).trans_lt h63
  have hfactor : (63 * (t : ℝ) * (k : ℝ)) * ((t : ℝ) * logr) < (r : ℝ) * ((t : ℝ) * logr) := by
    linarith
  have hpos : 0 < (t : ℝ) * logr := mul_pos ht0 hlogr
  have hreal : (63 * t * k : ℕ) < (r : ℝ) := by
    push_cast
    exact lt_of_mul_lt_mul_right hfactor hpos.le
  exact_mod_cast hreal

/-- Johnson valency separation, multi-coordinate case (`primitive.md` §2):
for `r > 63 * t * k` and `u = k * (r - k)`, changing ≥ 2 coordinates has valency `≥ u^2 > t * u`. -/
theorem johnson_valency_two_coords {r t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hr : 63 * t * k < r) :
    t * (k * (r - k)) < (k * (r - k)) ^ 2 := by
  have htk : k ≤ t * k := Nat.le_mul_of_pos_left _ ht
  rw [Nat.mul_assoc] at hr
  have hu_pos : 0 < k * (r - k) := Nat.mul_pos (by omega) (by omega)
  have ht_lt_u : t < k * (r - k) := by
    have h1 : 62 * t * k < r - k := by rw [Nat.mul_assoc]; omega
    have h2 : t ≤ 62 * t * k := by
      calc t = 1 * t * 1 := by ring
      _ ≤ 62 * t * k := Nat.mul_le_mul (Nat.mul_le_mul_right t (by omega)) hk
    have h3 : r - k ≤ k * (r - k) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [sq]
  exact Nat.mul_lt_mul_of_pos_right ht_lt_u hu_pos

/-- Johnson valency separation, distance `j ≥ 2` in one coordinate (`primitive.md` §2):
for `r > 63 * t * k` and `2 ≤ j ≤ k`, `C(k, j) * C(r - k, j) > t * k * (r - k)`. -/
theorem johnson_valency_dist_ge_two {r t k j : ℕ} (ht : 1 ≤ t) (hj2 : 2 ≤ j) (hjk : j ≤ k)
    (hr : 63 * t * k < r) :
    t * (k * (r - k)) < Nat.choose k j * Nat.choose (r - k) j := by
  have htk : k ≤ t * k := Nat.le_mul_of_pos_left _ ht
  rw [Nat.mul_assoc] at hr
  have hchoose_k : 1 ≤ Nat.choose k j := Nat.choose_pos hjk
  -- Since j ≤ k and 2 * k ≤ r - k, we have C(r - k, 2) ≤ C(r - k, j).
  have hle_half : j ≤ (r - k) / 2 := by omega
  have hchoose_rk : Nat.choose (r - k) 2 ≤ Nat.choose (r - k) j :=
    by
      clear hchoose_k hjk
      induction j, hj2 using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih =>
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hchoose2 : 2 * Nat.choose (r - k) 2 = (r - k) * (r - k - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (r - k) * (r - k - 1) := Nat.even_mul_pred_self (r - k) |>.two_dvd
    exact Nat.mul_div_cancel' hdiv
  have hbig : 2 * (t * k) < r - k - 1 := by omega
  have hmul : 2 * (t * (k * (r - k))) < 2 * Nat.choose (r - k) 2 := by
    rw [hchoose2]
    have h1 : 2 * (t * (k * (r - k))) = (r - k) * (2 * (t * k)) := by ring
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left hbig (by omega)
  have hlt2 : t * (k * (r - k)) < Nat.choose (r - k) 2 := by omega
  calc
    t * (k * (r - k)) < Nat.choose (r - k) 2 := hlt2
    _ ≤ Nat.choose (r - k) j := hchoose_rk
    _ = 1 * Nat.choose (r - k) j := (one_mul _).symm
    _ ≤ Nat.choose k j * Nat.choose (r - k) j := Nat.mul_le_mul_right _ hchoose_k

end PrimitiveAndJohnson

section AmplificationAndRoundingScalars

/-- Derandomized squaring scalar inequality (`tools.md` §1):
for `0 ≤ τ ≤ 1`, `0 ≤ x, y ≤ b ≤ 1`,
`x * y + τ * √(1 - x^2) * √(1 - y^2) ≤ τ + (1 - τ) * (x^2 + y^2) / 2 ≤ τ + (1 - τ) * b^2`. -/
theorem derand_sq_scalar {τ x y b : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hx0 : 0 ≤ x) (hx : x ≤ b) (hy0 : 0 ≤ y) (hy : y ≤ b) (hb1 : b ≤ 1) :
    x * y + τ * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ τ + (1 - τ) * b ^ 2 := by
  have hx1 : x ≤ 1 := hx.trans hb1
  have hy1 : y ≤ 1 := hy.trans hb1
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hxy : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ ((1 - x ^ 2) + (1 - y ^ 2)) / 2 := by
    have hdiff := sq_nonneg (Real.sqrt (1 - x ^ 2) - Real.sqrt (1 - y ^ 2))
    rw [sub_sq, Real.sq_sqrt h1x, Real.sq_sqrt h1y] at hdiff
    linarith
  have hmid : x * y + τ * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤
      τ + (1 - τ) * ((x ^ 2 + y ^ 2) / 2) := by
    have h2 : τ * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ≤
        τ * (((1 - x ^ 2) + (1 - y ^ 2)) / 2) :=
      mul_le_mul_of_nonneg_left hsq hτ0
    linarith
  have hbb : (x ^ 2 + y ^ 2) / 2 ≤ b ^ 2 := by nlinarith
  have h1τ : 0 ≤ 1 - τ := by linarith
  nlinarith

/-- Gap amplification per round (`tools.md` §1): for `τ = 1/10` and `1/2 < b ≤ 1`,
the gap `1 - b` grows by at least `27/20`. -/
theorem derand_gap_growth {b : ℝ} (hb_lo : (1 : ℝ) / 2 < b) (hb_hi : b ≤ 1) :
    (27 : ℝ) / 20 * (1 - b) ≤ 1 - ((1 : ℝ) / 10 + (1 - (1 : ℝ) / 10) * b ^ 2) := by
  have : 1 - ((1 : ℝ) / 10 + (1 - (1 : ℝ) / 10) * b ^ 2) = (9 / 10) * (1 + b) * (1 - b) := by
    ring
  rw [this]
  nlinarith

/-- Gabber–Galil numerical estimates (`tools.md` §1):
`(1 + 5√2 / 8) / 2 < 31 / 32` and `(31 / 32)^128 ≤ 1 / 10`. -/
theorem gabber_galil_lazy_lt : (1 + 5 * Real.sqrt 2 / 8) / 2 < 31 / 32 := by
  have hsqrt : Real.sqrt 2 < 15 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem gabber_galil_pow_128_le : ((31 : ℝ) / 32) ^ 128 ≤ 1 / 10 := by
  norm_num

/-- Scalar quadratic bound `exp u ≤ 1 + u + u^2` for `|u| ≤ 1` (`rounding.md` §1). -/
theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (n := 3) (by norm_num)
  -- `Real.exp_bound` gives |exp u - (1 + u + u^2/2)| ≤ |u|^3 * (4 / (3! * 3)) = (2/9) * |u|^3.
  have hsum : (∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ)) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have habs_le : |u| ^ 3 ≤ u ^ 2 := by
    calc
      |u| ^ 3 = |u| ^ 2 * |u| := by ring
      _ ≤ |u| ^ 2 * 1 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = u ^ 2 := by rw [mul_one, sq_abs]
  have hupper := (abs_le.mp h).2
  have hcoeff : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hcoeff] at hupper
  nlinarith

/-- Truncated matrix-exponential tail estimate (`rounding.md` §1):
for `q ≥ 1` and `j ≥ 6 * q`, `(e * q / j)^j ≤ 2^(-j)`. -/
theorem taylor_tail_bound {q j : ℕ} (hq : 1 ≤ q) (hj : 6 * q ≤ j) :
    (Real.exp 1 * (q : ℝ) / (j : ℝ)) ^ j ≤ ((1 : ℝ) / 2) ^ j := by
  refine pow_le_pow_left₀ (by positivity) ?_ j
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqj : 6 * (q : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  rw [div_le_div_iff₀ hj_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

end AmplificationAndRoundingScalars

end PermExpanders
