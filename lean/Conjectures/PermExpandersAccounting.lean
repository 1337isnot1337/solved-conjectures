import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative, Recurrence, and Combinatorial Bounds for Permutation Group Expanders

Elementary, unconditional Lean 4 formalizations of the quantitative lemmas in
`results/permutation-group-expanders/`:
- Level batching recurrences (`README.md`)
- Dyadic block-size accounting (`primitive.md`)
- Maróti threshold inequality `r > 63 * t * k` (`primitive.md`)
- Johnson-product orbital valency separation (`primitive.md`)
- Derandomized squaring scalar inequality and gap growth (`tools.md`)
- Gabber–Galil numerical power estimate `(1 + 5√2/8)/2 < 31/32` and `(31/32)^128 ≤ 1/10` (`tools.md`)
- Exponential quadratic upper bound `exp u ≤ 1 + u + u^2` on `[-1, 1]` and
  Taylor tail bound `(e * q / j)^j ≤ 2^(-j)` (`rounding.md`)
- Sharpness lower bound: `⌊n/2⌋` disjoint swaps in `Sym(n)` generate `(ℤ/2ℤ)^⌊n/2⌋`
  and require at least `⌊n/2⌋` generators (`README.md`).
-/

namespace PermExpanders

section Recurrence

/-- Level-batching recurrence (`README.md`, real version): combining `a` block-reduction levels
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

/-- Balanced level-grouping linear recurrence (`README.md`, natural-number version):
If `2^a ≥ 2 * C` and each `n ≥ 1` either satisfies `T(n) ≤ C * B * n` or recurses on
`1 ≤ n' ≤ n / 2^a` with `T(n) ≤ C * B * n + C * T(n')`, then `T(n) ≤ 2 * C * B * n`. -/
theorem balanced_level_recurrence {C B a : ℕ} (ha : 2 * C ≤ 2 ^ a)
    {T : ℕ → ℕ}
    (hstep : ∀ n : ℕ, 1 ≤ n →
      T n ≤ C * B * n ∨
      ∃ n' : ℕ, 1 ≤ n' ∧ n' < n ∧ n' ≤ n / 2 ^ a ∧ T n ≤ C * B * n + C * T n') :
    ∀ n : ℕ, 1 ≤ n → T n ≤ 2 * C * B * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases hstep n hn with hbase | ⟨n', hn'1, hlt, hdiv, hrec⟩
    · calc
        T n ≤ C * B * n := hbase
        _ ≤ 2 * C * B * n := by nlinarith
    · have hih : T n' ≤ 2 * C * B * n' := ih n' hlt hn'1
      have hmul_div : 2 * C * n' ≤ n := by
        calc
          2 * C * n' ≤ 2 ^ a * n' := Nat.mul_le_mul_right n' ha
          _ ≤ 2 ^ a * (n / 2 ^ a) := Nat.mul_le_mul_left _ hdiv
          _ ≤ n := Nat.mul_div_le n (2 ^ a)
      calc
        T n ≤ C * B * n + C * T n' := hrec
        _ ≤ C * B * n + C * (2 * C * B * n') :=
            Nat.add_le_add_left (Nat.mul_le_mul_left C hih) _
        _ = C * B * n + C * B * (2 * C * n') := by ring
        _ ≤ C * B * n + C * B * n :=
            Nat.add_le_add_left (Nat.mul_le_mul_left (C * B) hmul_div) _
        _ = 2 * C * B * n := by ring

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

/-- Natural-number version: for any integer base `R ≥ 1`, `R^j ≤ M * 2^(2^j)` for all `j`. -/
theorem nat_pow_le_const_mul_two_pow_two_pow (R : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ j : ℕ, R ^ j ≤ M * 2 ^ (2 ^ j) := by
  let k := Nat.log 2 R + 1
  have hRk : R ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R).le
  refine ⟨2 ^ (k * (k + 4)), Nat.one_le_pow _ _ (by norm_num), fun j => ?_⟩
  have hlin : k * j ≤ k * (k + 4) + 2 ^ j := by
    by_cases hjk : j ≤ k + 4
    · exact (Nat.mul_le_mul_left k hjk).trans (Nat.le_add_right _ _)
    · have hj4 : 4 ≤ j := by omega
      have hkj : k * j ≤ j ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right j (by omega)
      exact (hkj.trans (sq_le_two_pow_of_ge_four j hj4)).trans (Nat.le_add_left _ _)
  calc
    R ^ j ≤ (2 ^ k) ^ j := Nat.pow_le_pow_left hRk j
    _ = 2 ^ (k * j) := by rw [← pow_mul]
    _ ≤ 2 ^ (k * (k + 4) + 2 ^ j) := Nat.pow_le_pow_right (by norm_num) hlin
    _ = 2 ^ (k * (k + 4)) * 2 ^ (2 ^ j) := by rw [pow_add]

/-- For any real base `R ≥ 1`, `R^j` is bounded by a constant multiple of `2^(2^j)`. -/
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
    · have hj4 : 4 ≤ j := by omega
      have hkj : k * j ≤ j ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right j (by omega)
      exact (hkj.trans (sq_le_two_pow_of_ge_four j hj4)).trans (Nat.le_add_left _ _)
  calc
    R ^ j ≤ ((2 : ℝ) ^ k) ^ j := pow_le_pow_left₀ (by linarith) hRk j
    _ = (2 : ℝ) ^ (k * j) := by rw [← pow_mul]
    _ ≤ (2 : ℝ) ^ (k * (k + 4) + 2 ^ j) := pow_le_pow_right₀ (by norm_num) hlin
    _ = (2 : ℝ) ^ (k * (k + 4)) * (2 : ℝ) ^ (2 ^ j) := by rw [pow_add]

/-- Dyadic block-size accounting (`primitive.md` §4, real version): summing
`b_j * C^(j+1) * 2^(K*j)` over dyadic classes `2^j ≤ log₂ m < 2^(j+1)` is `O(n)`. -/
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

/-- Dyadic block-size accounting (`primitive.md` §4, natural-number version). -/
theorem dyadic_block_cost_nat (C K : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (J : Finset ℕ) (b : ℕ → ℕ) (n : ℕ),
      (∑ j ∈ J, b j * 2 ^ (2 ^ j)) ≤ n →
      (∑ j ∈ J, b j * C ^ (j + 1) * 2 ^ (K * j)) ≤ M * n := by
  obtain ⟨M₀, hM₀, hbound⟩ := nat_pow_le_const_mul_two_pow_two_pow (C * 2 ^ K)
  refine ⟨max 1 (C * M₀), le_max_left _ _, fun J b n hsum => ?_⟩
  have hstep : ∑ j ∈ J, b j * C ^ (j + 1) * 2 ^ (K * j) ≤
      (C * M₀) * ∑ j ∈ J, b j * 2 ^ (2 ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hbound j
    have hrew : b j * C ^ (j + 1) * 2 ^ (K * j) = b j * (C * (C * 2 ^ K) ^ j) := by
      rw [mul_pow, ← pow_mul, pow_succ']
      ring
    rw [hrew]
    calc
      b j * (C * (C * 2 ^ K) ^ j)
          ≤ b j * (C * (M₀ * 2 ^ (2 ^ j))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = C * M₀ * (b j * 2 ^ (2 ^ j)) := by ring
  exact hstep.trans (Nat.mul_le_mul (le_max_right _ _) hsum)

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
  have hreal : ((63 * t * k : ℕ) : ℝ) < (r : ℝ) := by
    push_cast
    exact lt_of_mul_lt_mul_right hfactor hpos.le
  exact_mod_cast hreal

/-- Elementary monotonicity of binomial coefficients up to the midpoint `n / 2`. -/
theorem choose_le_choose_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hstep : Nat.choose n m ≤ Nat.choose n (m + 1) := by
      have hmul := Nat.choose_succ_right_eq n m
      have hle : m + 1 ≤ n - m := by omega
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have h1 : Nat.choose n m * (m + 1) ≤ Nat.choose n m * (n - m) :=
        Nat.mul_le_mul_left _ hle
      rw [← hmul] at h1
      nlinarith
    exact (ih (by omega)).trans hstep

/-- Johnson valency separation, multi-coordinate case (`primitive.md` §2):
for `r > 63 * t * k` and `u = k * (r - k)`, changing ≥ 2 coordinates has valency `≥ u^2 > t * u`. -/
theorem johnson_valency_two_coords {r t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hr : 63 * t * k < r) :
    t * (k * (r - k)) < (k * (r - k)) ^ 2 := by
  have hk_lt_r : k < r := by nlinarith
  have hu_pos : 0 < k * (r - k) := Nat.mul_pos (by omega) (by omega)
  have ht_lt_u : t < k * (r - k) := by
    have h1 : 62 * t * k < r - k := by
      have htk : k ≤ t * k := Nat.le_mul_of_pos_left k (by omega)
      have : 62 * t * k + k < r := by nlinarith
      omega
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
  have htk : k ≤ t * k := Nat.le_mul_of_pos_left k (by omega)
  have hchoose_k : 1 ≤ Nat.choose k j := Nat.choose_pos hjk
  have hle_half : j ≤ (r - k) / 2 := by
    have h1 : 3 * k < r := by nlinarith
    omega
  have hchoose_rk : Nat.choose (r - k) 2 ≤ Nat.choose (r - k) j :=
    choose_le_choose_of_le_half hj2 hle_half
  have hchoose2 : 2 * Nat.choose (r - k) 2 = (r - k) * (r - k - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (r - k) * (r - k - 1) := (Nat.even_mul_pred_self (r - k)).two_dvd
    exact Nat.mul_div_cancel' hdiv
  have hbig : 2 * (t * k) < r - k - 1 := by
    have : 2 * (t * k) + k + 1 < r := by nlinarith
    omega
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

/-- Elementary product bound `t * r ≤ C(r, k)^t` used in `primitive.md` §3
when `1 ≤ t`, `1 ≤ k`, `2 * k ≤ r`, and `r ≥ 2`. -/
theorem mul_le_choose_pow {r t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ r) :
    t * r ≤ (Nat.choose r k) ^ t := by
  have hr_le : r ≤ Nat.choose r k := by
    have h1 : Nat.choose r 1 ≤ Nat.choose r k :=
      choose_le_choose_of_le_half hk (by omega)
    simpa using h1
  have hr2 : 2 ≤ r := by omega
  have htr : t * r ≤ r ^ t := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hrm : r ≤ r ^ m := by
        calc
          r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ m := Nat.pow_le_pow_right (by omega) hm
      calc
        (m + 1) * r = m * r + r := by ring
        _ ≤ r ^ m + r ^ m := Nat.add_le_add ih hrm
        _ = 2 * r ^ m := by ring
        _ ≤ r * r ^ m := Nat.mul_le_mul_right _ hr2
        _ = r ^ (m + 1) := by rw [pow_succ']
  exact htr.trans (Nat.pow_le_pow_left hr_le t)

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
  have h3le : |u| ^ 3 * (2 / 9) ≤ u ^ 2 * (2 / 9) := by linarith
  nlinarith [sq_nonneg u]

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

section SharpnessLowerBound

/-- Elementary abelian 2-group `(ℤ/2ℤ)^k` requires at least `k` generators (`README.md`). -/
theorem elementary_abelian_min_generators {k : ℕ} (S : Finset (Fin k → ZMod 2))
    (hgen : AddSubgroup.closure (S : Set (Fin k → ZMod 2)) = ⊤) :
    k ≤ S.card := by
  classical
  let φ : Finset S → (Fin k → ZMod 2) := fun A => ∑ s ∈ A, (s : Fin k → ZMod 2)
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S : Set (Fin k → ZMod 2)) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction
      (p := fun y _ => ∃ A : Finset S, φ A = y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact ⟨{⟨y, hy⟩}, by simp [φ]⟩
    · exact ⟨∅, by simp [φ]⟩
    · rintro y z _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
      refine ⟨symmDiff A B, ?_⟩
      have hchar : ∀ v : Fin k → ZMod 2, v + v = 0 := fun v => by
        ext i; exact CharTwo.add_self_eq_zero (v i)
      have hsd : φ A + φ B = φ (symmDiff A B) := by
        have h1 : φ A = φ (A \ B) + φ (A ∩ B) := by
          simp only [φ]
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
        have h2 : φ B = φ (B \ A) + φ (A ∩ B) := by
          simp only [φ]
          rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
            Finset.sdiff_union_inter]
        have hdisj : Disjoint (A \ B) (B \ A) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
        have h3 : φ (symmDiff A B) = φ (A \ B) + φ (B \ A) := by
          simp only [φ, symmDiff_def, Finset.sup_eq_union]
          exact Finset.sum_union hdisj
        rw [h1, h2, h3]
        calc
          φ (A \ B) + φ (A ∩ B) + (φ (B \ A) + φ (A ∩ B))
              = φ (A \ B) + φ (B \ A) + (φ (A ∩ B) + φ (A ∩ B)) := by abel
          _ = φ (A \ B) + φ (B \ A) := by rw [hchar, add_zero]
      exact hsd.symm
    · rintro y _ ⟨A, rfl⟩
      refine ⟨A, ?_⟩
      ext i
      exact (CharTwo.neg_eq _).symm
  have hcard := Fintype.card_le_of_surjective φ hsurj
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_finset, Fintype.card_coe] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- Sharpness realization inside `Sym(n)` (`README.md`): for every `n`, the `⌊n/2⌋`
disjoint swaps `(2i, 2i+1)` generate a subgroup `G ≤ Equiv.Perm (Fin n)` such that every
generating set `S : Finset G` satisfies `n / 2 ≤ S.card`. -/
theorem sym_disjoint_swaps_min_generators (n : ℕ) :
    ∃ G : Subgroup (Equiv.Perm (Fin n)),
      ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → n / 2 ≤ S.card := by
  classical
  let k := n / 2
  let swapStep (v : Fin k → ZMod 2) (x : Fin n) : Fin n :=
    if h : x.1 / 2 < k then
      if v ⟨x.1 / 2, h⟩ = 1 then
        if h0 : x.1 % 2 = 0 then ⟨x.1 + 1, by omega⟩ else ⟨x.1 - 1, by omega⟩
      else x
    else x
  have hswap_div : ∀ v x, (swapStep v x).1 / 2 = x.1 / 2 := by
    intro v x
    unfold swapStep
    split_ifs <;> dsimp <;> omega
  have hswap_invol : ∀ v x, swapStep v (swapStep v x) = x := by
    intro v x
    have hdiv := hswap_div v x
    by_cases h1 : x.1 / 2 < k
    · have h1' : (swapStep v x).1 / 2 < k := hdiv.symm ▸ h1
      by_cases hv : v ⟨x.1 / 2, h1⟩ = 1
      · have hv' : v ⟨(swapStep v x).1 / 2, h1'⟩ = 1 := by
          convert hv using 2; exact Fin.ext hdiv
        by_cases h0 : x.1 % 2 = 0
        · have hy_eq : swapStep v x = ⟨x.1 + 1, by omega⟩ := by
            ext; simp [swapStep, h1, hv, h0]
          rw [hy_eq]
          have hdiv1 : (x.1 + 1) / 2 = x.1 / 2 := by omega
          have h1'' : (x.1 + 1) / 2 < k := hdiv1.symm ▸ h1
          have hv'' : v ⟨(x.1 + 1) / 2, h1''⟩ = 1 := by
            convert hv using 2; exact Fin.ext hdiv1
          have h0'' : (x.1 + 1) % 2 ≠ 0 := by omega
          ext; simp [swapStep, h1'', hv'', h0'']
        · have hy_eq : swapStep v x = ⟨x.1 - 1, by omega⟩ := by
            ext; simp [swapStep, h1, hv, h0]
          rw [hy_eq]
          have hdiv1 : (x.1 - 1) / 2 = x.1 / 2 := by omega
          have h1'' : (x.1 - 1) / 2 < k := hdiv1.symm ▸ h1
          have hv'' : v ⟨(x.1 - 1) / 2, h1''⟩ = 1 := by
            convert hv using 2; exact Fin.ext hdiv1
          have h0'' : (x.1 - 1) % 2 = 0 := by omega
          ext; simp [swapStep, h1'', hv'', h0'']; omega
      · have hy : swapStep v x = x := by simp [swapStep, h1, hv]
        rw [hy, hy]
    · have hy : swapStep v x = x := by simp [swapStep, h1]
      rw [hy, hy]
  let embedFun : (Fin k → ZMod 2) → Equiv.Perm (Fin n) := fun v =>
    { toFun := swapStep v
      invFun := swapStep v
      left_inv := hswap_invol v
      right_inv := hswap_invol v }
  have hembed_mul : ∀ v w : Fin k → ZMod 2, embedFun (v + w) = embedFun v * embedFun w := by
    intro v w
    ext x
    change (swapStep (v + w) x).1 = (swapStep v (swapStep w x)).1
    by_cases hx : x.1 / 2 < k
    · have hx' : (swapStep w x).1 / 2 < k := (hswap_div w x).symm ▸ hx
      have hzw : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hzw (v ⟨x.1 / 2, hx⟩) with hv | hv <;>
        rcases hzw (w ⟨x.1 / 2, hx⟩) with hw | hw
      · have hw0 : swapStep w x = x := by simp [swapStep, hx, hw]
        simp [hw0, swapStep, hx, hv, hw]
      · have hv' : v ⟨(swapStep w x).1 / 2, hx'⟩ = 0 := by
          convert hv using 2; exact Fin.ext (hswap_div w x)
        have hsum : (v + w) ⟨x.1 / 2, hx⟩ = 1 := by simp [hv, hw]
        have hstep : swapStep v (swapStep w x) = swapStep w x := by simp [swapStep, hx', hv']
        rw [hstep]
        by_cases h0 : x.1 % 2 = 0 <;> simp [swapStep, hx, hsum, hw, h0]
      · have hw0 : swapStep w x = x := by simp [swapStep, hx, hw]
        have hsum : (v + w) ⟨x.1 / 2, hx⟩ = 1 := by simp [hv, hw]
        rw [hw0]
        by_cases h0 : x.1 % 2 = 0 <;> simp [swapStep, hx, hsum, hv, h0]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hsum : (v + w) ⟨x.1 / 2, hx⟩ = 0 := by simp [hv, hw, h11]
        have heq : swapStep v (swapStep w x) = swapStep w (swapStep w x) := by
          have hv' : v ⟨(swapStep w x).1 / 2, hx'⟩ = 1 := by
            convert hv using 2; exact Fin.ext (hswap_div w x)
          have hw' : w ⟨(swapStep w x).1 / 2, hx'⟩ = 1 := by
            convert hw using 2; exact Fin.ext (hswap_div w x)
          by_cases h0 : (swapStep w x).1 % 2 = 0 <;> simp [swapStep, hx', hv', hw', h0]
        rw [heq, hswap_invol w x]
        simp [swapStep, hx, hsum]
    · have hw0 : swapStep w x = x := by simp [swapStep, hx]
      simp [hw0, swapStep, hx]
  have hembed_zero : embedFun 0 = 1 := by
    ext x
    change (swapStep 0 x).1 = x.1
    by_cases hx : x.1 / 2 < k <;> simp [swapStep, hx]
  have hembed_inj : Function.Injective embedFun := by
    intro v w hvw
    ext i
    have hxlt : 2 * i.1 < n := by omega
    have hpt := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨2 * i.1, hxlt⟩).1) hvw
    change (swapStep v ⟨2 * i.1, hxlt⟩).1 = (swapStep w ⟨2 * i.1, hxlt⟩).1 at hpt
    have hdiv : (2 * i.1) / 2 = i.1 := by omega
    have hmod : (2 * i.1) % 2 = 0 := by omega
    have hzw : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hzw (v i) with hv | hv <;> rcases hzw (w i) with hw | hw
    · rw [hv, hw]
    · simp [swapStep, hdiv, hmod, i.isLt, hv, hw] at hpt
    · simp [swapStep, hdiv, hmod, i.isLt, hv, hw] at hpt
    · rw [hv, hw]
  let φ : Multiplicative (Fin k → ZMod 2) →* Equiv.Perm (Fin n) :=
    { toFun := fun v => embedFun (Multiplicative.toAdd v)
      map_one' := hembed_zero
      map_mul' := fun v w => hembed_mul _ _ }
  refine ⟨φ.range, fun S hgen => ?_⟩
  let e : Multiplicative (Fin k → ZMod 2) ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => Multiplicative.toAdd.injective (hembed_inj (congrArg Subtype.val h)),
       φ.rangeRestrict_surjective⟩
  let S_add : Finset (Fin k → ZMod 2) := S.image (fun g => Multiplicative.toAdd (e.symm g))
  have hgen_add : AddSubgroup.closure (S_add : Set (Fin k → ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : e (Multiplicative.ofAdd x) ∈ Subgroup.closure (S : Set φ.range) := by
      rw [hgen]; trivial
    have hmap :
        Subgroup.closure (S : Set φ.range) ≤
          (AddSubgroup.closure (S_add : Set (Fin k → ZMod 2))).toSubgroup.comap
            (e.symm.toMonoidHom) := by
      rw [Subgroup.closure_le]
      intro g hg
      exact AddSubgroup.subset_closure (Finset.mem_image_of_mem _ hg)
    have := hmap hx_mem
    simpa [MulEquiv.symm_apply_apply] using this
  have hlb := elementary_abelian_min_generators S_add hgen_add
  exact hlb.trans Finset.card_image_le

end SharpnessLowerBound

end PermExpanders
