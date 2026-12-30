import Conjectures.FaithfulUniversalGraphs.Matrices
import Conjectures.FaithfulUniversalGraphs.Minors
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The parameters

With `κ = ⌈3 t / log t⌉`, `q = t - κ`, `a = ⌈3 log t⌉` and `β = ⌊q / (4 κ)⌋` all inequalities that the proof of
the lower bound uses hold for large `t`.
-/

namespace FaithfulUniversalGraphs

open Filter

/-- The inequality at the end of Section 5 of the written proof. -/
def Low (κ q a : ℕ) : Prop :=
  2 ^ 17 * (2 + 2 * q * Real.logb 2 (q + 1) + 2 * (κ + a) * q) ≤ (q : ℝ) ^ 2

/-- The growth conditions for `L = log t`. -/
lemma eventually_growth : ∀ᶠ L : ℝ in atTop, 2 ^ 24 ≤ L ∧ 2 ^ 30 * L ^ 3 ≤ 2 ^ L ∧
    L ^ 3 ≤ (2 ^ (L / 3)) ^ 2 := by
  have h1 : ∀ᶠ L : ℝ in atTop, 2 ^ 30 * L ^ 3 ≤ 2 ^ L := by
    have h := (isLittleO_pow_exp_pos_mul_atTop (k := 3) (Real.log_pos one_lt_two)).bound
      (by norm_num : (0 : ℝ) < 1 / 2 ^ 30)
    filter_upwards [h, eventually_ge_atTop 0] with L h h0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.rpow_def_of_pos (by norm_num)] at h
    linarith
  have h2 : ∀ᶠ L : ℝ in atTop, L ^ 3 ≤ (2 ^ (L / 3)) ^ 2 := by
    have h := (isLittleO_pow_exp_pos_mul_atTop (k := 3)
      (by have := Real.log_pos one_lt_two; positivity : 0 < Real.log 2 * (2 / 3))).bound one_pos
    filter_upwards [h, eventually_ge_atTop 0] with L h h0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at h
    refine h.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1
    push_cast; ring
  filter_upwards [eventually_ge_atTop (2 ^ 24), h1, h2] with L a b c using ⟨a, b, c⟩

lemma eventually_sparse : ∀ᶠ q : ℕ in atTop, 16 * q * (2 ^ ((2 * q : ℝ) / 5) * (3 / 4 : ℝ) ^ q) ≤ 1 := by
  have hθ : (2 : ℝ) ^ (2 / 5 : ℝ) * (3 / 4) < 1 := by
    have h1 : ((2 : ℝ) ^ (2 / 5 : ℝ) * (3 / 4)) ^ 5 < 1 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 zero_le_one (by rwa [one_pow])
  have h := (tendsto_self_mul_const_pow_of_lt_one (by positivity) hθ).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 16)
  filter_upwards [h] with q h
  have h1 : ((2 : ℝ) ^ (2 / 5 : ℝ) * (3 / 4)) ^ q = 2 ^ ((2 * q : ℝ) / 5) * (3 / 4 : ℝ) ^ q := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [h1] at h
  linarith

/-- The estimate for the union bound over all witnesses of a complete minor. -/
lemma minor_bound {κ q : ℕ} {t L s : ℝ} (hL0 : 0 < L) (hs : s = 2 ^ (L / 3)) (hs3 : s ^ 3 = t)
    (hL2 : L ^ 3 ≤ s ^ 2) (hpow : (2 : ℝ) ^ L = t) (hκ0 : (0 : ℝ) < κ) (hq : (q : ℝ) ≤ t)
    (hκ1 : 3 * t ≤ κ * L) (hκt : (κ : ℝ) + 1 ≤ t) (htR : 1 ≤ t) (hL : 4 ≤ L) :
    16 * (2 ^ q * (κ + 1 : ℝ) ^ q) * Real.exp (-(κ ^ 2 * 2 ^ (-(q / κ : ℝ)))) ≤ 1 := by
  have hs0 : 0 < s := hs ▸ by positivity
  have h1 : (q / κ : ℝ) ≤ L / 3 := by
    rw [div_le_div_iff₀ hκ0 (by norm_num)]; linarith
  have h2 : s⁻¹ ≤ (2 : ℝ) ^ (-(q / κ : ℝ)) := by
    rw [hs, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : 3 * t * L ≤ (κ : ℝ) ^ 2 * 2 ^ (-(q / κ : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [← div_eq_mul_inv, le_div_iff₀ hs0]
    have h4 : 9 * (t : ℝ) ^ 2 ≤ κ ^ 2 * L ^ 2 := by
      calc 9 * (t : ℝ) ^ 2 = (3 * t) ^ 2 := by ring
        _ ≤ (κ * L) ^ 2 := pow_le_pow_left₀ (by positivity) hκ1 2
        _ = _ := by ring
    have h5 : 3 * t * L * s * L ^ 2 ≤ 9 * (t : ℝ) ^ 2 := by
      have h6 : L ^ 3 * s ≤ t := by
        calc L ^ 3 * s ≤ s ^ 2 * s := mul_le_mul_of_nonneg_right hL2 hs0.le
          _ = t := by rw [← hs3]; ring
      calc 3 * t * L * s * L ^ 2 = 3 * t * (L ^ 3 * s) := by ring
        _ ≤ 3 * t * t := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ ≤ _ := by nlinarith
    exact le_of_mul_le_mul_right (h5.trans h4) (by positivity)
  have h4 : 16 * (2 ^ q * (κ + 1 : ℝ) ^ q) ≤ Real.exp (3 * t * L) := by
    have h5 : (κ + 1 : ℝ) ≤ 2 ^ L := by rw [hpow]; exact hκt
    calc 16 * (2 ^ q * (κ + 1 : ℝ) ^ q) ≤ 2 ^ (4 : ℝ) * (2 ^ (q : ℝ) * (2 ^ L) ^ q) := by
          have h6 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
          rw [h6, Real.rpow_natCast]
          gcongr
      _ = 2 ^ (4 + (q + L * q)) := by
          rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
      _ ≤ 2 ^ (3 * t * L) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h6 : (q : ℝ) * L ≤ t * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
          have h7 : (t : ℝ) ≤ t * L := by nlinarith
          have h8 : 4 ≤ (t : ℝ) * L := by nlinarith
          linarith
      _ = Real.exp (Real.log 2 * (3 * t * L)) := Real.rpow_def_of_pos (by norm_num) _
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h6 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ)); linarith
          exact mul_le_of_le_one_left (by positivity) h6
  calc _ ≤ Real.exp (3 * t * L) * Real.exp (-(κ ^ 2 * 2 ^ (-(q / κ : ℝ)))) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp (3 * t * L - κ ^ 2 * 2 ^ (-(q / κ : ℝ))) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- **The parameters.** For large `t` there are parameters with all required properties. -/
theorem exists_params : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ κ q a β : ℕ, Params t κ q a β ∧ RandParams κ q a ∧ Low κ q a ∧
    t ≤ 2 * q := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 eventually_sparse
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 t) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlog.eventually eventually_growth)
  refine ⟨max t₁ (max 1 (2 * Q)), fun t ht => ?_⟩
  obtain ⟨hL, hL3, hL2⟩ := ht₁ t ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htQ : 2 * Q ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht0 : (0 : ℝ) < t := by linarith
  have hpow : (2 : ℝ) ^ Real.logb 2 t = t := Real.rpow_logb (by norm_num) (by norm_num) ht0
  rw [hpow] at hL3
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.logb 2 (t : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at hL hL3 hL2 hpow
  have hL0 : 0 < L := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 ^ (L / 3) := ⟨_, rfl⟩
  rw [← hs] at hL2
  have hs0 : 0 < s := hs ▸ by positivity
  have hs3 : s ^ 3 = t := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← hpow]
    congr 1; push_cast; ring
  -- `κ` and `a`
  let κ := ⌈3 * (t : ℝ) / L⌉₊
  let a := ⌈3 * L⌉₊
  have hκ1 : 3 * (t : ℝ) / L ≤ κ := Nat.le_ceil _
  have hκ2 : (κ : ℝ) < 3 * t / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have ha1 : 3 * L ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < 3 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  clear_value κ a
  have hκ1' : 3 * (t : ℝ) ≤ κ * L := (div_le_iff₀ hL0).1 hκ1
  have hκ2' : (κ : ℝ) * L < 3 * t + L := by
    have := mul_lt_mul_of_pos_right hκ2 hL0
    rwa [add_mul, div_mul_cancel₀ _ hL0.ne', one_mul] at this
  have hLL : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
  have hLL2 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
  have hLt : 2 ^ 30 * L ≤ t := by linarith
  have hLt2 : 2 ^ 30 * L ^ 2 ≤ t := by linarith
  have hκ0 : (0 : ℝ) < κ := lt_of_lt_of_le (by positivity) hκ1
  have hκ4 : (κ : ℝ) * L ≤ 4 * t := by linarith
  have h21 : 2 ^ 21 * (κ : ℝ) ≤ t := by nlinarith
  have h21' : 21 * κ ≤ t := by
    have : 21 * (κ : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hκ1n : 1 ≤ κ := by exact_mod_cast hκ0
  obtain ⟨q, hq⟩ : ∃ q, q + κ = t := ⟨t - κ, by omega⟩
  have hqR : (q : ℝ) + κ = t := by exact_mod_cast hq
  have hq0 : 0 < q := by omega
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqt : (t : ℝ) ≤ 2 * q := by linarith
  have haκ : (a : ℝ) ≤ κ := by
    have h1 : (a : ℝ) ≤ 4 * L := by linarith
    have h2 : 4 * L * L ≤ κ * L := by nlinarith
    exact h1.trans (le_of_mul_le_mul_right h2 hL0)
  have hq1t : (q : ℝ) + 1 ≤ t := by
    have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1n
    linarith
  refine ⟨κ, q, a, q / (4 * κ), ⟨hq, ?_, by exact_mod_cast haκ, by omega, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    by omega⟩
  · have : (1 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  · rw [← mul_assoc]; exact Nat.mul_div_le _ _
  · -- `8 κ ≤ 2 ^ (13 β)`
    obtain ⟨b, hb⟩ : ∃ b, b = q / (4 * κ) := ⟨_, rfl⟩
    rw [← hb]
    have h1 : q < 4 * κ * (b + 1) := by
      rw [hb]; exact Nat.lt_mul_div_succ _ (by omega)
    have h1R : (q : ℝ) < 4 * κ * (b + 1) := by exact_mod_cast h1
    have h2 : L ≤ 13 * b := by
      by_contra! hlt
      have h3 : (t : ℝ) < κ * (4 * b + 5) := by linarith
      have h4 : (t : ℝ) * L < (3 * t + L) * (4 * b + 5) := by
        calc (t : ℝ) * L < κ * (4 * b + 5) * L := mul_lt_mul_of_pos_right h3 hL0
          _ = κ * L * (4 * b + 5) := by ring
          _ < _ := mul_lt_mul_of_pos_right hκ2' (by positivity)
      have h5 : (4 * b + 5 : ℝ) ≤ 4 / 13 * L + 5 := by linarith
      have h6 : (t : ℝ) * L < (3 * t + L) * (4 / 13 * L + 5) :=
        h4.trans_le (mul_le_mul_of_nonneg_left h5 (by positivity))
      nlinarith
    have h3 : 8 * (κ : ℝ) ≤ 2 ^ (13 * b) := by
      calc 8 * (κ : ℝ) ≤ t := by linarith
        _ = 2 ^ L := hpow.symm
        _ ≤ 2 ^ ((13 * b : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h2)
        _ = _ := Real.rpow_natCast _ _
    exact_mod_cast h3
  · -- the union bound for complete minors
    exact minor_bound hL0 hs hs3 hL2 hpow hκ0 (by linarith) hκ1' (by linarith) htR (by linarith)
  · -- the union bound for zero submatrices
    have h1 : (q : ℝ) ≤ 2 ^ L := by rw [hpow]; linarith
    calc 8 * (q : ℝ) ^ (2 * a) ≤ 2 ^ (3 : ℝ) * (2 ^ L) ^ (2 * a) := by
          have h6 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
          rw [h6]; gcongr
      _ = 2 ^ (3 + L * (2 * a : ℕ)) := by
          rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ 2 ^ ((a ^ 2 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith
      _ = _ := Real.rpow_natCast _ _
  · exact hQ q (by omega)
  · -- the last inequality
    unfold Low
    have h1 : Real.logb 2 (q + 1) ≤ L := by
      rw [hLdef]
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hq1t
    have h2 : 2 ^ 17 * (2 + 2 * L + 2 * (κ + a)) ≤ (q : ℝ) := by nlinarith
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    calc 2 ^ 17 * (2 + 2 * q * Real.logb 2 (q + 1) + 2 * (κ + a) * q)
        ≤ 2 ^ 17 * (2 * q + 2 * q * L + 2 * (κ + a) * q) := by gcongr; linarith
      _ = 2 ^ 17 * (2 + 2 * L + 2 * (κ + a)) * q := by ring
      _ ≤ q * q := mul_le_mul_of_nonneg_right h2 hqR0.le
      _ = _ := (sq _).symm

end FaithfulUniversalGraphs
