import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Stirling remainders and the Bessel function `I₀`

Analytic inputs for the rank-two case of Gyires's inequality.
-/

namespace GyiresRankTwo

open Real Filter Topology Nat
open scoped Nat

/-! ## Stirling remainders -/

/-- The remainder `r_m` in `m! = √(2πm) (m/e)^m exp r_m`. -/
noncomputable def stir (m : ℕ) : ℝ := log (Stirling.stirlingSeq m) - log (√π)

lemma stir_nonneg {m : ℕ} (hm : m ≠ 0) : 0 ≤ stir m :=
  sub_nonneg.mpr (log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hm))

lemma stir_sub_le (m : ℕ) : stir m - stir (m + 1) ≤ 1 / (12 * m * (m + 1)) := by
  have := Stirling.log_stirlingSeq_sdiff_le m
  unfold stir
  linarith

lemma tendsto_stir : Tendsto stir atTop (𝓝 0) := by
  have := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).sub_const (log (√π))
  rwa [sub_self] at this

lemma stir_le {m : ℕ} (hm : m ≠ 0) : stir m ≤ 1 / (12 * m) := by
  set f : ℕ → ℝ := fun k => stir (k + 1) - 1 / (12 * ((k : ℝ) + 1)) with hf
  have mono : Monotone f := by
    refine monotone_nat_of_le_succ fun k => ?_
    have := stir_sub_le (k + 1)
    have e : (1 : ℝ) / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
        = 1 / (12 * ((k : ℝ) + 1)) - 1 / (12 * (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    rw [e] at this
    simp only [hf]
    linarith
  have lim : Tendsto f atTop (𝓝 0) := by
    have a := tendsto_stir.comp (tendsto_add_atTop_nat 1)
    have b : Tendsto (fun k : ℕ => 1 / (12 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 12)
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      field_simp
    have := a.sub b
    rwa [sub_zero] at this
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := mono.ge_of_tendsto lim k
  simp only [hf] at this
  push_cast
  linarith

lemma factorial_eq {m : ℕ} (hm : m ≠ 0) :
    (m ! : ℝ) = √(2 * π * m) * (m / exp 1) ^ m * exp (stir m) := by
  have mpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have spos : 0 < Stirling.stirlingSeq m :=
    lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hm)
  rw [stir, exp_sub, exp_log spos, exp_log (by positivity), Stirling.stirlingSeq,
    show 2 * π * (m : ℝ) = 2 * m * π by ring, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * m)]
  have a : √(2 * (m : ℝ)) ≠ 0 := by positivity
  have b : √π ≠ 0 := by positivity
  have c : ((m : ℝ) / exp 1) ^ m ≠ 0 := by positivity
  field_simp

/-! ## The Bessel functions `I₀` and `I₁` -/

/-- The coefficient of `s^(2j)` in `I₀`. -/
noncomputable def cI (j : ℕ) : ℝ := 1 / (4 ^ j * (j ! : ℝ) ^ 2)

noncomputable def I0 (s : ℝ) : ℝ := ∑' j, cI j * s ^ (2 * j)

noncomputable def I1 (s : ℝ) : ℝ := ∑' j, cI (j + 1) * (2 * j + 2) * s ^ (2 * j + 1)

noncomputable def I2 (s : ℝ) : ℝ :=
  ∑' j, cI (j + 1) * (2 * j + 2) * (2 * j + 1) * s ^ (2 * j)

lemma cI_pos (j : ℕ) : 0 < cI j := by
  unfold cI
  positivity

lemma cI_succ (j : ℕ) : cI (j + 1) * (4 * ((j : ℝ) + 1) ^ 2) = cI j := by
  unfold cI
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma cI_le (j : ℕ) : cI j ≤ 1 / (j ! : ℝ) := by
  unfold cI
  refine one_div_le_one_div_of_le (by positivity) ?_
  have a : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.factorial_pos j
  have b : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  calc (j ! : ℝ) ≤ (j ! : ℝ) ^ 2 := by nlinarith
    _ = 1 * (j ! : ℝ) ^ 2 := (one_mul _).symm
    _ ≤ 4 ^ j * (j ! : ℝ) ^ 2 := by gcongr

lemma summable_exp (x : ℝ) : Summable fun j : ℕ => x ^ j / (j ! : ℝ) :=
  Real.summable_pow_div_factorial x

lemma summable_I0 (s : ℝ) : Summable fun j => cI j * s ^ (2 * j) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (summable_exp (s ^ 2))
  · rw [pow_mul]
    have := (cI_pos j).le
    positivity
  · rw [pow_mul, div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right (cI_le j) (by positivity)

/-- A uniform bound for the terms of the first two derivatives on `|s| ≤ R`. -/
noncomputable def maj (R : ℝ) (j : ℕ) : ℝ := (4 * R ^ 2) ^ j / (j ! : ℝ)

lemma deriv_term_bound (j : ℕ) {R s : ℝ} (hR : 1 ≤ R) (hs : |s| ≤ R) (e m : ℕ)
    (he : e ≤ 2 * j) (hm : (m : ℝ) ≤ 4 ^ j) : ‖cI j * m * s ^ e‖ ≤ maj R j := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (cI_pos j).le, Real.norm_of_nonneg (by positivity),
    norm_pow, Real.norm_eq_abs]
  have p : |s| ^ e ≤ R ^ (2 * j) :=
    (pow_le_pow_left₀ (abs_nonneg _) hs e).trans (pow_le_pow_right₀ hR he)
  calc cI j * m * |s| ^ e ≤ (1 / (j ! : ℝ)) * 4 ^ j * R ^ (2 * j) := by
        gcongr
        exact cI_le j
    _ = maj R j := by
        rw [maj, mul_pow, pow_mul]
        ring

lemma summable_maj (R : ℝ) : Summable (maj R) := summable_exp _

lemma sq_le_four_pow (j : ℕ) : (2 * j + 2) * (2 * j + 1) ≤ 4 ^ (j + 1) := by
  have h : ∀ k : ℕ, 2 * k + 2 ≤ 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  calc (2 * j + 2) * (2 * j + 1) ≤ 2 ^ (j + 1) * 2 ^ (j + 1) :=
        Nat.mul_le_mul (h j) (le_trans (by omega) (h j))
    _ = 4 ^ (j + 1) := by rw [← mul_pow]; norm_num

lemma hasDerivAt_I0 (s : ℝ) : HasDerivAt I0 (I1 s) s := by
  set R := |s| + 1 with hR
  have R1 : 1 ≤ R := by have := abs_nonneg s; linarith
  have key : HasDerivAt I0 (∑' j, cI j * (2 * j : ℕ) * s ^ (2 * j - 1)) s := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R) (y₀ := 0)
      (u := maj R) (summable_maj R) isOpen_Ioo isPreconnected_Ioo
      (g := fun j y => cI j * y ^ (2 * j))
      (g' := fun j y => cI j * (2 * j : ℕ) * y ^ (2 * j - 1)) (fun j y _ => ?_) (fun j y hy => ?_)
      ⟨by linarith, by linarith⟩ (summable_I0 0) ⟨?_, ?_⟩
    · have := (hasDerivAt_pow (2 * j) y).const_mul (cI j)
      rwa [← mul_assoc] at this
    · refine deriv_term_bound j R1 (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) _ _ (by omega) ?_
      have : 2 * j ≤ 4 ^ j := by
        induction j with
        | zero => norm_num
        | succ j ih =>
          rw [pow_succ]
          have := Nat.one_le_pow j 4 (by norm_num)
          omega
      exact_mod_cast this
    · have := neg_abs_le s
      linarith
    · have := le_abs_self s
      linarith
  have sum : Summable fun j => cI j * (2 * j : ℕ) * s ^ (2 * j - 1) := by
    refine Summable.of_norm_bounded (summable_maj R) fun j => ?_
    refine deriv_term_bound j R1 (by linarith) _ _ (by omega) ?_
    have : 2 * j ≤ 4 ^ j := by
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [pow_succ]
        have := Nat.one_le_pow j 4 (by norm_num)
        omega
    exact_mod_cast this
  rw [sum.tsum_eq_zero_add] at key
  convert key using 1
  simp only [mul_zero, Nat.cast_zero, zero_mul, zero_add, I1]
  refine tsum_congr fun j => ?_
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  push_cast
  ring

lemma summable_I1 (s : ℝ) : Summable fun j => cI (j + 1) * (2 * j + 2) * s ^ (2 * j + 1) := by
  set R := |s| + 1 with hR
  have R1 : 1 ≤ R := by have := abs_nonneg s; linarith
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (summable_maj R)) fun j => ?_
  have le : 2 * j + 2 ≤ 4 ^ (j + 1) :=
    le_trans (Nat.le_mul_of_pos_right (2 * j + 2) (by omega : 0 < 2 * j + 1)) (sq_le_four_pow j)
  have := deriv_term_bound (j + 1) R1 (s := s) (by linarith) (2 * j + 1) (2 * j + 2) (by omega)
    (by exact_mod_cast le)
  push_cast at this
  exact this

lemma hasDerivAt_I1 (s : ℝ) : HasDerivAt I1 (I2 s) s := by
  set R := |s| + 1 with hR
  have R1 : 1 ≤ R := by have := abs_nonneg s; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R) (y₀ := 0)
    (u := fun j => maj R (j + 1)) ((summable_nat_add_iff 1).mpr (summable_maj R)) isOpen_Ioo
    isPreconnected_Ioo (g := fun j y => cI (j + 1) * (2 * j + 2) * y ^ (2 * j + 1))
    (g' := fun j y => cI (j + 1) * (2 * j + 2) * (2 * j + 1) * y ^ (2 * j))
    (fun j y _ => ?_) (fun j y hy => ?_) ⟨by linarith, by linarith⟩ (summable_I1 0) ⟨?_, ?_⟩
  · have := (hasDerivAt_pow (2 * j + 1) y).const_mul (cI (j + 1) * (2 * j + 2))
    refine this.congr_deriv ?_
    rw [show 2 * j + 1 - 1 = 2 * j by omega]
    push_cast
    ring
  · have := deriv_term_bound (j + 1) R1 (s := y) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) (2 * j)
      ((2 * j + 2) * (2 * j + 1)) (by omega) (by exact_mod_cast sq_le_four_pow j)
    push_cast at this
    simpa only [mul_assoc] using this
  · have := neg_abs_le s
    linarith
  · have := le_abs_self s
    linarith

lemma summable_I2 (s : ℝ) :
    Summable fun j => cI (j + 1) * (2 * j + 2) * (2 * j + 1) * s ^ (2 * j) := by
  set R := |s| + 1 with hR
  have R1 : 1 ≤ R := by have := abs_nonneg s; linarith
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (summable_maj R)) fun j => ?_
  have := deriv_term_bound (j + 1) R1 (s := s) (by linarith) (2 * j)
    ((2 * j + 2) * (2 * j + 1)) (by omega) (by exact_mod_cast sq_le_four_pow j)
  push_cast at this
  simpa only [mul_assoc] using this

/-- Bessel's equation for `I₀`. -/
lemma bessel_ode (s : ℝ) : s * I2 s + I1 s = s * I0 s := by
  unfold I0 I1 I2
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((summable_I2 s).mul_left s)
    (summable_I1 s)]
  refine tsum_congr fun j => ?_
  rw [← cI_succ j]
  ring

lemma one_le_I0 (s : ℝ) : 1 ≤ I0 s := by
  have := (summable_I0 s).le_tsum 0 fun j _ => by
    rw [pow_mul]
    have := (cI_pos j).le
    positivity
  have e : cI 0 * s ^ (2 * 0) = 1 := by simp [cI]
  rwa [e] at this

lemma I0_pos (s : ℝ) : 0 < I0 s := lt_of_lt_of_le one_pos (one_le_I0 s)

/-! ## The maximum of `√s e^{-s} I₀(s)` -/

/-- The logarithmic derivative of `√s e^{-s} I₀(s)`. -/
noncomputable def gI (s : ℝ) : ℝ := I1 s / I0 s - 1 + 1 / (2 * s)

lemma hasDerivAt_gI {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt gI ((I2 s * I0 s - I1 s * I1 s) / I0 s ^ 2 - 1 / (2 * s ^ 2)) s := by
  have a := (hasDerivAt_I1 s).div (hasDerivAt_I0 s) (I0_pos s).ne'
  have b : HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-(1 / (2 * s ^ 2))) s := by
    have := ((hasDerivAt_inv hs).const_mul (1 / 2))
    have e : (fun x : ℝ => 1 / (2 * x)) = fun x => 1 / 2 * x⁻¹ := by
      funext x
      rw [mul_comm 2 x, ← div_div, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
      norm_num
    rw [e]
    refine this.congr_deriv ?_
    field_simp
  exact ((a.sub_const 1).add b).congr_deriv (by ring)

/-- At a zero of the logarithmic derivative it is strictly decreasing. -/
lemma deriv_gI_neg {s : ℝ} (hs : 0 < s) (z : gI s = 0) :
    (I2 s * I0 s - I1 s * I1 s) / I0 s ^ 2 - 1 / (2 * s ^ 2) < 0 := by
  have p := (I0_pos s).ne'
  have q : I1 s = (1 - 1 / (2 * s)) * I0 s := by
    have : I1 s / I0 s = 1 - 1 / (2 * s) := by
      unfold gI at z
      linarith
    rwa [div_eq_iff p] at this
  have two : I2 s = I0 s - I1 s / s := by
    have := bessel_ode s
    have sne := hs.ne'
    field_simp
    linear_combination this
  have : (I2 s * I0 s - I1 s * I1 s) / I0 s ^ 2 - 1 / (2 * s ^ 2) = -(1 / (4 * s ^ 2)) := by
    rw [two, q]
    have sne := hs.ne'
    field_simp
    ring
  rw [this]
  have : 0 < 1 / (4 * s ^ 2) := by positivity
  linarith

/-- A function with negative derivative at its zeros cannot return to positive values. -/
lemma pos_of_pos_right {g g' : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) (sa : s ≤ a)
    (d : ∀ x, 0 < x → HasDerivAt g (g' x) x) (n : ∀ x, 0 < x → g x = 0 → g' x < 0)
    (ga : 0 < g a) : 0 < g s := by
  by_contra c
  push Not at c
  have cont : ContinuousOn g (Set.Icc s a) := fun x hx =>
    (d x (lt_of_lt_of_le hs hx.1)).continuousAt.continuousWithinAt
  set S := Set.Icc s a ∩ g ⁻¹' Set.Iic 0 with hS
  have Sc : IsClosed S := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have Sne : S.Nonempty := ⟨s, ⟨le_rfl, sa⟩, c⟩
  have Sb : BddAbove S := ⟨a, fun x hx => hx.1.2⟩
  set z := sSup S with hz
  have zS : z ∈ S := Sc.csSup_mem Sne Sb
  have z0 : 0 < z := lt_of_lt_of_le hs zS.1.1
  have za : z < a := lt_of_le_of_ne zS.1.2 fun h => by
    have : g z ≤ 0 := zS.2
    rw [h] at this
    linarith
  have gz : g z = 0 := by
    refine le_antisymm zS.2 ?_
    by_contra c'
    push Not at c'
    have : ContinuousOn g (Set.Icc z a) :=
      cont.mono (Set.Icc_subset_Icc_left zS.1.1)
    obtain ⟨w, hw, gw⟩ := intermediate_value_Icc za.le this ⟨c'.le, ga.le⟩
    have wS : w ∈ S := ⟨⟨le_trans zS.1.1 hw.1, hw.2⟩, by simp [gw]⟩
    have : w = z := le_antisymm (le_csSup Sb wS) hw.1
    rw [this] at gw
    linarith
  have dz := d z z0
  have neg := n z z0 gz
  have ev : ∀ᶠ x in 𝓝[>] z, g x < 0 := by
    have := dz.tendsto_slope.mono_left
      (nhdsWithin_mono z (fun x (hx : z < x) => ne_of_gt hx))
    filter_upwards [this.eventually (eventually_lt_nhds neg), self_mem_nhdsWithin] with x hx zx
    rw [slope_def_field, gz, sub_zero] at hx
    have : 0 < x - z := sub_pos.mpr zx
    exact (div_neg_iff.mp hx).elim (fun h => absurd h.2 (by linarith)) fun h => h.1
  obtain ⟨x, gx, hx⟩ := (ev.and (Ioo_mem_nhdsGT za)).exists
  have xS : x ∈ S := ⟨⟨le_trans zS.1.1 hx.1.le, hx.2.le⟩, gx.le⟩
  exact absurd (le_csSup Sb xS) (not_le.mpr hx.1)

/-- The terms of `I₀` beyond a finite part are dominated by a geometric series. -/
lemma tsum_le_partial (f : ℕ → ℝ) (hf : Summable f) (N : ℕ) {q : ℝ}
    (q0 : 0 ≤ q) (q1 : q < 1) (step : ∀ j, N ≤ j → f (j + 1) ≤ q * f j) :
    ∑' j, f j ≤ ∑ j ∈ Finset.range N, f j + f N / (1 - q) := by
  have geo : ∀ k, f (k + N) ≤ f N * q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + N = (k + N) + 1 by omega, pow_succ]
      calc f (k + N + 1) ≤ q * f (k + N) := step _ (by omega)
        _ ≤ q * (f N * q ^ k) := mul_le_mul_of_nonneg_left ih q0
        _ = f N * (q ^ k * q) := by ring
  rw [← hf.sum_add_tsum_nat_add N]
  refine add_le_add le_rfl ?_
  have g : Summable fun k => f N * q ^ k := (summable_geometric_of_lt_one q0 q1).mul_left _
  calc ∑' k, f (k + N) ≤ ∑' k, f N * q ^ k :=
        ((summable_nat_add_iff N).mpr hf).tsum_le_tsum geo g
    _ = f N / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one q0 q1, div_eq_mul_inv]

lemma I1_div_pos : 0 < gI (789 / 1000) := by
  have s0 : (0 : ℝ) < 789 / 1000 := by norm_num
  have lo : ∑ j ∈ Finset.range 4, cI (j + 1) * (2 * j + 2) * (789 / 1000 : ℝ) ^ (2 * j + 1)
      ≤ I1 (789 / 1000) :=
    (summable_I1 _).sum_le_tsum _ fun j _ => by
      have := (cI_pos (j + 1)).le
      positivity
  have hi : I0 (789 / 1000) ≤ ∑ j ∈ Finset.range 4, cI j * (789 / 1000 : ℝ) ^ (2 * j)
      + cI 4 * (789 / 1000 : ℝ) ^ (2 * 4) / (1 - 1 / 100) := by
    refine tsum_le_partial _ (summable_I0 _) 4 (q := 1 / 100) (by norm_num) (by norm_num)
      fun j hj => ?_
    have c := cI_succ j
    have j4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
    have big : (100 : ℝ) ≤ 4 * ((j : ℝ) + 1) ^ 2 := by nlinarith
    have : cI (j + 1) * 100 ≤ cI j := by
      calc cI (j + 1) * 100 ≤ cI (j + 1) * (4 * ((j : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left big (cI_pos _).le
        _ = cI j := c
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
    have p : (0 : ℝ) ≤ (789 / 1000 : ℝ) ^ (2 * j) := by positivity
    have n1 : cI (j + 1) ≤ cI j / 100 := by linarith
    have n2 : ((789 / 1000 : ℝ)) ^ 2 ≤ 1 := by norm_num
    calc cI (j + 1) * ((789 / 1000 : ℝ) ^ (2 * j) * (789 / 1000) ^ 2)
        ≤ (cI j / 100) * ((789 / 1000 : ℝ) ^ (2 * j) * 1) := by
          have := (cI_pos j).le
          gcongr
      _ = 1 / 100 * (cI j * (789 / 1000) ^ (2 * j)) := by ring
  unfold gI
  have num : (1 - 1 / (2 * (789 / 1000 : ℝ)))
      * (∑ j ∈ Finset.range 4, cI j * (789 / 1000 : ℝ) ^ (2 * j)
        + cI 4 * (789 / 1000 : ℝ) ^ (2 * 4) / (1 - 1 / 100))
      < ∑ j ∈ Finset.range 4, cI (j + 1) * (2 * j + 2) * (789 / 1000 : ℝ) ^ (2 * j + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cI, Nat.factorial]
    norm_num
  have c : (0 : ℝ) ≤ 1 - 1 / (2 * (789 / 1000)) := by norm_num
  have : 1 - 1 / (2 * (789 / 1000 : ℝ)) < I1 (789 / 1000) / I0 (789 / 1000) := by
    rw [lt_div_iff₀ (I0_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi c) (lt_of_lt_of_le num lo)
  linarith

lemma I0_term_step (j : ℕ) (hj : 4 ≤ j) :
    cI (j + 1) * (79 / 100 : ℝ) ^ (2 * (j + 1)) ≤ 1 / 100 * (cI j * (79 / 100) ^ (2 * j)) := by
  have c := cI_succ j
  have j4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have big : (100 : ℝ) ≤ 4 * ((j : ℝ) + 1) ^ 2 := by nlinarith
  have : cI (j + 1) * 100 ≤ cI j := by
    calc cI (j + 1) * 100 ≤ cI (j + 1) * (4 * ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left big (cI_pos _).le
      _ = cI j := c
  rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
  have p : (0 : ℝ) ≤ (79 / 100 : ℝ) ^ (2 * j) := by positivity
  have n1 : cI (j + 1) ≤ cI j / 100 := by linarith
  have n2 : ((79 / 100 : ℝ)) ^ 2 ≤ 1 := by norm_num
  calc cI (j + 1) * ((79 / 100 : ℝ) ^ (2 * j) * (79 / 100) ^ 2)
      ≤ (cI j / 100) * ((79 / 100 : ℝ) ^ (2 * j) * 1) := by
        have := (cI_pos j).le
        gcongr
    _ = 1 / 100 * (cI j * (79 / 100) ^ (2 * j)) := by ring

lemma I0_b_le : I0 (79 / 100) ≤ ∑ j ∈ Finset.range 4, cI j * (79 / 100 : ℝ) ^ (2 * j)
    + cI 4 * (79 / 100 : ℝ) ^ (2 * 4) / (1 - 1 / 100) := by
  exact tsum_le_partial _ (summable_I0 _) 4 (by norm_num) (by norm_num) I0_term_step

lemma gI_b_neg : gI (79 / 100) < 0 := by
  have lo : ∑ j ∈ Finset.range 4, cI j * (79 / 100 : ℝ) ^ (2 * j) ≤ I0 (79 / 100) :=
    (summable_I0 _).sum_le_tsum _ fun j _ => by
      have := (cI_pos j).le
      positivity
  have hi : I1 (79 / 100)
      ≤ ∑ j ∈ Finset.range 4, cI (j + 1) * (2 * j + 2) * (79 / 100 : ℝ) ^ (2 * j + 1)
      + cI (4 + 1) * (2 * (4 : ℕ) + 2) * (79 / 100 : ℝ) ^ (2 * 4 + 1) / (1 - 1 / 100) := by
    refine tsum_le_partial _ (summable_I1 _) 4 (q := 1 / 100) (by norm_num) (by norm_num)
      fun j hj => ?_
    have c := cI_succ (j + 1)
    have j4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at c ⊢
    have step : cI (j + 1 + 1) * (2 * ((j : ℝ) + 1) + 2) * 100 ≤ cI (j + 1) * (2 * j + 2) := by
      have big : (2 * ((j : ℝ) + 1) + 2) * 100 ≤ 4 * ((j : ℝ) + 1 + 1) ^ 2 * (2 * j + 2) := by
        nlinarith
      calc cI (j + 1 + 1) * (2 * ((j : ℝ) + 1) + 2) * 100
          = cI (j + 1 + 1) * ((2 * ((j : ℝ) + 1) + 2) * 100) := by ring
        _ ≤ cI (j + 1 + 1) * (4 * ((j : ℝ) + 1 + 1) ^ 2 * (2 * j + 2)) :=
            mul_le_mul_of_nonneg_left big (cI_pos _).le
        _ = cI (j + 1) * (2 * j + 2) := by rw [← c]; ring
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, pow_add]
    have n2 : ((79 / 100 : ℝ)) ^ 2 ≤ 1 := by norm_num
    have n1 : cI (j + 1 + 1) * (2 * ((j : ℝ) + 1) + 2) ≤ cI (j + 1) * (2 * j + 2) / 100 := by
      linarith
    calc cI (j + 1 + 1) * (2 * ((j : ℝ) + 1) + 2)
          * ((79 / 100 : ℝ) ^ (2 * j + 1) * (79 / 100) ^ 2)
        ≤ (cI (j + 1) * (2 * j + 2) / 100) * ((79 / 100 : ℝ) ^ (2 * j + 1) * 1) := by
          have := (cI_pos (j + 1)).le
          gcongr
      _ = 1 / 100 * (cI (j + 1) * (2 * j + 2) * (79 / 100) ^ (2 * j + 1)) := by ring
  unfold gI
  have num : ∑ j ∈ Finset.range 4, cI (j + 1) * (2 * j + 2) * (79 / 100 : ℝ) ^ (2 * j + 1)
      + cI (4 + 1) * (2 * (4 : ℕ) + 2) * (79 / 100 : ℝ) ^ (2 * 4 + 1) / (1 - 1 / 100)
      < (1 - 1 / (2 * (79 / 100 : ℝ)))
        * ∑ j ∈ Finset.range 4, cI j * (79 / 100 : ℝ) ^ (2 * j) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cI, Nat.factorial]
    norm_num
  have c : (0 : ℝ) ≤ 1 - 1 / (2 * (79 / 100)) := by norm_num
  have : I1 (79 / 100) / I0 (79 / 100) < 1 - 1 / (2 * (79 / 100 : ℝ)) := by
    rw [div_lt_iff₀ (I0_pos _)]
    exact lt_of_le_of_lt hi (lt_of_lt_of_le num (mul_le_mul_of_nonneg_left lo c))
  linarith

/-- The function `√(2πs) e^{-s} I₀(s)` stays below `59/50`. -/
noncomputable def hI (s : ℝ) : ℝ := √s * exp (-s) * I0 s

lemma hasDerivAt_hI {s : ℝ} (hs : 0 < s) : HasDerivAt hI (hI s * gI s) s := by
  have a := ((hasDerivAt_sqrt hs.ne').mul (hasDerivAt_neg s).exp).mul (hasDerivAt_I0 s)
  refine a.congr_deriv ?_
  unfold hI gI
  have p := (I0_pos s).ne'
  have q : √s ≠ 0 := (sqrt_pos.mpr hs).ne'
  have e : √s ^ 2 = s := sq_sqrt hs.le
  have i : 1 / (2 * √s) = √s / (2 * s) := by
    field_simp
    rw [e]
  rw [i]
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma hI_pos {s : ℝ} (hs : 0 < s) : 0 < hI s :=
  mul_pos (mul_pos (sqrt_pos.mpr hs) (exp_pos _)) (I0_pos s)

theorem hI_bound {s : ℝ} (hs : 0 ≤ s) : √(2 * π * s) * exp (-s) * I0 s < 59 / 50 := by
  have eq : √(2 * π * s) * exp (-s) * I0 s = √(2 * π) * hI s := by
    rw [hI, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
    ring
  rw [eq]
  -- the maximum is attained between the two test points
  set a : ℝ := 789 / 1000 with ha
  set b : ℝ := 79 / 100 with hb
  have a0 : 0 < a := by norm_num [ha]
  have ab : a ≤ b := by norm_num [ha, hb]
  have up : ∀ x, 0 < x → x ≤ a → 0 < gI x := fun x x0 xa =>
    pos_of_pos_right (g' := fun y => (I2 y * I0 y - I1 y * I1 y) / I0 y ^ 2 - 1 / (2 * y ^ 2))
      x0 xa (fun y y0 => hasDerivAt_gI y0.ne') (fun y y0 z => deriv_gI_neg y0 z) I1_div_pos
  have down : ∀ x, b ≤ x → gI x < 0 := by
    intro x bx
    have b0 : 0 < b := lt_of_lt_of_le a0 ab
    by_contra c
    push Not at c
    rcases eq_or_lt_of_le c with c | c
    · -- a zero beyond `b` would force positivity at `b`
      have x0 : 0 < x := lt_of_lt_of_le b0 bx
      have bx' : b < x := lt_of_le_of_ne bx fun h => by
        have := gI_b_neg
        rw [← hb, h] at this
        linarith
      have ev : ∀ᶠ y in 𝓝[<] x, 0 < gI y := by
        have d := hasDerivAt_gI x0.ne'
        have neg := deriv_gI_neg x0 c.symm
        have := d.tendsto_slope.mono_left
          (nhdsWithin_mono x (fun y (hy : y < x) => ne_of_lt hy))
        filter_upwards [this.eventually (eventually_lt_nhds neg), self_mem_nhdsWithin]
          with y hy yx
        rw [slope_def_field, ← c, sub_zero] at hy
        have : y - x < 0 := sub_neg.mpr yx
        exact (div_neg_iff.mp hy).elim (fun h => h.1) fun h => absurd h.2 (by linarith)
      obtain ⟨y, gy, hy⟩ := (ev.and (Ioo_mem_nhdsLT bx')).exists
      have := pos_of_pos_right (g := gI)
        (g' := fun y => (I2 y * I0 y - I1 y * I1 y) / I0 y ^ 2 - 1 / (2 * y ^ 2))
        b0 hy.1.le (fun y y0 => hasDerivAt_gI y0.ne') (fun y y0 z => deriv_gI_neg y0 z) gy
      exact absurd this (not_lt.mpr gI_b_neg.le)
    · have := pos_of_pos_right (g := gI)
        (g' := fun y => (I2 y * I0 y - I1 y * I1 y) / I0 y ^ 2 - 1 / (2 * y ^ 2))
        b0 bx (fun y y0 => hasDerivAt_gI y0.ne') (fun y y0 z => deriv_gI_neg y0 z) c
      exact absurd this (not_lt.mpr gI_b_neg.le)
  have cont : ∀ x y : ℝ, 0 < x → ContinuousOn hI (Set.Icc x y) := fun x y x0 z hz =>
    (hasDerivAt_hI (lt_of_lt_of_le x0 hz.1)).continuousAt.continuousWithinAt
  have mono : ∀ x, 0 < x → x ≤ a → hI x ≤ hI a := by
    intro x x0 xa
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x a) (cont x a x0)
      (f' := fun y => hI y * gI y) (fun y hy => ?_) (fun y hy => ?_)
      (Set.left_mem_Icc.mpr xa) (Set.right_mem_Icc.mpr xa) xa
    · rw [interior_Icc] at hy
      exact (hasDerivAt_hI (lt_trans x0 hy.1)).hasDerivWithinAt
    · rw [interior_Icc] at hy
      have y0 := lt_trans x0 hy.1
      exact (mul_pos (hI_pos y0) (up y y0 hy.2.le)).le
  have anti : ∀ x, b ≤ x → hI x ≤ hI b := by
    intro x bx
    have b0 : 0 < b := lt_of_lt_of_le a0 ab
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b x) (cont b x b0)
      (f' := fun y => hI y * gI y) (fun y hy => ?_) (fun y hy => ?_)
      (Set.left_mem_Icc.mpr bx) (Set.right_mem_Icc.mpr bx) bx
    · rw [interior_Icc] at hy
      exact (hasDerivAt_hI (lt_trans b0 hy.1)).hasDerivWithinAt
    · rw [interior_Icc] at hy
      have y0 := lt_trans b0 hy.1
      exact mul_nonpos_of_nonneg_of_nonpos (hI_pos y0).le (down y hy.1.le).le
  -- the crude bound on the middle interval
  set M := √b * exp (-a) * I0 b with hM
  have mid : ∀ x, a ≤ x → x ≤ b → hI x ≤ M := by
    intro x ax xb
    have x0 : 0 ≤ x := le_trans a0.le ax
    have i : I0 x ≤ I0 b :=
      (summable_I0 x).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ x0 xb _) (cI_pos j).le) (summable_I0 b)
    rw [hM]
    unfold hI
    have := (I0_pos x).le
    gcongr
  have all : hI s ≤ M := by
    rcases hs.eq_or_lt with h | h
    · rw [← h]
      unfold hI
      rw [Real.sqrt_zero, zero_mul, zero_mul]
      have := (I0_pos b).le
      positivity
    rcases le_total s a with sa | sa
    · exact (mono s h sa).trans (mid a le_rfl ab)
    rcases le_total s b with sb | sb
    · exact mid s sa sb
    · exact (anti s sb).trans (mid b ab le_rfl)
  have ea : (22 : ℝ) / 10 ≤ exp a := by
    have := sum_le_exp_of_nonneg a0.le 7
    refine le_trans ?_ this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, ha]
    norm_num
  have eb : exp (-a) ≤ 10 / 22 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith
  have Ib : I0 b ≤ 11623 / 10000 := by
    refine I0_b_le.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cI, Nat.factorial]
    norm_num
  have sq : √(2 * π) * √b ≤ 22286 / 10000 := by
    rw [← sqrt_mul (by positivity), sqrt_le_left (by norm_num)]
    have := pi_lt_d4
    norm_num [hb]
    nlinarith
  calc √(2 * π) * hI s ≤ √(2 * π) * M := mul_le_mul_of_nonneg_left all (sqrt_nonneg _)
    _ = (√(2 * π) * √b) * exp (-a) * I0 b := by
        rw [hM]
        ring
    _ ≤ (22286 / 10000) * (10 / 22) * (11623 / 10000) := by
        have := (I0_pos b).le
        have := (exp_pos (-a)).le
        gcongr
    _ < 59 / 50 := by norm_num

end GyiresRankTwo
