import Conjectures.Asides.Xkcd2529Coefficients

/-! # Reading exponential rates from two-sided bounds on the coefficients -/

namespace MarbleWalk.Sweep
open Filter Topology Perfect
noncomputable section

theorem compare_rate {N s : ℕ} (hN : 0 < N) {x a b : ℝ} (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n : ℕ, a*x^n ≤ H N (n+s) ∧ (H N (n+s):ℝ) ≤ b*x^n) :
    rate N = x := by
  have shift (c : ℝ) (hc : 0 < c) :
      Tendsto (fun k : ℕ => Real.log (c*x^(k-s)) / k) atTop (𝓝 (Real.log x)) := by
    have h0 := (tendsto_const_nhds (x := Real.log c - s*Real.log x)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht := h0.add (tendsto_const_nhds (x := Real.log x))
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop s,eventually_gt_atTop (0:ℕ)] with k hk hp
    rw [Real.log_mul hc.ne' (pow_ne_zero _ hx.ne'),Real.log_pow,Nat.cast_sub hk]
    field_simp
    ring
  have he : Tendsto (fun k : ℕ => Real.log (H N k) / k) atTop (𝓝 (Real.log x)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift a ha) (shift b hb)
    · filter_upwards [eventually_ge_atTop s] with k hk
      have ht := (h (k-s)).1
      rw [Nat.sub_add_cancel hk] at ht
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ht) (by positivity)
    filter_upwards [eventually_ge_atTop s] with k hk
    have ht := (h (k-s)).2
    rw [Nat.sub_add_cancel hk] at ht
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast H_pos hN k) ht) (by positivity)
  rw [rate,tendsto_nhds_unique (growth_limit hN) he,Real.exp_log hx]

theorem A3_le (n : ℕ) : value A3.rep n ≤ 114*3^n := by
  have h (k : ℕ) : value A3.rep k ≤ 114*3^k ∧ value A3.rep (k+1) ≤ 114*3^(k+1) := by
    induction k with
    | zero => norm_num [A3_base.1,A3_base.2]
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      rw [A3_rec,pow_succ,pow_succ]
      rw [pow_succ] at ih
      linarith [show 0 ≤ (3:ℝ)^k by positivity]
  exact (h n).1

theorem B3_exact (n : ℕ) : value B3.rep n = 138*3^n := by
  induction n with
  | zero => simp [B3_base]
  | succ n ih => rw [B3_rec,ih,pow_succ];ring

theorem C4_le (n : ℕ) : value C4.rep n ≤ 774*6^n := by
  have h (k : ℕ) : value C4.rep (k+1) ≤ 6 * value C4.rep k := by
    match k with
    | 0 => norm_num [C4_base.1,C4_base.2.1]
    | 1 => norm_num [C4_base.2.2,C4_base.2.1]
    | k+2 => rw [C4_rec];exact sub_le_self _ (nonneg _ _)
  induction n with
  | zero => simp [C4_base.1]
  | succ n ih => rw [pow_succ];linarith [h n]

theorem E4_exact (n : ℕ) : value E4.rep n = 516*4^n := by
  induction n with
  | zero => simp [E4_base]
  | succ n ih => rw [E4_rec,ih,pow_succ];ring

end
end MarbleWalk.Sweep

namespace MarbleWalk.Perfect
open Sweep

theorem rate_three : rate 3 = 3 := by
  apply compare_rate (s := 2) (a := 552) (b := 780) (by decide) (by norm_num)
    (by norm_num) (by norm_num)
  intro n
  rw [three]
  push_cast
  change 552*3^n ≤ 2*value A3.rep n + 4*value B3.rep n ∧
    2*value A3.rep n + 4*value B3.rep n ≤ 780*3^n
  rw [B3_exact]
  constructor <;> linarith [A3_le n,Sweep.nonneg A3.rep n]

end MarbleWalk.Perfect
