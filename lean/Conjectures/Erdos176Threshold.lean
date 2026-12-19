import Conjectures.Erdos176Labels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
Explicit estimates for the dimension and step threshold.
We take γ = ε / 100 and c = γ³ / 128.
-/
namespace E176
open Real Filter
open scoped Topology
noncomputable section

def R (B : ℕ) := Real.sqrt ((B:ℝ) / log (B:ℝ))

theorem R_atTop : Tendsto R atTop atTop := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine tendsto_atTop.2 (fun t => ?_)
  by_cases ht : t ≤ 0
  · exact Eventually.of_forall fun n => ht.trans (Real.sqrt_nonneg _)
  have ht' := not_le.mp ht
  filter_upwards [h.eventually_lt_const (show 0 < 1/t^2 by positivity),
    eventually_ge_atTop 2] with n hn h2
  have h1 : (1:ℝ) < n := by exact_mod_cast h2
  have hl := log_pos h1
  have hh := (div_lt_div_iff₀ (by linarith : (0:ℝ) < n) (sq_pos_of_pos ht')).mp hn
  exact (Real.le_sqrt ht'.le (by positivity)).mpr
    ((le_div_iff₀ hl).mpr (by linarith))

variable {B D : ℕ} {γ : ℝ}

theorem R_sq (hb : 10 ≤ B) : R B ^ 2 * log B = B := by
  have h1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hl := log_pos h1
  rw [R, sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']

private theorem room (hb : 10 ≤ B) (hd : 10 ≤ D) (hg : 0 < γ)
    (hu : (D:ℝ) ≤ γ * R B) :
    2*((B:ℝ)^(484*D^2)) < exp ((100*γ)^2*B/4) := by
  have hb' : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hd' : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hl := log_pos (show (1:ℝ) < B by linarith)
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ B)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) hl.le
  have h3 : (D:ℝ)^2 * log B ≤ γ^2 * B := by
    rw [mul_pow, mul_assoc, R_sq hb] at h2
    exact h2
  have h4 : 1 ≤ (D:ℝ)^2 := one_le_pow₀ (by linarith)
  have h5 : 0 < γ^2 * B := by have : 0 < B := by omega
                              positivity
  apply (log_lt_iff_lt_exp (by have : 0 < B := by omega
                               positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h4 hl.le]

private theorem steps (hb : 10 ≤ B) (hd : 10 ≤ D) (hg : 0 < γ)
    (hl : γ * R B ≤ 2*D) (d : ℕ) (hd0 : 0 < d)
    (h : (d:ℝ) ≤ exp ((γ^3/128)*B * R B)) :
    2*(B*d) < (Q B D)^D := by
  have hb' : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hd' : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hd3 : (1000:ℝ) ≤ (D:ℝ)^3 :=
    (by norm_num : (1000:ℝ) ≤ 10^3).trans (pow_le_pow_left₀ (by norm_num) hd' _)
  have hp := log_pos (show (1:ℝ) < B by linarith)
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ B)
  have h2 : γ^3 * B * R B ≤ 8 * (D:ℝ)^3 * log B := by
    have hr : 0 ≤ R B := Real.sqrt_nonneg _
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 3) hp.le
    calc
      _ = (γ * R B)^3 * log B := by
        have H := R_sq hb
        linear_combination -γ^3 * R B * H
      _ ≤ (2*(D:ℝ))^3 * log B := he
      _ = _ := by ring
  have hsq : 100 ≤ D^2 := (by decide : 100 ≤ 10^2).trans (Nat.pow_le_pow_left hd 2)
  have hu : (D:ℝ)^2 ≤ 8*((D^2 / 4:ℕ):ℝ) := by
    exact_mod_cast (show D^2 ≤ 8*(D^2/4) by omega)
  have hd1 := (log_le_iff_le_exp (by positivity : (0:ℝ) < d)).mpr h
  have hbp : 0 < B := by omega
  suffices HH : 2*((B:ℝ)*d) < ((B:ℝ)^(D^2/4))^D by
    unfold Q
    exact_mod_cast HH
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg D) hp.le),
    mul_le_mul_of_nonneg_right hd3 hp.le]

theorem thresholds {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop,
      ∃ D : ℕ, 10 ≤ B ∧ 10 ≤ D ∧ D ≤ B ∧
      2*((B:ℝ)^(484*D^2)) < exp (ε^2*B/4) ∧
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ exp (c*B*R B) → 2*(B*d) < (Q B D)^D := by
  let γ := ε / 100
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨γ^3/128, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 10, R_atTop.eventually (eventually_ge_atTop (20/γ)),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with B hb hr hlog
  change (1:ℝ) ≤ log B at hlog
  have h20 : 20 ≤ γ*R B := by rw [mul_comm]; exact (div_le_iff₀ hg).mp hr
  let D := ⌊γ * R B⌋₊
  have hd : 10 ≤ D := Nat.le_floor (by norm_num; linarith)
  have hu : (D:ℝ) ≤ γ * R B := Nat.floor_le (by linarith)
  have hl : γ*R B ≤ 2*D := by
    have hlt : γ*R B < (D:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hr0 : 0 ≤ R B := Real.sqrt_nonneg _
  have hR : R B ≤ B := by
    have h := mul_le_mul_of_nonneg_left hlog (sq_nonneg (R B))
    rw [R_sq hb] at h
    have hh : (10:ℝ) ≤ B := by exact_mod_cast hb
    nlinarith
  have hdb : (D:ℝ) ≤ B := hu.trans ((mul_le_of_le_one_left hr0
    (show γ ≤ 1 by unfold γ; linarith)).trans hR)
  refine ⟨D, hb, hd, by exact_mod_cast hdb, ?_, steps hb hd hg hl⟩
  have hh := room hb hd hg hu
  rw [show 100*γ = ε by unfold γ; ring] at hh
  exact hh

end
end E176
