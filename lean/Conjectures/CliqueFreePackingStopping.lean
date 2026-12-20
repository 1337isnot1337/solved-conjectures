import Conjectures.CliqueFreePackingIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The first stopping time for the clique-free packing iteration

The first crossing of the survival threshold controls both the cumulative
time Tθ and the remaining mass. The logarithmic margins then imply all
three finite error conditions used by the iteration.
-/

namespace CliqueFreePacking.Iteration
open Real Filter Asymptotics
open scoped Classical
noncomputable section

variable {Λ θ d η : ℝ} {T : ℕ}

def FirstStop (Λ θ : ℝ) (T : ℕ) : Prop :=
  survival θ T ≤ 1 / Λ^4 ∧ ∀ n < T, 1 / Λ^4 < survival θ n

theorem first_stop_exists (hΛ : 0 < Λ) (hθ : 0 < θ) (hs : θ < 1) :
    ∃ T, FirstStop Λ θ T := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hs.le) (sub_lt_self (1 : ℝ) hθ)
  have ex : ∃ T, survival θ T ≤ 1 / Λ^4 :=
    (hz.eventually_le_const (show 0 < 1 / Λ^4 by positivity)).exists
  exact ⟨Nat.find ex, Nat.find_spec ex, fun n hn => lt_of_not_ge (Nat.find_min ex hn)⟩

/-- The preceding round was strictly above the threshold, so the crossing
costs at most a factor of two in mass and one additional round in time. -/
theorem FirstStop.bounds (stop : FirstStop Λ θ T)
    (hΛ : 1 ≤ Λ) (hl : 1 ≤ log Λ) (hs : θ ≤ 1/2) :
    1 / Λ^4 / 2 ≤ survival θ T ∧ T * θ ≤ 5 * log Λ := by
  have hp : 0 < Λ := by linarith
  cases T with
  | zero =>
    have hq : 1 / Λ^4 ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hΛ)
      |>.trans (by norm_num)
    simp only [survival, pow_zero, Nat.cast_zero, zero_mul]
    constructor <;> linarith
  | succ n =>
    have prev := stop.2 n n.lt_succ_self
    constructor
    · rw [survival, pow_succ]
      exact (show 1 / Λ^4 / 2 = 1 / Λ^4 * (1/2) by ring).trans_le
        (mul_le_mul prev.le (by linarith) (by norm_num) (pow_nonneg (show 0 ≤ 1 - θ by linarith) n))
    have ht : exp (-((4 : ℕ) * log Λ)) < exp ((n : ℝ) * (-θ)) := by
      rw [exp_neg, exp_nat_mul, exp_log hp, ← one_div, exp_nat_mul]
      refine prev.trans_le (pow_le_pow_left₀ (by linarith) ?_ n)
      linarith [add_one_le_exp (-θ)]
    have h := exp_lt_exp.mp ht
    push_cast at h ⊢
    linarith

private theorem thresholds :
    ∀ᶠ d : ℝ in atTop, 0 < d ∧ 1 ≤ log d ∧ 1 ≤ log (log d) ∧
      d ^ (-(1/40) : ℝ) ≤ 1/2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/40)).eventually_le_const
      (by norm_num : (0:ℝ) < 1/2)] with d hd hl hll ht
  exact ⟨hd, hl, hll, ht⟩

private theorem power_margin (hη : 0 < η) :
    ∀ᶠ d : ℝ in atTop, (log d)^5 ≤ η * d ^ (1/80 : ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop ((5:ℕ) : ℝ) (by norm_num : (0:ℝ) < 1/80)
  filter_upwards [h.def hη, eventually_gt_atTop (0:ℝ)] with d he hd
  rw [rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hd _)] at he
  exact (le_abs_self _).trans he

private theorem cost_margin (a : ℝ) :
    ∀ᶠ d : ℝ in atTop, 25 * exp a * log (log d) ≤ log d / 100 := by
  have h := isLittleO_log_id_atTop.const_mul_left (25 * exp a)
  filter_upwards [tendsto_log_atTop.eventually (h.def (by norm_num : (0:ℝ) < 1/100)),
    tendsto_log_atTop.eventually_ge_atTop 0] with d he hd
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hd] at he
  linarith [(le_abs_self _).trans he]

private theorem error_identity (hd : 0 < d) :
    (d ^ (-(1/40) : ℝ)) ^ (3/2 : ℝ) =
      d ^ (-(1/40) : ℝ) / d ^ (1/80 : ℝ) := by
  rw [← rpow_mul hd.le, div_eq_mul_inv (d ^ (-(1/40) : ℝ)), ← rpow_neg hd.le, ← rpow_add hd]
  norm_num

private theorem cumulative_error (hη : 0 < η) :
    ∀ᶠ d : ℝ in atTop, ∀ T, FirstStop (log d) (d ^ (-(1/40) : ℝ)) T →
      T * (d ^ (-(1/40) : ℝ)) ^ (3/2 : ℝ) ≤
        η * survival (d ^ (-(1/40) : ℝ)) T := by
  filter_upwards [thresholds, power_margin (show 0 < η/10 by positivity)] with d h hpow
  obtain ⟨hd,hl,hll,ht⟩ := h
  have hp : 0 < log d := zero_lt_one.trans_le hl
  have hr := rpow_pos_of_pos hd (1/80)
  intro T stop
  obtain ⟨lower,time⟩ := stop.bounds hl hll ht
  rw [error_identity hd, ← mul_div_assoc]
  calc
    _ ≤ 5 * log d / d ^ (1/80 : ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos hp]) hr.le
    _ ≤ η * (1 / (log d)^4 / 2) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left lower hη.le

/-- In particular TE = o(p_T) for any choice of first stopping times. -/
theorem stopping_error {T : ℝ → ℕ}
    (hT : ∀ᶠ d in atTop, FirstStop (log d) (d ^ (-(1/40) : ℝ)) (T d)) :
    (fun d => (T d : ℝ) * (d ^ (-(1/40) : ℝ)) ^ (3/2 : ℝ)) =o[atTop]
      fun d => survival (d ^ (-(1/40) : ℝ)) (T d) := by
  apply IsLittleO.of_bound
  intro η hη
  filter_upwards [hT, cumulative_error hη, eventually_gt_atTop (0:ℝ)] with d ht he hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (T d : ℝ) * (d ^ (-(1/40) : ℝ)) ^ (3/2 : ℝ))]
  exact (he _ ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hη.le)

/-- The paper's choices of Λ, θ, E and the first T with p_T ≤ Λ⁻⁴
meet the numerical requirements of the finite iteration. -/
theorem stopping_parameters {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ d : ℝ in atTop,
      let Λ := log d
      let θ := d ^ (-(1/40) : ℝ)
      let E := θ ^ (3/2 : ℝ)
      ∃ T : ℕ, FirstStop Λ θ T ∧ 1 / Λ^4 / 2 ≤ survival θ T ∧
        T * θ ≤ 5 * log Λ ∧ Parameters a Λ θ E T := by
  filter_upwards [thresholds, power_margin (by norm_num : (0:ℝ) < 1/1000),
    cumulative_error (by norm_num : (0:ℝ) < 1/100), cost_margin a]
    with d h hpow herr hcost
  obtain ⟨hd,hl,hll,ht⟩ := h
  have hp : 0 < log d := zero_lt_one.trans_le hl
  have hr := rpow_pos_of_pos hd (1/80)
  have hθ := rpow_pos_of_pos hd (-(1/40))
  have hs : d ^ (-(1/40) : ℝ) < 1 := by linarith
  obtain ⟨T,stop⟩ := first_stop_exists hp hθ hs
  obtain ⟨lower,time⟩ := stop.bounds hl hll ht
  refine ⟨T,stop,lower,time,ha,hp,hθ.le,hs,by positivity,?_,?_,?_⟩
  · have hm : log d ≤ (log d)^5 := by
      simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ (5:ℕ))
    have hb : 1 + log d / 8 ≤ d ^ (1/80 : ℝ) := by linarith
    rw [error_identity hd, ← mul_div_assoc, div_le_iff₀ hr, mul_comm]
    exact mul_le_mul_of_nonneg_left hb hθ.le
  · linarith [herr T stop]
  · linarith [mul_le_mul_of_nonneg_left time (exp_pos a).le]

end
end CliqueFreePacking.Iteration
