import Conjectures.CliqueFreePackingSharpCritical

/-! The final graph still uses the old support when a neighbor
sum is tested. For cells in a line, trimming keeps that entire sum. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

open Real Asymptotics Filter
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {b : B} {z : Fin k ⊕ V}
    {f : Weights B k V} {p η e d : ℝ}

theorem final_loss : (fun d : ℝ => 8 / (log d)^3) =o[atTop] fun d => 1 / log d := by
  simpa only [← mul_div_assoc,show (2:ℝ)*4=8 by norm_num] using terminal_loss.const_mul_left 2

namespace Supplied
variable (s : Supplied D f p η e) (l : Live D f p η)
include s l

theorem light (hd : 0 < d) (hl : 1000 ≤ log d) (hp : p ≤ 1 / (log d)^4)
    (i : Cell B k V) (hi : f.x i ≤ d^(-η)) : d^η * scaled D 1 f.w i ≤ 1 := by
  have h₁ : (1000:ℝ)^4 ≤ (log d)^4 := pow_le_pow_left₀ (by norm_num) hl 4
  have h₂ : 4*p ≤ 1 := by
    have h₃ := one_div_le_one_div_of_le (by norm_num : 0 < (1000:ℝ)^4) h₁
    linarith only [hp,h₃]
  have h₄ := (s.weight l i).2.trans ((mul_le_of_le_one_left (l.nn i) h₂).trans hi)
  refine (mul_le_mul_of_nonneg_left h₄ (Real.rpow_nonneg hd.le η)).trans_eq ?_
  rw [Real.rpow_neg hd.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hd η).ne']

theorem exposure_bound (hl : 0 < log d) (hp : p ≤ 1 / (log d)^4) (hp' : 0 < p)
    (hz : z ∈ sites D b) (up : ∑ i ∈ line D b z, f.u b z i ≤ 1+η/40)
    (bound : ∀ i, mass f.x (trimmed G D i) ≤ log d) :
    exposure (scaled D 1 f.w) (conflicts G D (closed G D)) (line D b z) ≤ 8/(log d)^3 := by
  have hm (i : Cell B k V) (hi : i ∈ line D b z) :
      ∑ j ∈ conflicts G D (closed G D) i, scaled D 1 f.w j ≤ 4*p*log d := by
    have a := bound i
    rw [trimmed,ite_eq_left (line_active hi)] at a
    refine (sum_le_sum (s:=conflicts G D (closed G D) i) fun j _ =>
      (s.weight l j).2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  calc
    _ ≤ ∑ i ∈ line D b z, scaled D 1 f.w i * (4*p*log d) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (s.weight l i).1
    _ ≤ 2*(4*p*log d) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (s.total l hz up) (by positivity)
    _ ≤ 2*(4*(1/(log d)^4)*log d) := by gcongr
    _ = 8/(log d)^3 := by field_simp; ring

end Supplied
end
end CliqueFreePacking.Sharp
