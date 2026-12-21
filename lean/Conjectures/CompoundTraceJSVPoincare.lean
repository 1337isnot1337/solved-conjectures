import Conjectures.CompoundTraceJSVLabels

/-!
# Polynomial Poincaré inequality for the matching walk

The walk uses only insertions, deletions and slides that leave the
unmatched row fixed. The comparison goes via an independent perfect
matching, paying for each endpoint separately.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset
noncomputable section

def relaxation (n : ℕ) := 4*transferFactor n + 1

namespace Balanced

variable {n : ℕ} {M : Input n} {H : Holes n} (b : Balanced M H) (g : State n → ℝ)
include b

private theorem compare_pair (s t : State n) :
    total M * (activity M H s * activity M H t * (g s - g t)^2) ≤
      2 * ((activity M H s * deviation M g s) * activity M H t +
           activity M H s * (activity M H t * deviation M g t)) := by
  have e : total M * (g s - g t)^2 ≤ 2 * deviation M g s + 2 * deviation M g t := by
    unfold total deviation
    rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    have h := mul_le_mul_of_nonneg_left (through (g s) (g (none,σ)) (g t)) (b.full_pos σ).le
    rw [sub_sq_comm (g (none,σ))] at h
    linarith only [h]
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left e (mul_nonneg (b.activity_pos _).le
    (b.activity_pos _).le)).trans_eq ?_
  ring

theorem unnormalized :
    ∑ s, ∑ t, activity M H s * activity M H t * (g s - g t)^2 ≤
      (relaxation n:ℝ) * mass M H * energy M H g := by
  apply le_of_mul_le_mul_left _ b.total_pos
  have h := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ) fun t _ =>
    b.compare_pair g s t
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at h
  let v := ∑ s, activity M H s * deviation M g s
  change _ ≤ 2 * (v * mass M H + mass M H * v) at h
  have hm := b.mass_pos
  have ht := b.total_pos
  have he := b.energy_nn g
  refine h.trans ?_
  calc
    _ = 4 * mass M H * v := by ring
    _ ≤ 4 * mass M H * ((transferFactor n:ℝ) * total M * energy M H g) :=
      mul_le_mul_of_nonneg_left (b.transfer g) (by positivity)
    _ ≤ _ := by
      unfold relaxation
      push_cast
      linarith only [mul_nonneg (mul_nonneg ht.le hm.le) he]

theorem poincare : b.chain.Poincare (relaxation n) := by
  intro f
  have h : ∑ s, ∑ t, b.chain.μ s * b.chain.μ t * (f s - f t)^2 =
      (∑ s, ∑ t, activity M H s * activity M H t * (f s - f t)^2) / (mass M H * mass M H) := by
    simp only [chain,div_mul_div_comm]
    simp only [div_mul_eq_mul_div,sum_div]
  rw [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.compare_energy f) (Nat.cast_nonneg _))
  have hm := b.mass_pos
  refine (div_le_div_of_nonneg_right (b.unnormalized f) (by positivity : 0 ≤ mass M H * mass M H))
    |>.trans_eq ?_
  field_simp

end Balanced
end
end CompoundTrace.RandomTape.JSV
