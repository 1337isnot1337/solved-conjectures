import Conjectures.ABSSRejectPotential

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

omit [DecidableEq V] in
theorem score_mean (P : V → V → ℝ) (L : Cell V → Cell V → Prop)
    (U : Finset (Cell V)) (θ : ℝ) :
    ∑ z, avg (prop P θ z) (score P L U z) =
      ∑ a ∈ U, P a.1 a.2 * (θ * risk P (L a)) := by
  have eq (z : V) : avg (prop P θ z) (score P L U z) =
      ∑ a ∈ U, P a.1 a.2 * chance (prop P θ z) (hit P (L a) z) := by
    unfold score
    rw [avg_sum _ U (fun a o => if hit P (L a) z o then P a.1 a.2 else 0)]
    exact sum_congr rfl fun a _ => avg_indicator _ _ _
  simp only [eq]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,hits_total]

omit [DecidableEq V] in
theorem score_charge (hp : ∀ z i, 0 ≤ P z i) (ht : 0 ≤ θ)
    (hu : risk P (fun a => a ∈ U) ≤ u)
    (hL : ∀ a : Cell V, P a.1 a.2 ≠ 0 → risk P (L a) ≤ H)
    (hH : 0 ≤ H) :
    ∑ z, avg (prop P θ z) (score P L U z) ≤ θ*u*H := by
  rw [score_mean]
  refine le_trans (b:=∑ a ∈ U, P a.1 a.2 * (θ * H)) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    by_cases e : P a.1 a.2 = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL a e) ht) (hp _ _)
  rw [← sum_mul,← risk_set]
  exact (mul_le_mul_of_nonneg_right hu (mul_nonneg ht hH)).trans_eq (by ring)

theorem target_tail
    (hp : ∀ z i, 0 ≤ P z i) (hr : ∀ z, ∑ i, P z i ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (symm : ∀ ⦃a c⦄, L a c → L c a) (hu : risk P (fun a => a ∈ U) ≤ u)
    (hL : ∀ a : Cell V, P a.1 a.2 ≠ 0 → risk P (L a) ≤ H)
    (hH : 0 < H) :
    chance (law (prop P θ)) (fun y => 2*(θ*u*H) ≤ risk P (target P L U y)) ≤ exp (-(θ*u)/4) := by
  have pos := positive hp hr ht ht'
  have ch := linear_tail pos (prop_sum P θ) (score_nonneg hp L U)
    (score_bound hp symm hL hH.le U) (score_charge hp ht hu hL hH.le) hH
  refine (chance_mono (law_nonneg pos) (fun y hy => le_trans hy
    (target_bound hp L U y))).trans (ch.trans_eq ?_)
  exact congrArg exp (by field_simp)

end
end ABSS.Reject
