import Conjectures.CageEnergyPoint
import Conjectures.CageEnergySquare

/-! A finite energy estimate that permits deletion of arbitrary pairs. -/
namespace MooreGap.Cage.Energy
open Finset
open scoped ComplexConjugate
noncomputable section

variable {X : Type} [Fintype X]

theorem pairs_add (w : X → ℝ) (f g : X → X → ℝ) :
    pairs w (fun i j => f i j + g i j) = pairs w f + pairs w g := by
  simp only [pairs,mul_add,sum_add_distrib]

theorem pairs_scale (w : X → ℝ) (c : ℝ) (f : X → X → ℝ) :
    pairs w (fun i j => c * f i j) = c * pairs w f := by
  simp only [pairs,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem bound {z r : ℝ} (hz : 1 ≤ z) (hr : 0 < r) (hr' : r < 1)
    (w x : X → ℝ) (keep : X → X → Prop) [DecidableRel keep]
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ 2 * Real.sqrt z)
    (hne : ∀ i j, keep i j → x i ≠ x j) :
    pairs w (fun i j => if keep i j then Real.log |x i - x j| else 0) ≤
      (∑ i, w i)^2 * (Real.log z / 2 - Real.log r) -
      r^2 * (∑ i, w i * mode z (x i))^2 -
      2 * Real.log (1-r) * pairs w (fun i j => if keep i j then 0 else 1) := by
  have zp : 0 < z := by linarith only [hz]
  choose u hu a b using fun i => lift zp (hx i)
  let f := fun i j => damped r (u i) (u j)
  let g := fun i j => if keep i j then (0:ℝ) else 1
  let c := Real.log z / 2 - Real.log r
  have at_pair : ∀ i j, (if keep i j then Real.log |x i-x j| else 0) ≤
      c + f i j - 2*Real.log (1-r) * g i j := by
    intro i j
    unfold c f g
    by_cases h : keep i j
    · rw [ite_eq_left h,ite_eq_left h,mul_zero,sub_zero]
      exact pair_log zp hr hr' (hu i) (hu j) (a i) (a j) (hne i j h)
    · rw [ite_eq_right h,ite_eq_right h,mul_one]
      exact omitted hz hr hr' (hu i) (hu j)
  have energy := damped_mean hw hu hr hr'
  simp only [b,neg_mul] at energy
  refine (pairs_mono hw at_pair).trans ?_
  rw [pairs_sub,pairs_add,pairs_const,pairs_scale]
  refine sub_le_sub ?_ le_rfl
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl energy

end
end MooreGap.Cage.Energy
