import Conjectures.MooreSeriesCore

/-! A single bound on the remainders works for all five centers. -/

namespace MooreGap.Series
open Roots Finset Filter
open scoped Topology
noncomputable section

def cap : ℝ := 2 + ∑ i : Fin 5, |residue i 0|

theorem cap_two : 2 ≤ cap := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem controlled :
    ∀ᶠ t : ℝ in atTop, ∀ i : Fin 5, |residue i t⁻¹| ≤ cap ∧ |offset i t⁻¹| ≤ 2 := by
  apply eventually_all.mpr
  intro i
  have lim : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have left : |residue i 0| < cap := by
    unfold cap
    linarith only [single_le_sum (f := fun j : Fin 5 => |residue j 0|)
      (fun j _ => abs_nonneg _) (mem_univ i)]
  have right : |offset i 0| < 2 := by
    simp only [offset,displacement,zero_mul,add_zero,abs_neg,abs_of_pos (weight_pos i)]
    rw [weight_eq,W]
    nlinarith only [sq_nonneg (alpha i)]
  have a := ((residue_cont i).abs.tendsto 0).comp lim
  have b := ((offset_cont i).abs.tendsto 0).comp lim
  filter_upwards [a.eventually (gt_mem_nhds left), b.eventually (gt_mem_nhds right)] with t x y
  exact ⟨x.le,y.le⟩

def trialCenter (i : Fin 5) (t : ℝ) := alpha i + t⁻¹*offset i t⁻¹

theorem near_center {t : ℝ} (i : Fin 5) (pos : 0 < t) (bound : |offset i t⁻¹| ≤ 2) :
    Near i t (trialCenter i t) := by
  rwa [Near,trialCenter,add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]

theorem at_center {t : ℝ} (i : Fin 5) (pos : 0 < t) (bound : |residue i t⁻¹| ≤ cap) :
    |value 5 t (trialCenter i t)| ≤ cap/t^3 := by
  have eq : p 5 (trialCenter i t) + t⁻¹*p 4 (trialCenter i t) = t⁻¹^4*residue i t⁻¹ := equation i t⁻¹
  have exact_value : value 5 t (trialCenter i t) = residue i t⁻¹ / t^3 := calc
    _ = t * (p 5 (trialCenter i t) + t⁻¹*p 4 (trialCenter i t)) := by
      rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ pos.ne',one_mul]
      rfl
    _ = _ := by rw [eq]; field_simp
  rw [exact_value,abs_div,abs_of_pos (pow_pos pos _)]
  exact div_le_div_of_nonneg_right bound (by positivity)

end
end MooreGap.Series
