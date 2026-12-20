import Conjectures.UlamMomentSingle

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}
    {u₀ v₀ : ℝ} {u v : Fin K → ℝ} {γ β : ℝ} {s : Sample n r}

theorem pick_sum (B : Fin n → Link n) (s : Sample n r) (σ : Move n) :
    (∑ x, pick B s σ x) = ((rows B).card:ℝ)⁻¹ * ∑ x ∈ rows B, factor (B x) s σ := by
  simp [pick,mul_sum]

theorem avg_pick (b : Budget A R r u₀ v₀ u v γ β) (hs : Ordered s) (i : Fin K) :
    slack K ≤ avg (fun σ => ∑ x, pick (R i) s σ x) := by
  simp only [pick_sum,avg_mul,avg_sum]
  have a : (0:ℝ) < (rows (R i)).card := by exact_mod_cast card_pos.mpr (b.active i)
  rw [le_inv_mul_iff₀ a]
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=rows (R i)) fun x h => mean_factor (b.regular i x h) (b.sparse i) hs

theorem first (b : Budget A R r u₀ v₀ u v γ β) :
    1/2 ≤ avg (fun ω => Total (live (r:=r) A) (localFactor R ω)) := by
  have step (s : Sample n r) : live A s * slack K ^ K ≤
      live A s * avg (fun ω => ∏ i, ∑ x, localFactor R ω s i x) := by
    by_cases hs : Ordered s
    · refine mul_le_mul_of_nonneg_left ?_ (live_nonneg _ _)
      rw [show (fun ω => ∏ i, ∑ x, localFactor R ω s i x) = (fun ω : Alignment n K =>
        ∏ i, (fun σ => ∑ x, pick (R i) s σ x) (ω i)) from rfl,
        avg_coords univ (fun i σ => ∑ x, pick (R i) s σ x)]
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (s:=univ) (fun _ _ => slack_pos K) (fun i _ => avg_pick b hs i)
    simp [live,hs]
  simp only [Total,avg_sum,avg_mul]
  refine (slack_power K).trans (le_trans ?_ (sum_le_sum (fun s _ => step s)))
  rw [← sum_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (live_mass b.initial b.small) (pow_nonneg (slack_pos _) _)

end
end Ulam.Moment
