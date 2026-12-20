import Conjectures.UlamMomentCounts

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}
    {u₀ v₀ : ℝ} {u v : Fin K → ℝ} {γ β : ℝ}

theorem expanded_second (A : Link n) (R : Fin K → Fin n → Link n) (r : ℕ) :
    avg (fun ω => (Total (live (r:=r) A) (localFactor R ω)) ^ 2) =
      ∑ s : Sample n r, ∑ t, (live A s * live A t) * pairs R s t := by
  simp only [total_sq,avg_sum,avg_mul,pairs_eq]

theorem expanded_marginal (A : Link n) (R : Fin K → Fin n → Link n) (r : ℕ) (l : Fin K) :
    ((rows (R l)).card:ℝ) * avg (fun ω => ∑ x,
      (Marginal (live (r:=r) A) (localFactor R ω) l x)^2) =
      ∑ s : Sample n r, ∑ t, (live A s * live A t) * charge R s t l := by
  simp only [marginal_sq,avg_sum,mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [mul_assoc (live A s * live A t),avg_mul]
  rw [mul_left_comm,charge_eq]

theorem Budget.second (b : Budget A R r u₀ v₀ u v γ β) :
    let U := (n:ℝ)^(2*K)*u₀*∏ i, u i
    let V := (n:ℝ)^K*v₀*∏ i, v i
    avg (fun ω => (Total (live (r:=r) A) (localFactor R ω)) ^ 2) ≤
      4^K * H₁ r U V (U*γ) β := by
  dsimp only
  rw [expanded_second]
  let B (p : Pattern r) := (∏ i, rowCost n p u v i) * (relief β p * γ^crosses p)
  have pos (p : Pattern r) : 0 ≤ B p := by
    have hr : 0 ≤ relief β p := by unfold relief; split <;> first | exact b.rate | norm_num
    exact mul_nonneg (prod_nonneg fun i _ => b.row_nn p i)
      (mul_nonneg hr (pow_nonneg b.gain _))
  refine (count_patterns b.initial (pairs R) B pos
    (fun _ _ hs ht _ e => b.pairs_le hs ht e)).trans ?_
  rw [H₁,mul_sum]
  refine le_of_eq (sum_congr rfl ?_)
  intro p _
  calc
    _ = relief β p * (weight u₀ v₀ u₀ p *
        ((∏ i, rowCost n p u v i) * γ^crosses p)) := by unfold B; ring
    _ = _ := by unfold relief; rw [cost_identity,mul_left_comm]

theorem Budget.marginal (b : Budget A R r u₀ v₀ u v γ β) (l : Fin K) :
    let U := (n:ℝ)^(2*K)*u₀*∏ i, u i
    let V := (n:ℝ)^K*v₀*∏ i, v i
    avg (fun ω => ∑ x, (Marginal (live (r:=r) A) (localFactor R ω) l x)^2) ≤
      4^K * H₀ r U V (U*γ) / (rows (R l)).card := by
  dsimp only
  have hc : (0:ℝ) < (rows (R l)).card := by exact_mod_cast card_pos.mpr (b.active l)
  rw [le_div_iff₀ hc,mul_comm,expanded_marginal]
  let B (p : Pattern r) := (∏ i, rowCost n p u v i) * γ^crosses p
  have pos (p : Pattern r) : 0 ≤ B p :=
    mul_nonneg (prod_nonneg fun i _ => b.row_nn p i) (pow_nonneg b.gain _)
  refine (count_patterns b.initial (fun s t => charge R s t l) B pos
    (fun _ _ hs ht _ e => b.charge_le hs ht e l)).trans ?_
  rw [H₀,mul_sum]
  exact le_of_eq (sum_congr rfl fun p _ => cost_identity n p u₀ v₀ γ u v)

end
end Ulam.Moment
