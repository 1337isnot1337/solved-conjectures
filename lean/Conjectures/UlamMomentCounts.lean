import Conjectures.UlamMomentNormalize

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}
    {u₀ v₀ : ℝ} {u v : Fin K → ℝ} {γ β : ℝ}

theorem count_patterns (m : Limits A u₀ v₀)
    (F : Sample n r → Sample n r → ℝ) (B : Pattern r → ℝ)
    (pos : ∀ p, 0 ≤ B p)
    (bound : ∀ s t, Ordered s → Ordered t → ∀ p, Exact p s t → F s t ≤ B p) :
    ∑ s, ∑ t, (live A s * live A t) * F s t ≤
      ∑ p ∈ univ.filter Proper, weight u₀ v₀ u₀ p * B p := by
  let f (s t : Sample n r) (p : Pattern r) :=
    ((draw A s*draw A t)*(if Exact p s t then 1 else 0))*B p
  let P := univ.filter (Proper (r:=r))
  have nn (s t p) : 0 ≤ f s t p := mul_nonneg
    (mul_nonneg (mul_nonneg (draw_nonneg _ _) (draw_nonneg _ _))
      (by split <;> norm_num)) (pos p)
  have one (s t) : (live A s * live A t) * F s t ≤ ∑ p ∈ P, f s t p := by
    by_cases hs : Ordered s
    · by_cases ht : Ordered t
      · have e := record_exact hs t
        refine le_trans ?_ (single_le_sum (fun p _ => nn s t p)
          (show record s t ∈ P from mem_filter.mpr ⟨mem_univ _,e.proper ht⟩))
        simp only [live,ite_eq_left hs,ite_eq_left ht,f,ite_eq_left e,mul_one]
        exact mul_le_mul_of_nonneg_left (bound s t hs ht _ e)
          (mul_nonneg (draw_nonneg _ _) (draw_nonneg _ _))
      simp only [live,ite_eq_right ht,mul_zero,zero_mul]
      exact sum_nonneg fun p _ => nn s t p
    simp only [live,ite_eq_right hs,zero_mul]
    exact sum_nonneg fun p _ => nn s t p
  refine (sum_le_sum (fun s _ => sum_le_sum (fun t _ => one s t))).trans ?_
  have swap (s) : ∑ t, ∑ p ∈ P, f s t p = ∑ p ∈ P, ∑ t, f s t p := sum_comm
  simp only [swap]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (corr_le m.live m p) (pos p))
  simp only [corr,sum_mul,f]

theorem cost_identity (n : ℕ) (p : Pattern r) (u₀ v₀ γ : ℝ) (u v : Fin K → ℝ) :
    let U := (n:ℝ)^(2*K)*u₀*∏ i, u i
    let V := (n:ℝ)^K*v₀*∏ i, v i
    weight u₀ v₀ u₀ p * ((∏ i, rowCost n p u v i) * γ^crosses p) =
      4^K * weight U V (U*γ) p := by
  dsimp only
  have e : ((n:ℝ)^points p)^K =
      ((n:ℝ)^(2*K))^copies p * ((n:ℝ)^K)^singles p * ((n:ℝ)^(2*K))^crosses p := by
    simp only [← pow_mul,← pow_add]
    congr 1
    unfold points
    ring
  simp only [rowCost,weight,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow,e,
    mul_pow]
  ring

end
end Ulam.Moment
