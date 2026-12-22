import Conjectures.ABSSFlowRatio

/-! Each cut gets its capacity from the full rows or full columns after subtracting a small rectangle. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

open CliqueFreePacking

variable {V : Type} {X I A J : Finset V} {w : V → V → ℝ}

private theorem charge {s t m c p q : ℝ}
    (hm : 0 ≤ m) (hc : 0 ≤ c) (sub : s+t-m ≤ c)
    (bound : q ≤ 3/4*m*c) (supply : c*(9/10*m) ≤ q+p) :
    m/16*(s+t-m) ≤ p := by
  linarith [mul_le_mul_of_nonneg_left sub hm,mul_nonneg hm hc]

theorem cuts (size : X.card = I.card)
    (row : ∀ x ∈ X, 9/10*(X.card:ℝ) ≤ ∑ i ∈ I, w x i)
    (col : ∀ i ∈ I, 9/10*(X.card:ℝ) ≤ ∑ x ∈ X, w x i)
    (excess : ∀ i ∈ I, ∑ j ∈ I, max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0 ≤
      (X.card:ℝ)^2/100)
    (A : Finset V) (a : A ⊆ X) (J : Finset V) (j : J ⊆ I)
    (big : X.card < A.card + J.card) :
    (X.card:ℝ)/16 * ((A.card:ℝ) + J.card - X.card) ≤ mass w A J := by
  have ha := card_le_card a
  have hj := card_le_card j
  by_cases h : 2*J.card ≤ X.card
  · have small : (X \ A).card ≤ J.card := by rw [card_sdiff_of_subset a]; omega
    have bound := ratio excess sdiff_subset j small le_rfl h
    have full : (J.card:ℝ)*(9/10*X.card) ≤ mass w X J := by
      unfold mass
      rw [sum_comm]
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=J) (fun i hi => col i (j hi))
    have e : mass w (X \ A) J + mass w A J = mass w X J := sum_sdiff a
    exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith [(Nat.cast_le.mpr ha : (A.card:ℝ) ≤ X.card)])
      bound (e.symm ▸ full)
  · have small : (I \ J).card ≤ A.card := by rw [card_sdiff_of_subset j]; omega
    have short : 2*(I \ J).card ≤ X.card := by rw [card_sdiff_of_subset j]; omega
    have bound := ratio excess a sdiff_subset le_rfl small short
    have full : (A.card:ℝ)*(9/10*X.card) ≤ mass w A I := by
      simpa only [mass,sum_const,nsmul_eq_mul] using sum_le_sum (s:=A) (fun x hx => row x (a hx))
    have e : mass w A (I \ J) + mass w A J = mass w A I := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => sum_sdiff j)
    have jx : (J.card:ℝ) ≤ X.card := Nat.cast_le.mpr (hj.trans_eq size.symm)
    exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) bound (e.symm ▸ full)

end
end ABSS.Flow
