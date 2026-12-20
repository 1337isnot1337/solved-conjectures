import Conjectures.ABSSLabelBlock

/-! One collection of neighboring positions suffices by charging each positive multiplicity at most C. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}

theorem load_le (r : Rows S g b C e) (budget : Budget B d Q p K b C)
    {ω : V → V → V} (live : Live S ω) (z : V) :
    load S g z ω ≤ (C*(2*b))*total S g b z ω := by
  unfold total load
  rw [← sum_fiberwise (selected S g z) g,mul_sum]
  apply sum_le_sum
  intro t _
  by_cases h : touches S g z t
  · have same : (selected S g z).filter (fun y => g y = t) = Y S g t := by
      ext y
      simp only [selected,mem_filter,Y,mem_fiber]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by rwa [a.2]⟩,a.2⟩⟩
    rw [same,mul_assoc C]
    rw [← label_count r budget.pb live]
    exact mul_le_mul_of_nonneg_right (r.pairs_le z t) (Nat.cast_nonneg _)
  have zero : pairs G.R (Y S g z) (Y S g t) = 0 := Nat.eq_zero_of_not_pos h
  rw [zero,Nat.cast_zero,zero_mul]
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one budget.c1
  have bp := budget.pb
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => (score_unit r bp _ _ _).1)

def level (b C K : ℝ) := b/(400000*C*K^2)

theorem load_ok (r : Rows S g b C e) (budget : Budget B d Q p K b C)
    {ω : V → V → V} (live : Live S ω) (z : V)
    (bound : total S g b z ω ≤ 2*level b C K) :
    load S g z ω ≤ b^2/(100000*K^2) := by
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one budget.c1
  have kp : 0 < K := lt_of_lt_of_le zero_lt_one budget.k1
  have bp := budget.pb
  refine ((load_le r budget live z).trans
    (mul_le_mul_of_nonneg_left bound (by positivity))).trans_eq ?_
  unfold level
  field_simp
  ring

end
end ABSS.Label
