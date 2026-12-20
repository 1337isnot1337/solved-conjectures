import Conjectures.PathPairSample
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The number of access requests at a fixed port is a sum of
independent indicators, including repeated requests from one vertex. -/

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq X] {r D : ℕ}

omit [Fintype X] in
@[simp] theorem mem_excluded {L : V → Fin r → X} {v : V} :
    v ∈ excluded L D ↔ ∃ j, D < visits L (L v j) := by
  simp [excluded]

theorem one_entry (x : X) :
    avg (fun y : X => exp (if y = x then 1 else 0)) ≤ exp (2/(Fintype.card X:ℝ)) := by
  have _ : Nonempty X := ⟨x⟩
  have h : (0:ℝ) < Fintype.card X := by positivity
  have he (y : X) : exp (if y = x then 1 else 0) =
      (if y = x then exp 1 - 1 else 0) + 1 := by
    by_cases hy : y = x <;> simp [hy]
  simp only [he,avg_add,avg_const]
  refine le_trans ?_ (add_one_le_exp _)
  rw [avg_eq]
  simp only [sum_ite_eq',mem_univ,ite_true]
  exact add_le_add (by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [exp_one_lt_three]) h.le) le_rfl

theorem port_mgf [DecidableEq V] [Nonempty X]
    (mean : 8*(Fintype.card V:ℝ)*r ≤ D*(Fintype.card X:ℝ)) (x : X) :
    avg (fun L : V → Fin r → X => exp (visits L x:ℝ)) ≤ exp ((D:ℝ)/4) := by
  let A := V × Fin r
  let f (_ : A) (y : X) := exp (if y = x then 1 else 0)
  have eq (w : V × Fin r → X) :
      exp (visits (Equiv.curry V (Fin r) X w) x:ℝ) = ∏ i, f i (w i) := by
    unfold f
    rw [← exp_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [← avg_equiv (Equiv.curry V (Fin r) X),show
    (fun w => exp (visits (Equiv.curry V (Fin r) X w) x:ℝ)) =
      (fun w => ∏ i, f i (w i)) from funext eq,avg_coords univ f]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (uni_nonneg _) (exp_pos _).le) (fun _ _ => one_entry x)).trans ?_
  rw [prod_const,← exp_nat_mul,exp_le_exp,card_univ]
  unfold A
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have h : (0:ℝ) < Fintype.card X := by positivity
  field_simp
  linarith

end
end PathPair.Price
