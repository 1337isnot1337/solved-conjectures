import Conjectures.GrinshpanPay
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}


variable {b : ℕ → ℝ} {j : ℕ}

def multiplier (a : Parameters) (j : ℕ) :=
  2 * a.d j * a.e j * a.h j / (a.d j + a.e j)^2

def size (a : Parameters) (z : ℕ → ℂ) (j : ℕ) :=
  (a.d j + a.e j) / a.e j * ‖z j‖

theorem debit_eq (h : a.d j = a.e j + 2) :
    debit a z j = multiplier a j * size a z j ^ 2 := by
  have he := a.ep j
  have hd := a.dp j
  unfold debit multiplier size
  field_simp
  rw [h]
  ring

/-- At a derivative index the five comparison terms are bounded separately.
The sums of the two Cauchy factors encode (17) and the share of the
available terms assigned to this index. -/
structure Comparison (a : Parameters) (r z v : ℕ → ℂ) (b : ℕ → ℝ) (j : ℕ)
    (x f g : Fin 5 → ℝ) : Prop where
  bound : size a z j ≤ ∑ i, x i
  pos : ∀ i, 0 ≤ f i ∧ 0 ≤ g i
  component : ∀ i, x i ^ 2 ≤ f i * g i
  test : multiplier a j * (∑ i, f i) ≤ 1
  budget : (∑ i, g i) ≤ b j +
    ((income a r z v j - b j) + (income a r z v (j+1) - b (j+1))) / 2

theorem payment (hp : ∀ j ≤ m, 0 ≤ b j ∧ b j ≤ income a r z v j)
    (hd : ∀ j < m, a.d j = a.e j + 2)
    (hc : ∀ j < m, ∃ x f g, Comparison a r z v b j x f g) :
    Payment a r z v b m := by
  refine ⟨hp,fun j hj => ?_⟩
  obtain ⟨x,f,g,h⟩ := hc j hj
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=x) (f:=f) (g:=g) univ
    (fun i _ => (h.pos i).1) (fun i _ => (h.pos i).2) (fun i _ => h.component i)
  have he := a.ep j
  have hh := a.hp j
  have ha := a.dp j
  have hM : 0 ≤ multiplier a j := by unfold multiplier; positivity
  have hN : 0 ≤ size a z j := by unfold size; positivity
  rw [debit_eq (hd j hj)]
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hN h.bound 2).trans hs) hM).trans ?_
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (sum_nonneg fun i _ => (h.pos i).2) h.test).trans h.budget

end
end Grinshpan.Flow
