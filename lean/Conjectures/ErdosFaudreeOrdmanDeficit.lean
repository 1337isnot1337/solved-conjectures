import Conjectures.ErdosFaudreeOrdmanIntegral
import Conjectures.ErdosFaudreeOrdmanTransfer

/-! A separable lower bound h(i) h(j) on the required edge loads
controls the total loss, even for types of limiting mass zero.
Each floor operation loses less than one copy per occurrence. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset
open scoped Classical
noncomputable section

variable {V A : Type} [Fintype A] [LinearOrder V]

def round (w : A → ℝ) (p : ℕ) (a : A) := ⌊(p:ℝ)*w a⌋₊

theorem floor_sum (w : A → ℝ) (p : ℕ) (hw : ∀ a, 0 ≤ w a) (s : Finset A) :
    (∑ a ∈ s, (round w p a:ℝ)) ≤ (p:ℝ) * ∑ a ∈ s, w a ∧
    (p:ℝ) * (∑ a ∈ s, w a) ≤ (∑ a ∈ s, (round w p a:ℝ)) + Fintype.card A := by
  rw [mul_sum]
  refine ⟨sum_le_sum fun a _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw a)),?_⟩
  calc
    _ ≤ ∑ a ∈ s, ((round w p a:ℝ)+1) := sum_le_sum fun a _ => (Nat.lt_floor_add_one _).le
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add_right (by exact_mod_cast card_le_univ s) _

omit [LinearOrder V] in
theorem rounded_le (K : A → Finset V) (w : A → ℝ) (p : ℕ) (hw : ∀ a, 0 ≤ w a) (i j : V)
    (high : (∑ a ∈ fibre K i j, w a) ≤ 1) : count K (round w p) i j ≤ p := by
  have h := (floor_sum w p hw (fibre K i j)).1.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg p) high)
  unfold count
  exact_mod_cast h

variable [Fintype V]

omit [Fintype V] in
theorem missing_bound (R : V → V → Prop) (K : A → Finset V) (w : A → ℝ) (p : ℕ)
    (hw : ∀ a, 0 ≤ w a) (h : V → ℝ) (box : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (load : ∀ i j, i ≠ j → R i j → (∑ a ∈ fibre K i j, w a) ∈ Set.Icc (h i * h j) 1)
    (i j : V) :
    (missing R K (round w p) p (i,j):ℝ) ≤
      p*(1 - h i * h j) + (Fintype.card A:ℝ) := by
  by_cases edge : i < j ∧ R i j
  · obtain ⟨lo,hi⟩ := load i j edge.1.ne edge.2
    have b := rounded_le K w p hw i j hi
    have t := (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg p)).trans
      (floor_sum w p hw (fibre K i j)).2
    simp only [missing,ite_eq_left edge]
    rw [Nat.cast_sub b,count,Nat.cast_sum]
    linarith
  simp only [missing,ite_eq_right edge,Nat.cast_zero]
  have le := (mul_le_of_le_one_right (box i).1 (box j).2).trans (box i).2
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr le)) (Nat.cast_nonneg _)

theorem total_loss (R : V → V → Prop) (K : A → Finset V) (w : A → ℝ) (p : ℕ)
    (hw : ∀ a, 0 ≤ w a) (h : V → ℝ) (box : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (load : ∀ i j, i ≠ j → R i j → (∑ a ∈ fibre K i j, w a) ∈ Set.Icc (h i * h j) 1) :
    (∑ e, (missing R K (round w p) p e:ℝ)) ≤
      p*((Fintype.card V:ℝ)^2 - (∑ i, h i)^2) + (Fintype.card V:ℝ)^2 * Fintype.card A := by
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => missing_bound R K w p hw h box load i j).trans
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end ErdosFaudreeOrdmanRectangle.Lift
