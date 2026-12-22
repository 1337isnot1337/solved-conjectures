import Conjectures.Erdos1032ScaleAddress
import Conjectures.Erdos1032ScaleItems
import Conjectures.Erdos1032ScalePower

/-! Half the slots suffice for the output vertices. The other half allows an extra row per batch. -/

namespace Erdos1032.Scale
open Finset
open scoped Classical
noncomputable section

variable {u h D F R L : ℕ}

theorem enough (ph : 1 ≤ h) (small : u ≤ h) (wide : D*h ≤ 2^u)
    (lf : 2*L ≤ D) (ff : 6*F ≤ D) (cols : 4*F ≤ R) :
    L*(u+h) ≤ 2^u ∧
    F*(u+h+1)*(R*2^h) + F*(2*2^(u+h)) ≤ 2^u*(R*2^h) := by
  have a : 2*(F*(u+h+1)) ≤ 2^u := calc
    _ ≤ 2*(F*(3*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 6*F*h := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ff).trans wide
  have b := Nat.mul_le_mul_right (R*2^h) a
  rw [mul_assoc 2] at b
  have c : 2*(F*(2*2^(u+h))) ≤ 2^u*(R*2^h) := calc
    _ = 2^u*(4*F*2^h) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cols)
  refine ⟨?_,by omega⟩
  calc
    _ ≤ L*(2*h) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*L*h := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ lf).trans wide

theorem fits (ph : 1 ≤ h) (small : u ≤ h) (wide : D*h ≤ 2^u)
    (lf : 2*Fintype.card (Lamp 1) ≤ D)
    (ff : 6*Fintype.card (Family × Job) ≤ D)
    (cols : 4*Fintype.card (Family × Job) ≤ R) :
    Fintype.card (Lamp (u+h)) ≤ 2^u ∧
      Fintype.card (Batch (u+h)) * (R*2^h) +
        (∑ b : Batch (u+h), Fintype.card (Items b)) ≤ 2^u*(R*2^h) := by
  rw [lamps,batches]
  obtain ⟨a,b⟩ := enough ph small wide lf ff cols
  exact ⟨a,(Nat.add_le_add_left (items (u+h)) _).trans b⟩

end
end Erdos1032.Scale
