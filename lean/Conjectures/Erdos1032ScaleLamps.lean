import Conjectures.Erdos1032ScaleWord

/-! The number of control vertices is exactly linear in the digit count. The coefficient is fixed before choosing the scale. -/

namespace Erdos1032.Scale
open Finset
open scoped Classical
noncomputable section

open Table

private theorem product_card (A B : Type) [Fintype A] [Fintype B] (k : ℕ) :
    Fintype.card (A × (Bool × Fin k) × B) =
      Fintype.card (A × (Bool × Fin 1) × B) * k := by
  simp only [Fintype.card_prod,Fintype.card_fin,mul_one]
  ring

theorem lamps (k : ℕ) : Fintype.card (Lamp k) = Fintype.card (Lamp 1) * k :=
  product_card Copy ((Copy → Fin 3) × (Mode → Bool → Fin 3)) k

theorem batches (k : ℕ) : Fintype.card (Batch k) = Fintype.card (Family × Job) * (k+1) := by
  change Fintype.card ((Family × Job) × Fin (k+1)) = _
  rw [Fintype.card_prod,Fintype.card_fin]

end
end Erdos1032.Scale
