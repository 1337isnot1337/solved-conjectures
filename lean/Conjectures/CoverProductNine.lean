import Conjectures.CoverProductNinePull
import Conjectures.CoverProductNineReplay

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem Blocks.nine (g : Blocks V M 3 1) (hv : V.card = 9) : False := by
  obtain ⟨N,h⟩ := g.normalized hv
  exact h.impossible

end
end CoverProduct
