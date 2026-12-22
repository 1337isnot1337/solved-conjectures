import Conjectures.Erdos1032Vertex
import Mathlib.Data.Fintype.BigOperators

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

def blockCount := Fintype.card Copy * Fintype.card Pad

def panelCount := Fintype.card Copy * Fintype.card Box

theorem core_size (H : ℕ) : Fintype.card (Core H) = blockCount * H := by
  unfold Core blockCount
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin H,mul_assoc]

theorem panel_size (H R m : ℕ) : Fintype.card (Panel H R m) = panelCount * H * R * m := by
  unfold Panel panelCount
  rw [Fintype.card_prod Copy _,Fintype.card_prod Box _,Fintype.card_prod (Fin H) _,
    Fintype.card_prod (Fin R) _,Fintype.card_fin H,Fintype.card_fin R,Fintype.card_fin m]
  simp only [mul_assoc]

theorem flex_size (w : Width H m) : Fintype.card (Flex w) = ∑ i, w.size i := by
  unfold Flex
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => Fintype.card_fin _

theorem vertex_size (k R : ℕ) (w : Width H m) :
    Fintype.card (Vertex k R w) =
      Fintype.card (Lamp k) + ((panelCount * H * R * m + panelCount * H * R * m) +
        ((∑ i, w.size i) + blockCount * H * m)) := by
  unfold Vertex
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
    panel_size,flex_size,Fintype.card_prod (Core H) (Fin m),core_size,Fintype.card_fin]

end
end Erdos1032
