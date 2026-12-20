import Conjectures.FourierPairsWalk

/-! Combine the three cyclic scores, using symmetry only to identify the pair weights. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} (L : Finset G) (w : G → G → ℝ)

def matching (a b c d : G) := w a b*w c d + w a c*w b d + w a d*w b c

theorem score_bound (sym : ∀ a b, w a b = w b a) :
    3*((directed L w).card:ℝ)^2 ≤
      totalFour L (fun a b c d => if matching w a b c d ≠ 0 then 12 else 0) := by
  let f := walk w
  let g := fun a b c d => f a c d b
  let h := fun a b c d => g a c d b
  have second : totalFour L g = totalFour L f := cycle L f
  have third : totalFour L h = totalFour L g := cycle L g
  calc
    _ ≤ totalFour L f + totalFour L g + totalFour L h := by
      rw [third,second]
      unfold f
      linarith only [walk_bound L w]
    _ ≤ _ := by
      rw [← total_add,← total_add]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
        sum_le_sum fun d _ => ?_
      refine le_trans ?_ (mark_bound (w a b*w c d) (w a c*w b d) (w a d*w b c))
      dsimp only [h,g,f,walk,oneMark,mark]
      rw [sym d b,sym c b,sym d c]
      exact le_of_eq (by ring)

end
end FourierDim
