import Conjectures.UlamEmbedBase

namespace Ulam.Embed
open Finset Function PCF
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [Nonempty W]

theorem prob_two (x y : V) (h : x ≠ y) (E F : W → Prop) :
    prob (fun w : V → W => E (w x) ∧ F (w y)) = prob E * prob F := by
  rw [← prob_coord x E,← prob_coord y F]
  apply prob_separate (S:={x})
  · intro u v hu
    simp only [hu x (mem_singleton_self _)]
  · intro u v hu
    rw [hu y (by simp [h.symm])]

theorem prob_three (x y z : V) (h : x ≠ y) (g : x ≠ z) (k : y ≠ z)
    (E F G : W → Prop) :
    prob (fun w : V → W => E (w x) ∧ F (w y) ∧ G (w z)) =
      prob E * (prob F * prob G) := by
  rw [← prob_coord x E,← prob_two y z k F G]
  apply prob_separate (S:={x})
  · intro u v hu
    simp only [hu x (mem_singleton_self _)]
  · intro u v hu
    rw [hu y (by simp [h.symm]),hu z (by simp [g.symm])]

omit [Nonempty W] in
theorem prob_mem (T : Finset W) :
    prob (fun x => x ∈ T) = T.card / (Fintype.card W:ℝ) := by
  rw [prob,avg_eq,div_eq_inv_mul]
  congr 1
  calc
    _ = ∑ x, if x ∈ T then (1:ℝ) else 0 := by
      exact sum_congr rfl fun x _ => by by_cases hx : x ∈ T <;> simp [hx]
    _ = _ := by simp

end
end Ulam.Embed
