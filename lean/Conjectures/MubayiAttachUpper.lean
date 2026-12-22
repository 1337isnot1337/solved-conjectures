import Conjectures.MubayiEight

/-! Equalizing the singleton part weights can only improve the cone
objective. -/
namespace LiuMubayiNonjump.Canopy
open Finset

variable {n : ℕ} {R : Rooted} {z : ℝ} {x : Option (Fin n) → ℝ}
    {w : ∀ i, (eight n R i).V → ℝ}

theorem eight_upper {T : Tree} (hn : 0 < n) (h : Realizes T R)
    (q : Valid (eight n R) z x w) :
    ∃ t p, z+x none ≤ 1 ∧ Feasible T t p ∧
      Objective (eight n R) z x w ≤ attached n z (x none) t p := by
  have hs : (∑ i : Fin n, x (some i)) = 1-z-x none := by
    have e := q.total
    rw [Fintype.sum_option] at e
    linarith
  have lb : 0 ≤ ∑ i : Fin n, x (some i) := sum_nonneg fun _ _ => q.masses _
  refine ⟨_,_,by linarith,h.upper (w none) (q.weights none),?_⟩
  have pen := singleton_penalty hn (fun i => x (some i))
  rw [hs] at pen
  rw [objective_eight q, attached, show (1-z-x none)^2/(2*(n:ℝ)) =
    ((1-z-x none)^2/(n:ℝ))/2 by ring]
  linarith only [mul_le_mul_of_nonneg_left pen q.apex]

end LiuMubayiNonjump.Canopy
