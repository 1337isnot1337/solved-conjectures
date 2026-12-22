import Conjectures.EightCycleBoundaryTotal
import Conjectures.EightCycleBoundaryDefs

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {t C : ℕ}

theorem few_edges (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hc : 1 ≤ C) (hu : C ≤ t) :
    prob (fun w : A × B → Fin ((t^64)^2) =>
      2*(arcs (draw C t w)).card < C*t^256) ≤ 1/32 := by
  have hp : 0 < t := by omega
  let _ : NeZero t := ⟨hp.ne'⟩
  let E (i : Fin ((t^64)^2)) := i.val < C
  have eq : (Fintype.card (A × B):ℝ) * prob E = (↑(C*t^256:ℕ):ℝ) := by
    unfold E
    rw [Fintype.card_prod,ha,hb,atom (room hp hu)]
    push_cast
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    ring
  have hm : 400 ≤ C*t^256 := by
    refine ht.trans (le_trans ?_ (Nat.le_mul_of_pos_left _ hc))
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 256)
  refine (prob_mono ?_).trans (lower E eq hm)
  intro w h
  have same : arcs (draw C t w) = univ.filter fun p : A × B => E (w p) := by
    ext p
    simp [draw,E]
  rwa [same] at h

end
end EightCycle.Boundary.Random
