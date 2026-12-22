import Conjectures.UlamOddHeavyDefs

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem swap_prob (E : X × Y → Prop) :
    prob E = avg (fun y => prob (fun x => E (x,y))) := by
  rw [← prob_equiv (Equiv.prodComm Y X) E,prob_bind]
  rfl

theorem two_draws [DecidableEq X] [Nonempty Y] {x y : X} (ne : y ≠ x)
    (E : Y → Prop) (B : Y → Y → Prop) {u : ℝ} (h : ∀ i, E i → prob (B i) ≤ u) :
    prob (fun g : X → Y => E (g x) ∧ B (g x) (g y)) ≤
      u * prob (fun g : X → Y => E (g x)) := by
  rw [← prob_mix {y},prob_bind]
  unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro a
  by_cases p : E (a x)
  · have l := h _ p
    rw [← prob_coord y] at l
    simpa only [mix,mem_singleton,ite_eq_right ne.symm,ite_true,p,true_and,
      prob,mul_one] using l
  simp [mix,ne.symm,p,avg_const]

end
end Ulam.Odd.Align.Heavy
