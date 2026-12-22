import Conjectures.EightCycleBoundaryMask

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open PCF Real

def event (C D t : ℕ) (X : Fin t → A) (Y : Fin t → B)
    (w : A × B → Fin ((t^64)^2)) :=
  Degrees (Random.draw C t w) t D ∧ Degrees (flip (Random.draw C t w)) t D ∧
    Grid (Random.draw C t w) X Y

theorem grid_prob [NeZero t] (D : ℕ) (ht : 2 ≤ t) (hc : C ≤ t)
    (X : Fin t → A) (Y : Fin t → B) :
    prob (event C D t X Y) ≤ exp (-room C D * (t:ℝ)^2) := by
  let B₀ := fun _ : A × B → Fin ((t^64)^2) => False
  have e : prob B₀ = 0 := by simp [B₀,prob,avg_const]
  conv_rhs => rw [← zero_add (exp _),← e]
  refine prob_split (mask X Y) _ B₀ (exp_pos _).le ?_
  intro u _
  by_cases h : ∃ v, event C D t X Y (mix (mask X Y) u v)
  · obtain ⟨w,d,f,_⟩ := h
    refine le_trans (prob_mono ?_) (cells_prob ht hc d f X Y)
    exact fun v hv p _ => fresh X Y u v w hv.2.2 p
  have l : _ ≤ prob B₀ := prob_mono (E:=fun v => event C D t X Y (mix (mask X Y) u v))
    (fun v hv => h ⟨v,hv⟩)
  rw [e] at l
  exact l.trans (exp_pos _).le

end
end EightCycle.Boundary
