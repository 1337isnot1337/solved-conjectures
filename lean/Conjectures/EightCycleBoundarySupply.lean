import Conjectures.EightCycleBoundaryBad
import Conjectures.EightCycleBoundarySample
import Conjectures.EightCycleBoundaryFinal
import Conjectures.EightCycleModel

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open Filter

/-- The random construction at the cube-root boundary. -/
theorem boundary {C : ℕ} (hC : 1 ≤ C) :
    ∃ L : ℕ, ∀ᶠ t : ℕ in atTop, Example (2*t^192) (C*t^64) 4 (L*t^64) := by
  let D := 8*C
  let K := 8*D^2*C^2
  let E := 128*(1+128*D)
  let F := 768*(E+2)
  refine ⟨limit K E F,?_⟩
  filter_upwards [eventually_ge_atTop 400,eventually_ge_atTop C,
    eventually_ge_atTop (100*(D+1)),eventually_ge_atTop (128*(E+1)*(F+1)),
    beats_choices C D] with t ht hc hd hf small
  let _ : NeZero t := ⟨by omega⟩
  suffices ∀ (X : Type) [Fintype X] [Nonempty X], Fintype.card X = t^192 →
      Example (2*t^192) (C*t^64) 4 (limit K E F*t^64) from this (Fin (t^192)) (Fintype.card_fin _)
  intro X _ _ s
  have p := no_grid s s (by omega) hc small
  obtain ⟨R,size,priv,d,d',l,l',m,m',a,a'⟩ :=
    Random.sample s s ht hC hc (le_refl D) (le_refl K)
      (E:=E) (le_refl F) (fun R => Private R t) p
  obtain ⟨G,b,card,upper⟩ := realize d d' priv l l' m m' a a' hd (le_refl E) hf
  have eq : Fintype.card (X ⊕ X) = 2*t^192 := by rw [Fintype.card_sum,s,two_mul]
  refine ⟨X ⊕ X,inferInstance,inferInstance,G,b,eq.le,?_,upper⟩
  rw [eq,card,show 2*t^192*(C*t^64) = 2*(C*t^256) by ring]
  omega

end
end EightCycle.Boundary
