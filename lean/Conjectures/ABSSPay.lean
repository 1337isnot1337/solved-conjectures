import Conjectures.ABSSRemainder

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

open Real

def rejectRisk (u γ : ℝ) :=
  8 * (exp (-(A.θ*u)/4) + exp (-(γ*u)/64))

def few (b : Bool) (U : Finset V) (u γ : ℝ) (ω : V → Option V) :=
  ((A.back ω b U).card:ℝ) ≤ γ*u

theorem few_prob {b : Bool} {U : Finset V} {u γ : ℝ} (sub : U ⊆ S.live b)
    (cap : (U.card:ℝ) ≤ u) (tiny : 32*A.θ^2*(A.H+1) ≤ γ) :
    chance (law (prop A.P A.θ)) (fun ω => ¬ A.few b U u γ ω) ≤ A.rejectRisk u γ := by
  have h := reject_tail A.M.pos A.rows A.ht.le A.small (L:=G.block)
    (fun _ _ => G.block_symm) ((S.slice_risk A.M b U sub).trans cap)
    (fun _ n => A.block_risk n) (by linarith [A.h1])
    ((Nat.cast_nonneg _).trans cap) tiny
  refine (chance_mono (law_nonneg A.prop_pos) ?_).trans h
  intro ω e
  exact (not_le.mp e).le.trans (Nat.cast_le.mpr (A.back_le ω b U))

theorem few_sub {b : Bool} {U T : Finset V} {u γ : ℝ} {ω : V → Option V}
    (sub : U ⊆ T) (h : A.few b T u γ ω) : A.few b U u γ ω :=
  (Nat.cast_le.mpr (card_le_card (A.back_sub ω sub))).trans h

end Round

end
end ABSS
