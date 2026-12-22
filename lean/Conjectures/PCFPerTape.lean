import Conjectures.PCFPerStage
import Conjectures.PCFDrawGood
import Conjectures.PCFUpper

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

variable [NeZero R]
variable {W : Type} [Fintype W] {draw : V → W → Option C}
  {u : V → W} {D : Finset (Finset V)}

theorem per_tape (z : Scale a α ε R q m r J) (d : FirstLaw A Q α draw)
    (h : Fine N A I B (keep N (proposals draw u)) σ Q a α ε T)
    (simple : Simple N) (degree : ∀ x, (N x).card ≤ Q)
    (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (fun ω : Tape V C =>
      ¬ Sufficient (uniformMask A draw R J) (assemble V C W R ((u,σ),ω))
        (stage N A (keep N (proposals draw u)) σ ω r) T ε) ≤ perCost a ε R Q T.card := by
  let g := keep N (proposals draw u)
  let E := failsStep N A g σ T ε r
  let F := lossEvent N A I B g σ T Q r J ε
  let G := thinStart N A I B g σ q T
  have ub := (prob_or (fun ω => E ω ∨ F ω) G).trans
    (add_le_add_left (prob_or E F) (prob G))
  refine (prob_mono ?_).trans (ub.trans ?_)
  · intro ω bad
    by_contra! no
    exact bad (stage_adequate z (fun x c e => (keep_some.mp e).1) h.test
      (joint_survival z h degree d.lists d.pos hs ω blocks no.1.1 no.2)
      (Fine.loss_good no.1.2))
  · exact add_le_add (add_le_add (failsStep_tail N A g σ T z)
      (h.loss_tail z simple degree d.lists blocks d.pos hs))
      (thin_tail z h simple degree d.lists d.pos hs blocks)

end
end PCF
