import Conjectures.CliqueFreePackingSharpSelection
import Conjectures.CliqueFreePackingSharpSampled
import Conjectures.CliqueFreePackingSharpFeasible

/-! Select a simultaneous success and certify the corresponding
deterministic pruning step. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {r U μ ε η p : ℝ} {F : Finset (Finset (Cell B k V))} {y : Cell B k V → ℝ}

variable [DecidableEq B] [DecidableEq V]

theorem Ready.one_round {Δ : ℕ} (h : Ready G D f a r U μ ε η p)
    (small : (k:ℝ)^2*tailBase U μ a.E ≤ 1) (degree : ∀ b, (closed G D b).card ≤ Δ)
    (err : 4*((Δ:ℝ)^6+1)*boardMiss k U μ a.E ≤ 1)
    (integer : ∃ m : ℕ, a.K = m) (gap : a.Z ≤ (a.R - a.R₀)^2) :
    ∃ F y L u, Draw G D f a r U μ ε η p F y L ∧
      (sampled G D f a F y L u).Valid ∧
      ∀ b, Sharp.boardGood G D f (propose y a.θ (covered F))
        (L.M (trimmed G D) f.x F) (L.markAt F) (L.Z F) L.prob a b u := by
  obtain ⟨F,y,L,u,d,ok⟩ := h.select (h.live.nonneg h.time.le) small degree err
  exact ⟨F,y,L,u,d,d.sampled_valid u h.live integer gap,ok⟩

end
end CliqueFreePacking.Sharp
