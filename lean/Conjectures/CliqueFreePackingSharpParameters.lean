import Conjectures.CliqueFreePackingSharpInterface

/-! At the chosen parameters the board failure and dependency degree
bounds hold throughout the run. In particular they apply at every
time strictly before the first stopping time. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {parts : B → Finset V} {C η α d r X U μ θ : ℝ} {n T t : ℕ}

variable [DecidableEq B] [DecidableEq V]

theorem Level.round (s : Level C η α n d r X U μ θ k) (c : Clock X r θ T) (ht : t ≤ T)
    (run : Run G parts D f (design d r X η α θ k) U η t)
    (hm : CoverMatching G D) (tri : NoClique G 3)
    (unique : ∀ v, ∃! b, v ∈ (D b).part) (degree : Degree G d) :
    let a := design d r X η α θ k
    ∃ F y L u, Draw G D f a r U μ (r^100)⁻¹ η (survival θ t) F y L ∧
      (sampled G D f a F y L u).Valid ∧
      ∀ b, Sharp.boardGood G D f (propose y θ (covered F))
        (L.M (trimmed G D) f.x F) (L.markAt F) (L.Z F) L.prob a b u :=
  (s.ready c ht run hm tri).one_round ((s.rarity.tests s.scale).unit (by decide))
    (s.cardinal unique degree) s.board_error (design_integer _ _ _ _ _ _ _)
    (design_gap _ _ _ _ _ _ _)

end
end CliqueFreePacking.Sharp
