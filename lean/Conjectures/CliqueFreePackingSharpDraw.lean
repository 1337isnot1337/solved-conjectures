import Conjectures.CliqueFreePackingSharpTrial
import Conjectures.CliqueFreePackingSharpBoardTest

/-! Fix the plan, groups and law of a trial. All tests are functions
of the same update coordinates and proposal flags. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {r U μ ε η p : ℝ} {F : Finset (Finset (Cell B k V))} {y : Cell B k V → ℝ}

variable [DecidableEq B] [DecidableEq V]

structure Draw (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V)
    (a : Rates) (r U μ ε η p : ℝ) (F : Finset (Finset (Cell B k V))) (y : Cell B k V → ℝ)
    (L : Multiplier (Dyadic.State (levels a.α r)) a.R (r^5)⁻¹ a.α a.β ε U) : Prop where
  plan : Plan D f p η y
  groups : Groups (trimmed G D) f.x (r^5)⁻¹ (r^(1/4:ℝ)) F
  offers : Offers (trimmed G D) D f (propose y a.θ (covered F)) (covered F) a.θ η a.R p
  safety : Safety D f (propose y a.θ (covered F)) a U μ
  data : LocalData (trimmed G D) D f (propose y a.θ (covered F))
    (L.payment (trimmed G D) f.x F) (covered F) L.prob (L.M (trimmed G D) f.x F)
    (L.markAt F) a ε U
  variance : VarianceData (trimmed G D) f (propose y a.θ (covered F)) (covered F) a r μ
  reads : ReadsGroups (trimmed G D) f U a.R F (L.M (trimmed G D) f.x F) (L.markAt F)
  raw : Raw F L.prob (L.Z F) U

end
end CliqueFreePacking.Sharp
