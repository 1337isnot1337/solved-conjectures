import Conjectures.CliqueFreePackingSharpSampled
import Conjectures.CliqueFreePackingSharpOutcomeBoard

/-! All the estimates for the same realization of a draw. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {r U μ ε η p : ℝ} {F : Finset (Finset (Cell B k V))} {y : Cell B k V → ℝ}
    {L : Multiplier (Dyadic.State (levels a.α r)) a.R (r^5)⁻¹ a.α a.β ε U}

theorem Draw.outcome (h : Draw G D f a r U μ ε η p F y L)
    (means : MeanScale a U r μ ε)
    (u : Sharp.Trial (↥F) (Cell B k V) (Dyadic.State (levels a.α r)))
    (valid : (sampled G D f a F y L u).Valid)
    (ok : ∀ b, Sharp.boardGood G D f (propose y a.θ (covered F))
      (L.M (trimmed G D) f.x F) (L.markAt F) (L.Z F) L.prob a b u) :
    Outcome (sampled G D f a F y L u) := by
  constructor
  · intro b z hz
    have old : z ∈ sites D b := Step.before_site hz
    have l := h.safety.line b z old
    have e := h.data.expected l h.variance means
    have hd : 0 ≤ tally D f b z (L.payment (trimmed G D) f.x F) :=
      sum_nonneg fun i hi => mul_nonneg (l.pos i hi) (h.data.moments.drop i)
    have hg : 0 ≤ tally D f b z (fun i => if i ∈ covered F then 1 else 0) :=
      sum_nonneg fun i hi => mul_nonneg (l.pos i hi) (ite_nonneg zero_le_one le_rfl)
    exact ⟨_,_,_,valid.change h.data.rates hz hd hg e ((ok b).lines z old),
      h.offers.lost b z old⟩
  · exact fun b => valid.order_change means h.safety (b:=b) (ok b).rows
  intro b X hX Y hY
  have hr : X ⊆ (D b).rows := hX.trans sdiff_subset
  have hc : Y ⊆ (D b).cols := hY.trans sdiff_subset
  exact valid.rectangle_change h.data.rates.err (fun i => L.Z F i u.1)
    (h.M_le_Z u) ((ok b).boxes X hr Y hc)

end
end CliqueFreePacking.Sharp
