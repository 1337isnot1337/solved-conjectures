import Conjectures.CliqueFreePackingSharpDraw
import Conjectures.CliqueFreePackingSharpPrune

/-! Interpret an outcome of the joint draw as a pruning step. Every
outcome satisfies the deterministic bounds on its marked multipliers. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {r U μ ε η p : ℝ} {F : Finset (Finset (Cell B k V))} {y : Cell B k V → ℝ}

variable [DecidableEq B] [DecidableEq V]
    {L : Multiplier (Dyadic.State (levels a.α r)) a.R (r^5)⁻¹ a.α a.β ε U}

def sampled (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V)
    (a : Rates) (F : Finset (Finset (Cell B k V))) (y : Cell B k V → ℝ)
    (L : Multiplier (Dyadic.State (levels a.α r)) a.R (r^5)⁻¹ a.α a.β ε U)
    (u : Sharp.Trial (↥F) (Cell B k V) (Dyadic.State (levels a.α r))) : Step B k V where
  G := G
  D := D
  f := f
  a := a
  q := propose y a.θ (covered F)
  M i := L.M (trimmed G D) f.x F i u.1
  mark i := L.markAt F i u.1
  ω := u.2

namespace Draw
variable (h : Draw G D f a r U μ ε η p F y L)
    (u : Sharp.Trial (↥F) (Cell B k V) (Dyadic.State (levels a.α r)))
include h

theorem sampled_valid (live : Live D f p η) (integer : ∃ m : ℕ, a.K = m)
    (gap : a.Z ≤ (a.R - a.R₀)^2) : (sampled G D f a F y L u).Valid where
  rare := h.offers.rare
  weight := live.nn
  off i hi := le_antisymm (not_lt.mp (mt (live.support_iff i).mpr hi)) (live.nn i)
  pi _ _ hz := (h.safety.positive hz).le
  nonneg i := (h.data.moments.bounds i u.1).1
  marks i := h.data.moments.marks i u.1
  counter := h.data.count
  integer := integer
  gap := gap

theorem M_cap (i : Cell B k V) : (sampled G D f a F y L u).M i ≤ U :=
  (h.data.moments.bounds i u.1).2

theorem M_le_Z (i : Cell B k V) : (sampled G D f a F y L u).M i ≤ L.Z F i u.1 :=
  (L.M_bounds h.groups (by linarith only [h.safety.tails.large]) i u.1).2

theorem unmarked (i : Cell B k V) (hm : (sampled G D f a F y L u).mark i = 0) :
    (sampled G D f a F y L u).M i ≤ 1 :=
  (h.M_le_Z u i).trans_eq (L.unchanged h.groups i u.1 hm)

end Draw

end
end CliqueFreePacking.Sharp
