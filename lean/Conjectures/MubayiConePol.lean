import Conjectures.MubayiCone
import Conjectures.MubayiApex

/-! Decomposition of the cone polynomial into its inter-block and
individual block contributions. -/

namespace LiuMubayiNonjump.Canopy

open scoped Classical
open Finset

variable {I : Type} (B : I → Block)

def slice (w : Peak B → ℝ) (i : I) (a : (B i).V) : ℝ := w (some ⟨i, a⟩)

theorem layer_pol (w : Peak B → ℝ) (i : I) : Pol (layer B i) w =
    Pol (B i).edges (slice B w i) + w none * Pol (B i).link (slice B w i) := by
  rw [layer, Pol_map, internal_pol]
  rfl

theorem link_smul (R : Block) (x : ℝ) (w : R.V → ℝ) :
    Pol R.link (fun i => x*w i) = x^2 * Pol R.link w := by
  rw [Pol, Pol, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_mul_distrib, prod_const, R.pair e he]

variable [Fintype I]

theorem cone_pol (w : Peak B → ℝ) : Pol (cone B).edges w =
    w none * ((∑ i, totals B w i)^2 - ∑ i, (totals B w i)^2)/2 +
    ∑ i, (Pol (B i).edges (slice B w i) + w none * Pol (B i).link (slice B w i)) := by
  change Pol (across B ∪ univ.biUnion (layer B)) w = _
  rw [Pol_union (across_disjoint B), across_pol]
  congr 1
  simp_rw [← layer_pol]
  exact sum_biUnion (layers_disjoint B)

end LiuMubayiNonjump.Canopy
