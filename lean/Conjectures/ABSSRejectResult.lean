import Conjectures.ABSSRejectCut

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

theorem reject_tail
    (hp : ∀ z i, 0 ≤ P z i) (hr : ∀ z, ∑ i, P z i ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (symm : ∀ ⦃a c⦄, L a c → L c a) (hu : risk P (fun a => a ∈ U) ≤ u)
    (hL : ∀ a : Cell V, P a.1 a.2 ≠ 0 → risk P (L a) ≤ H)
    (hH : 0 < H) (nu : 0 ≤ u) (small : 32*θ^2*H ≤ γ) :
    chance (law (prop P θ)) (fun ω => γ*u ≤ ((rejects P L U ω).card:ℝ)) ≤
      8 * (exp (-(θ*u)/4) + exp (-(γ*u)/64)) := by
  refine (Reject.decouple P L U (Reject.positive hp hr ht ht') (prop_sum P θ) (γ*u)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Reject.independent_tail hp hr ht ht' symm hu hL hH nu small) (by norm_num)

end
end ABSS
