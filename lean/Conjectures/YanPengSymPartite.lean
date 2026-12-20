import Conjectures.YanPengSymLinks
import Conjectures.YanPengSecondWeighted

/-! A positive link lower bound forces fewer than t represented
labels, so their classes give a partition. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


theorem BL_partite (_hr : 3 ≤ r) (_ht : 2 ≤ t) (ug : IsUniform r G)
    (weak : WeakFree F G) (crit : LinkCriterion r t F) (sat : Saturated G W p)
    {d : ℝ} (mind : MinDegree (BL r W G p) W (d*(W.card:ℝ)^(r-1)))
    (budget : dval r (t-1) - 1/(t:ℝ)^2 ≤ ((r-1).factorial:ℝ)*d)
    (nonempty : W.Nonempty) : Partite (t-1) (BL r W G p) := by
  obtain ⟨q,c,H,h⟩ := BL_quotient ug weak sat nonempty
  have few : q ≤ t-1 := by
    by_contra! large
    apply h.free (crit H (proportions c W) h.uniform (proportions_simplex c nonempty)
      (by rw [Fintype.card_fin]; omega) (h.positive nonempty) ?_)
    exact fun i => budget.trans (h.links nonempty mind i)
  let ι := Fin.castLEEmb few
  refine ⟨ι ∘ c,?_⟩
  intro e he x hx y hy eq
  exact h.cross e he hx hy (ι.injective eq)

end
end YanPengSparsePerfection.Turan
