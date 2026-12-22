import Conjectures.FourierVariationFilter
import Conjectures.FourierVariationThreshold

/-! Distinct neighbors with nearby output measures, as in Lemma 9. -/

namespace FourierDim.Info.Walk
noncomputable section

variable {X E Y O Z : Type} [Fintype X] [Fintype E] [Fintype O] [Fintype Z]
    [DecidableEq X] (T : Walk X E Y) {v : X → O → ℝ}

theorem pair_close (hv : ∀ x, Law (v x)) (low : T.loss v ≤ 1/200)
    (cap : ∀ x u, T.step x u ≤ 8/25) (g : O → Z) (m : X → Z → ℝ)
    (near : ∀ x, tv (push (v x) g) (m x) ≤ 1/12) :
    1/2 ≤ T.pair_avg (fun u w => if u ≠ w ∧ tv (m u) (m w) ≤ 1/2 then 1 else 0) := by
  refine (T.pair_good hv low cap).trans (T.pair_mono fun u w => ?_)
  split
  next h =>
    rw [ite_eq_left (And.intro h.1 (tv_approx g h.2 (near u) (near w)))]
  next => split <;> norm_num

end
end FourierDim.Info.Walk
