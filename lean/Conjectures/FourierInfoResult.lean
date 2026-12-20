import Conjectures.FourierInfoDepth
import Conjectures.FourierListBound

/-! Lemma 8. A logarithmic number of steps suffices. The random variable
of interest is the first destination conditional on the starting point.
The observation contains the subsequent lists and the last vertex. -/

namespace FourierDim.Info.Walk
open Filter Real
noncomputable section

theorem hidden_walk (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X E Y : Type} [Fintype X] [Nonempty X] [Fintype E]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (T : Walk X E Y) {q : ℕ},
    Fintype.card X ≤ n → Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q →
    (∀ x j, push (T.edge x) (T.label x) j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
    ∃ t < steps n, T.loss (T.observe q t) ≤ 1/200 := by
  filter_upwards [info_time, contraction C] with n time drop X E Y fx nx fe fy ny dec T q hs card hq hsize cap
  apply time (fun t => mi T.p (T.observe q t)) (fun t => T.loss (T.observe q t))
  · exact fun t => mutual_nonneg T.law (T.observe_law hq t)
  · have hcard : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    exact (mi_start T.law).trans (log_le_log hcard (Nat.cast_le.mpr hs))
  · exact fun t => drop T card hq hsize cap (T.observe_law hq t)

end
end FourierDim.Info.Walk
