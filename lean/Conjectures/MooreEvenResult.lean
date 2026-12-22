import Conjectures.MooreEvenGap
import Conjectures.MooreGapMain

/-! The even-girth and bipartite diameter power gaps for h ≥ 7. -/

namespace MooreGap
open Filter EvenWalk
noncomputable section

theorem even_power_gap {h : ℕ} (hh : 7 ≤ h) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ((∀ v, d ≤ G.degree v) → ↑(2*h:ℕ) ≤ G.egirth →
        2*(T d (h-1):ℝ) + (d:ℝ)^η ≤ Fintype.card V) ∧
      ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑h →
        (Fintype.card V:ℝ) + (d:ℝ)^η ≤ 2*T d (h-1)) := by
  have g := EvenWalk.gap (m:=h-1) (by omega) (Even.excludes (by omega))
  rwa [Nat.sub_add_cancel (show 1 ≤ h by omega)] at g

end
end MooreGap
