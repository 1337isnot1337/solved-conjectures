import Conjectures.MooreEvenSmall
import Conjectures.MooreFifthResult

/-! Logarithmic gaps at even girths eight, ten and twelve, and at
bipartite diameters four, five and six. Only the middle case excludes
zero gap. -/

namespace MooreGap
open Filter EvenWalk
noncomputable section

theorem even_log_gap {h : ℕ} (lo : 4 ≤ h) (hi : h ≤ 6) :
    ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
      ((∀ v, d ≤ G.degree v) → ↑(2*h:ℕ) ≤ G.egirth →
        2*T d (h-1) ≤ Fintype.card V ∧
        ((h = 5 ∨ Fintype.card V ≠ 2*T d (h-1)) →
          2*(T d (h-1):ℝ) + logBound d < Fintype.card V)) ∧
      ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑h →
        Fintype.card V ≤ 2*T d (h-1) ∧
        ((h = 5 ∨ Fintype.card V ≠ 2*T d (h-1)) →
          (Fintype.card V:ℝ) + logBound d < 2*T d (h-1))) := by
  have no : NoSmall (h-1) := by
    by_cases e : h-1 = 4
    · rw [e]
      exact Fifth.ten
    exact Even.eight_twelve (by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ h by omega),show h-1 = 4 ↔ h = 5 by omega] using
    (log_gap (by omega) no)

end
end MooreGap
