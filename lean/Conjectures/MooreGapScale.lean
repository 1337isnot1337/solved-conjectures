import Conjectures.MooreGapBasic
import Conjectures.MooreWalkScale

namespace MooreGap.EvenWalk
open Filter SimpleGraph

def Excludes (m : ℕ) : Prop :=
  ∀ (d : ℕ → ℕ) (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Nonempty (V n)] (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (c : ∀ n, (G n).Coloring (Fin 2)) (σ : ℕ → ℝ),
    (∀ n, 0 < d n) → (∀ n, |σ n| = 1) → (∀ n, Data (G n) (d n) m (c n) (σ n)) →
    Tendsto d atTop atTop →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(Fintype.card (V n):ℝ) - 2*T (d n) m| ≤ (d n:ℝ)^ε) →
    (∀ᶠ n in atTop, (d n - 1)^m + 1 ≤ Fintype.card (V n)) → False

def Assert (m d : ℕ) (η : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    ((∀ v, d ≤ G.degree v) → ↑(2*(m+1):ℕ) ≤ G.egirth →
      2*(T d m:ℝ) + (d:ℝ)^η ≤ Fintype.card V) ∧
    ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑(m+1:ℕ) →
      (Fintype.card V:ℝ) + (d:ℝ)^η ≤ 2*T d m)

end MooreGap.EvenWalk
