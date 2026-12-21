import Conjectures.CageMassMain
import Conjectures.CageGraphResult

/-! The fixed-degree progression bound. The half-girth grows through
multiples of 257. This resolves BB2, whose proposed additive constant
must work for every girth. -/

namespace MooreGap.Cage
open Filter Finset Real
noncomputable section

theorem progression {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ h : ℕ in atTop, 257 ∣ h →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        let bound : ℝ := 2 * ∑ j ∈ range h, ((d:ℝ)-1)^j
        let gap := ((d:ℝ)-1)^((h:ℝ)/2048)
        ((∀ v, d ≤ G.degree v) → ↑(2*h:ℕ) ≤ G.egirth →
          bound + gap ≤ Fintype.card V) ∧
        ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑h →
          (Fintype.card V:ℝ) + gap ≤ bound) := by
  have grow := tendsto_sub_atTop_nat 1
  filter_upwards [grow.eventually (exclude hd),grow.eventually (Graph.of_girth hd),
    grow.eventually (Graph.of_diam hd),eventually_ge_atTop 1]
    with h bad girth diam pos
  have eq := Nat.sub_add_cancel pos
  rw [eq] at bad girth diam
  intro dv V ft de ne G adj
  dsimp only
  have vol : (EvenWalk.T d (h-1):ℝ) = ∑ j ∈ range h, ((d:ℝ)-1)^j := by
    simp only [EvenWalk.T,eq,Nat.cast_sum,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  have size : Graph.slack d (h-1) = ((d:ℝ)-1)^((h:ℝ)/2048) := by
    rw [Graph.slack,← Nat.cast_add_one,eq]
  rw [← vol,← size]
  constructor
  · intro deg g
    exact le_of_not_gt fun fail => bad dv (girth G deg g fail)
  · intro deg bip a
    exact le_of_not_gt fun fail => bad dv (diam G deg bip a fail)

end
end MooreGap.Cage
