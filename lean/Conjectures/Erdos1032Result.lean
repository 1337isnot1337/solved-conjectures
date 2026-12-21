import Conjectures.Erdos1032Force
import Conjectures.Erdos1032PaintResult
import Conjectures.Erdos1032ScaleTotal
import Conjectures.Erdos1032MoveFinal
import Conjectures.Erdos1032TableThick

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex Filter SimpleGraph Real

theorem construction : Construction := by
  intro k H R m _ hm a w t E
  obtain ⟨F,ok⟩ := circuit a w t E
  refine ⟨F,?_,ok.forced,ok.toWitness.move hm,thick w t⟩
  intro x y h
  cases h <;> simp [left,right,small,fixed,lamp]

/-- The extremal minimum degree of four-critical graphs on n vertices is
attained for all sufficiently large n and has order n / log n. -/
theorem minimum_degree_order :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∃ G : SimpleGraph (Fin n), Erdos917.Critical G 3 ∧ G.minDegree = g n) ∧
      (∀ G : SimpleGraph (Fin n), Erdos917.Critical G 3 → G.minDegree ≤ g n) ∧
      c*(n/log n) ≤ (g n : ℝ) ∧ (g n : ℝ) ≤ 112*(n/log n) :=
  order_of_construction construction

end
end Erdos1032
