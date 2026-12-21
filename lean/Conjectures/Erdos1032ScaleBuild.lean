import Conjectures.Erdos1032ScaleInterval

/-! The largest minimum degree of a four-critical graph on n vertices, with value zero on an empty family. -/

namespace Erdos1032
open Finset
open scoped Classical
noncomputable section

open SimpleGraph

def g (n : ℕ) : ℕ :=
  Nat.findGreatest (fun d => ∃ G : SimpleGraph (Fin n),
    Erdos917.Critical G 3 ∧ G.minDegree = d) n

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}

theorem minimum_le (h : Erdos917.Critical G 3) : G.minDegree ≤ g n := by
  have b : G.minDegree ≤ n := by simpa only [Fintype.card_fin] using G.minDegree_lt_card.le
  exact Nat.le_findGreatest b ⟨G,h,rfl⟩

theorem attained (h : Erdos917.Critical G 3) :
    ∃ K : SimpleGraph (Fin n), Erdos917.Critical K 3 ∧ K.minDegree = g n := by
  have b : G.minDegree ≤ n := by simpa only [Fintype.card_fin] using G.minDegree_lt_card.le
  exact Nat.findGreatest_spec
    (P:=fun d => ∃ K : SimpleGraph (Fin n), Erdos917.Critical K 3 ∧ K.minDegree = d)
    b ⟨G,h,rfl⟩

end
end Erdos1032
