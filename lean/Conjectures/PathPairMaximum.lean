import Conjectures.PathPairUpgrade
import Conjectures.PathPairSize

/-! The maximum even order at a given degree cap exists by the uniform
finite bound. It is also achieved at exact degree when the order exceeds
the cap. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

def feasible (k n : ℕ) : Prop :=
  Even n ∧ ∃ G : SimpleGraph (Fin n), PathPairable G ∧ G.maxDegree ≤ k

def f (k : ℕ) := Nat.findGreatest (feasible k) (8 * max 2 k ^ max 2 k)

theorem achieved (k : ℕ) : feasible k (f k) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  have cap (G : SimpleGraph (Fin 0)) : G.maxDegree ≤ k :=
    maxDegree_le_of_forall_degree_le _ _ (fun x => Fin.elim0 x)
  exact ⟨Even.zero,⊤,pairable_top,cap _⟩

theorem achieved_exact {k : ℕ} (large : k < f k) :
    Even (f k) ∧ ∃ G : SimpleGraph (Fin (f k)), PathPairable G ∧ G.maxDegree = k := by
  obtain ⟨even,G,pair,cap⟩ := achieved k
  exact ⟨even,upgrade large pair cap⟩

theorem le_maximum {k n : ℕ} (h : feasible k n) : n ≤ f k := by
  refine Nat.le_findGreatest ?_ h
  obtain ⟨even,G,pair,cap⟩ := h
  have size := size_bound (by simpa using even : Even (Fintype.card (Fin n))) pair
    (le_max_left 2 k) (cap.trans (le_max_right _ _))
  simpa using size.le

theorem maximum_log {k : ℕ} (hk : 2 ≤ k) :
    Real.log (f k) ≤ Real.log 8 + k*Real.log k := by
  obtain ⟨even,G,pair,cap⟩ := achieved k
  simpa using log_size (by simpa using even : Even (Fintype.card (Fin (f k)))) pair hk cap

end
end PathPair
