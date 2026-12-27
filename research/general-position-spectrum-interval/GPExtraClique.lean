import GPAnticompleteCuts

/-!
# A clique with one extra vertex

Make the extra vertex a source. Inside the clique, put its non-neighbours
before its neighbours, breaking ties with the order used by `key_order`.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inserting one vertex into a clique preserves transitive orientability. -/
theorem clique_add_transitive (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (A : Finset V)
    (clique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → U x y) (z : V) (hz : z ∉ A) :
    ∃ D, Orients U D ∧ TransitiveOn D (insert z A) := by
  classical
  let f (x : V) := if x ∈ A then if U z x then 0 else 1 else 2
  obtain ⟨D, o, key, step⟩ := key_order sym loopless f
  have inside (x : V) (hx : x ∈ insert z A) (y : V) (hy : y ∈ insert z A)
      (xy : D x y) : y ∈ A := by
    rcases mem_insert.mp hy with rfl | hy
    · rcases mem_insert.mp hx with rfl | hx
      · exact (loopless _ ((o _ _).1 xy)).elim
      have := key _ _ xy
      simp only [f, hx, hz, ite_true, ite_false] at this
      split at this <;> omega
    exact hy
  refine ⟨D, o, ?_⟩
  intro x hx y hy w hw xy yw
  obtain ⟨ne, forward⟩ := step x y w xy yw
  have yA := inside x hx y hy xy
  have wA := inside y hy w hw yw
  apply forward
  rcases mem_insert.mp hx with rfl | xA
  · by_contra gap
    have := key y w yw
    simp [f, yA, wA, (o _ _).1 xy, gap] at this
  exact clique x xA w wA ne

end GPInterval.Rank
