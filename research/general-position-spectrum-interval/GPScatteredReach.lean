import GPPairDefs

/-!
# Reachability along a path from an adjoined source

Only the successive arcs of the path matter. The rest of the
orientation can be chosen independently.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U F : Arcs V} {M K : Finset V} {q u v : V} {s : V → ℕ}

theorem reach_next (hu : u ∈ K) (hv : v ∈ K) (uv : F u v)
    (was : ∃ n, Walk (sideWithSource U F K q) n q u) :
    ∃ n, Walk (sideWithSource U F K q) n q v := by
  obtain ⟨n, h⟩ := was
  exact ⟨n + 1, Two.append h (show Walk (sideWithSource U F K q) 1 u v from
    ⟨v, .inl ⟨uv, hu, hv⟩, rfl⟩)⟩

theorem reach_prefix (ord : PathOrder U M s) (sub : M ⊆ K)
    (start : ∃ z ∈ M, s z = 0 ∧ U q z)
    (step : ∀ u ∈ M, ∀ v ∈ M, s u + 1 = s v → F u v) :
    ∀ v ∈ M, ∃ n, Walk (sideWithSource U F K q) n q v := by
  intro v hv
  induction eq : s v generalizing v with
  | zero =>
    obtain ⟨z, hz, zero, qz⟩ := start
    obtain rfl := ord.inj _ hv _ hz (eq.trans zero.symm)
    exact ⟨1, v, .inr ⟨rfl, sub hv, qz⟩, rfl⟩
  | succ n ih =>
    have := ord.lt _ hv
    obtain ⟨u, hu, su⟩ := ord.onto n (by omega)
    exact reach_next (sub hu) (sub hv) (step _ hu _ hv (by omega)) (ih _ hu su)

end GPInterval.Rank.Pair
