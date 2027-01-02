import Conjectures.ChenPrescribedParityMarker.Statement

/-!
# The formalization goal

This proves the statement in
`integrations/prove2me/missions/chen-prescribed-parity-exact-one-marker/goal.lean`.  The definitions
are copied from the file that goes with it.
-/

namespace ChenPrescribedParityMarker.Mission

/-- Demands: `k` disjoint ordered pairs of vertices. -/
abbrev Demand (n k : ℕ) := Fin k × Bool ↪ Fin n

/-- A simple path between the two terminals of the demand `i`. -/
structure Route {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Demand n k) (i : Fin k) where
  /-- the walk -/
  walk : G.Walk (d (i, false)) (d (i, true))
  /-- it is a simple path -/
  simple : walk.IsPath

/-- The length has the prescribed parity. -/
def Eligible {n k : ℕ} {G : SimpleGraph (Fin n)} {d : Demand n k} {i : Fin k}
    (even : Fin k → Bool) (p : Route G d i) : Prop :=
  Even p.walk.length ↔ even i = true

/-- The number of paths through the vertex `v`. -/
noncomputable def congestion {n k t : ℕ} {G : SimpleGraph (Fin n)}
    {d : Demand n k} {I : Fin t ↪ Fin k} (P : ∀ j, Route G d (I j)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => v ∈ (P j).walk.support)).card

/-- The formalization goal. -/
theorem parity_packing_or_cover (t : ℕ) (_ht : 1 ≤ t) :
    ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k)
      (even : Fin k → Bool),
      (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
        (∀ j, Eligible even (P j)) ∧ ∀ v : Fin n, congestion P v ≤ 2) ∨
      ∃ S : Finset (Fin n), S.card ≤ bound ∧
        ∀ (i : Fin k) (p : Route G d i), Eligible even p →
          ∃ v ∈ S, v ∈ p.walk.support := by
  classical
  obtain ⟨bound, H⟩ := ChenPrescribedParityMarker.parity_packing_or_cover t
  refine ⟨bound, fun n k G d even => ?_⟩
  rcases H (Fin n) (Fin k) G d even with ⟨I, P, hP, hc⟩ | ⟨S, hS, hcov⟩
  · refine Or.inl ⟨I, fun j => ⟨P j, (hP j).1⟩, fun j => (hP j).2, fun v => ?_⟩
    have h := hc v
    rw [Set.ncard_eq_toFinset_card'] at h
    refine le_trans (le_of_eq ?_) h
    unfold congestion
    congr 1
    ext j
    simp
  · exact Or.inr ⟨S, hS, fun i p hp => hcov i p.walk ⟨p.simple, hp⟩⟩

end ChenPrescribedParityMarker.Mission
