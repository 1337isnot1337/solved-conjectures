import Definitions.Def_Prove2MeEGHStrongValency

open Prove2MeEGHStrongValency

theorem Prove2MeEGHStrongValency.countably_colorable_of_transversal
    (h : TransversalHypothesis) (H : Set (Set Vertex))
    (hsize : ∀ E ∈ H, Cardinal.mk ↥E = Cardinal.aleph 1)
    (hval : HasCountableStrongValency H) :
    ∃ c : Vertex → ℕ, ∀ E ∈ H, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by sorry
