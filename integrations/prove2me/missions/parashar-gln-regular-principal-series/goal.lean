import Definitions.Def_Prove2MeParasharRigidity

open scoped Classical
open Filter Topology

open Prove2MeParasharRigidity

theorem Prove2MeParasharRigidity.triangular {n : ℕ} {R : Type*} [CommRing R]
    (c : Fin n → R) (x : Mat n R) :
    (∀ m : Mat n R, upper m → (∀ i, m i i = c i) → bidiag c * x = x * m → upper x) ∧
    ((∀ i j, j ≤ i → (x * bidiag c - bidiag c * x) i j = 0) → upper x) := by sorry
