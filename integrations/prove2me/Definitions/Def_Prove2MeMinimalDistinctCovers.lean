import Mathlib

open Filter
open scoped Topology

namespace Prove2MeMinimalDistinctCovers

abbrev Modulus (x : ℕ) := {m : ℕ // m ∈ Finset.Icc 2 x}

abbrev Sys (x : ℕ) := (m : Modulus x) → Option (ZMod m)

def valid {x : ℕ} (S : Sys x) : Prop :=
  (∀ z : ℤ, ∃ m, S m = some (z : ZMod m)) ∧
  (∀ m a, S m = some a → ∃ z : ℤ, (z : ZMod m) = a ∧
    ∀ m', S m' = some (z : ZMod m') → m' = m)

noncomputable def F (x : ℕ) := Nat.card {S : Sys x // valid S}

noncomputable def k (x : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Sys x, valid S ∧
    (Finset.univ.filter fun m => (S m).isSome).card = n}

end Prove2MeMinimalDistinctCovers
