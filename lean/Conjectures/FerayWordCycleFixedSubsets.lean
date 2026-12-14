import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Fixed subsets are exactly the unions of cycles, including cycles of length one. -/

namespace FerayConjugatePowerWord.Cycles

open scoped Pointwise

/-- The number of cycles in a permutation, counting each fixed point as one cycle. -/
noncomputable def cycleCount {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))

private theorem fixed_iff_constant_on_cycles {n : ℕ} (g : Equiv.Perm (Fin n))
    (s : Set (Fin n)) :
    s ∈ MulAction.fixedBy (Set (Fin n)) g ↔ Equiv.Perm.SameCycle.setoid g ≤ Setoid.ker s := by
  constructor
  · intro hs x y hxy
    obtain ⟨k, rfl⟩ := hxy
    have hk := MulAction.mem_fixedBy_zpow hs k
    exact propext (((MulAction.set_mem_fixedBy_iff s (g ^ k)).mp hk x).symm)
  · intro hs
    apply (MulAction.set_mem_fixedBy_iff s g).mpr
    intro x
    have hsame : g.SameCycle x (g x) := ⟨1, by simp⟩
    have hmem : s x = s (g x) := hs hsame
    exact (iff_of_eq hmem).symm

/-- Choosing an invariant subset amounts to choosing any subset of the cycle quotient. -/
theorem card_fixedSubsets {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Set (Fin n)) g) = 2 ^ cycleCount g := by
  classical
  let r := Equiv.Perm.SameCycle.setoid g
  let e : MulAction.fixedBy (Set (Fin n)) g ≃ Set (Quotient r) :=
    (Equiv.subtypeEquivRight (fixed_iff_constant_on_cycles g)).trans (Setoid.liftEquiv r)
  let _ := Fintype.ofFinite (Quotient r)
  rw [Nat.card_congr e]
  change Nat.card (Set (Quotient r)) = 2 ^ Nat.card (Quotient r)
  simp only [Nat.card_eq_fintype_card, Fintype.card_set]

end FerayConjugatePowerWord.Cycles
