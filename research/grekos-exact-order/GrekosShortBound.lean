import GrekosShortAssembly
import GrekosScalarNat

/-!
# Exceptional deletions using short representations

The passage from finite pools to relative bases follows GrekosScalarBound.
The same argument applies to translatable semigroups and to asymptotic
bases of the natural numbers, without excluding essential elements.
-/
namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders
open Pointwise
open scoped symmDiff

variable {H : Type*} [AddCommGroup H] {h b t : ℕ}

/-- The relative bound requires only one direction of the translation hypothesis. -/
theorem short_relative_bound
    (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t) (hn : (h-1)^2 ≤ 2^b)
    (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b := by
  classical
  have mlarge : 2 ≤ h-1 := (by decide : 2 ≤ 16^2).trans
    ((Nat.pow_le_pow_left hb 2).trans hm)
  obtain ⟨fin,sz⟩ := relative_from_pool (by omega : 3 ≤ h) T A shift base
    (fun _ hyp => short_pool_lt hb hm ht hn hyp)
  exact ⟨fin,Nat.le_of_lt_succ sz⟩

/-- Explicit count for a translation-invariant set up to finite symmetric differences. -/
theorem short_uniform_rate
    (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t) (hn : (h-1)^2 ≤ 2^b)
    (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b := by
  exact short_relative_bound hb hm ht hn T A (shift_of_symm_diff diff) base

/-- The new estimate also holds for translatable semigroups. -/
theorem short_semigroup_rate
    (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t) (hn : (h-1)^2 ≤ 2^b)
    (T A : Set H)
    (closed : ∀ a ∈ T, ∀ c ∈ T, a+c ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b :=
  short_relative_bound hb hm ht hn T A (translatable closed diff shift) base

/-- Quantitative exceptional-deletion bound for asymptotic bases of ℕ. -/
theorem short_nat_rate
    (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t) (hn : (h-1)^2 ≤ 2^b)
    (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b := by
  exact nat_transfer (· ≤ 6*(h-1)^2*batchN (h-1) b) A base
    (short_uniform_rate hb hm ht hn _ _ nat_translate)

end GrekosScalar
