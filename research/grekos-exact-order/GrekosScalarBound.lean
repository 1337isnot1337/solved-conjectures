import GrekosScalarBox
import Conjectures.GrekosGrowthTranslatable

/-!
# A doubly exponential bound on deletions failing at order 2h − 1

The finite-pool formulation and the last change of variables follow
GrekosUniformPlan and GrekosUniformBound. The bound here is explicit.
-/
namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders
open Pointwise
open scoped symmDiff

variable {H : Type*} [AddCommGroup H]

/-- Transfer any uniform estimate for finite pools to the whole exceptional set. -/
theorem relative_from_pool {u h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite)
    (cert : ∀ p, Hyp T A (h-1) p → p.card < u) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < u := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  intro E
  rw [nsmul_eq_sums] at base
  have small : ∀ p : Finset H, ↑p ⊆ E → p.card < u := by
    intro p sub
    refine cert p ⟨by omega,shift,base,?_⟩
    intro c hc
    obtain ⟨ha,he⟩ := sub hc
    rw [show 2*(m+1)-1 = 2*m+1 by omega, nsmul_eq_sums] at he
    exact ⟨ha,he⟩
  have fin : E.Finite := by
    by_contra bad
    obtain ⟨p,hp,sz⟩ := (Set.not_finite.mp bad).exists_subset_card_eq (u)
    exact (small p hp).ne sz
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact small _ (by simp)

/-- The relative bound requires only one direction of the translation hypothesis. -/
theorem relative_bound {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < dim (h-1) + 1 := by
  classical
  exact relative_from_pool hh T A shift base (fun _ hyp => pool_lt (by omega) hyp)

/-- A finite symmetric difference suffices for one-sided translation. -/
theorem shift_of_symm_diff {T : Set H} (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) :
    ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite := by
  intro g
  apply (diff g).subset
  rintro n ⟨hn,he⟩
  refine Set.mem_symmDiff.mpr (Or.inr ⟨hn,fun h => he ?_⟩)
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
  rw [Set.mem_singleton_iff] at hy
  rwa [hy,add_sub_cancel_right]

/-- Explicit count for a translation-invariant set up to finite symmetric differences. -/
theorem uniform_pool {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < dim (h-1) + 1 := by
  exact relative_bound hh T A (shift_of_symm_diff diff) base

/-- The new estimate for every order h ≥ 3. -/
theorem uniform_rate {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2*(16*(h-1)^2)^(2^h) := by
  obtain ⟨fin,sz⟩ := uniform_pool hh T A diff base
  have rate := pool_size (show 2 ≤ h-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at rate
  exact ⟨fin,sz.trans_le rate⟩

/-- The new estimate also holds for translatable semigroups. -/
theorem semigroup_rate {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2*(16*(h-1)^2)^(2^h) := by
  obtain ⟨fin,sz⟩ := relative_bound hh T A (translatable closed diff shift) base
  have rate := pool_size (show 2 ≤ h-1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at rate
  exact ⟨fin,sz.trans_le rate⟩

end GrekosScalar
