import Conjectures.GrekosUniformPlan
import Conjectures.GrekosGrowthTranslatable

/-! A single bound on exceptional deletions for each h ≥ 2.
The relative form uses only one direction of the translation
hypothesis. This also handles an additive semigroup in its group
of differences. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (nsmul_eq_sums)
open Pointwise
open scoped symmDiff
universe u
noncomputable section

theorem bound {h : ℕ} (hh : 2 ≤ h) :
    ∃ K : ℕ, ∀ {G : Type u} [AddCommGroup G] (T A : Set G),
      (∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) → (T \ h • A).Finite →
      let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
      E.Finite ∧ E.ncard ≤ K := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  have hm : 1 ≤ m := by omega
  obtain ⟨K,hK⟩ := pool_bound.{u} hm
  refine ⟨K, ?_⟩
  intro G _ T A shift base E
  rw [nsmul_eq_sums] at base
  have small : ∀ p : Finset G, ↑p ⊆ E → p.card ≤ K := by
    intro p sub
    refine hK (T := T) (A := A) ⟨hm,shift,base,?_⟩
    intro c hc
    obtain ⟨ha,he⟩ := sub hc
    rw [show 2*(m+1)-1 = 2*m+1 by omega, nsmul_eq_sums] at he
    exact ⟨ha,he⟩
  have fin : E.Finite := by
    by_contra bad
    obtain ⟨p,hp,sz⟩ := (Set.not_finite.mp bad).exists_subset_card_eq (K+1)
    have := small p hp
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact small _ (by simp)

/-- Uniform bound under symmetric difference with every translate. -/
theorem uniform_bound {h : ℕ} (hh : 2 ≤ h) :
    ∃ K : ℕ, ∀ {G : Type u} [AddCommGroup G] (T A : Set G),
      (∀ g : G, ((T + {g}) ∆ T).Finite) → (T \ h • A).Finite →
      let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
      E.Finite ∧ E.ncard ≤ K := by
  obtain ⟨K,hK⟩ := bound.{u} hh
  refine ⟨K, ?_⟩
  intro G _ T A diff
  apply hK T A
  intro g
  apply (diff g).subset
  rintro n ⟨hn,he⟩
  refine Set.mem_symmDiff.mpr (Or.inr ⟨hn,fun h => he ?_⟩)
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
  rw [Set.mem_singleton_iff] at hy
  rwa [hy,add_sub_cancel_right]

/-- The corresponding exceptional-set bound in a translatable semigroup. -/
theorem semigroup_bound {h : ℕ} (hh : 2 ≤ h) :
    ∃ K : ℕ, ∀ {G : Type u} [AddCommGroup G] (T A : Set G),
      (∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) → T - T = Set.univ →
      (∀ a ∈ T, (T \ (T + {a})).Finite) → (T \ h • A).Finite →
      let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
      E.Finite ∧ E.ncard ≤ K := by
  obtain ⟨K,hK⟩ := bound.{u} hh
  refine ⟨K, ?_⟩
  intro G _ T A closed diff shift
  exact hK T A (translatable closed diff shift)

end
end GrekosOrderGrowth.Uniform
