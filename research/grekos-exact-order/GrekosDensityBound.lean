import GrekosDensityMoves
import GrekosDensityGrow
import GrekosDensityShifts
import GrekosDensityGrid
import Conjectures.GrekosGrowthTranslatable

/-!
# A doubly exponential bound on deletions failing at order 2h − 1

The finite-pool formulation and the last change of variables follow
GrekosUniformPlan and GrekosUniformBound. The bound here is explicit.
-/
namespace GrekosDensity
open GrekosOrderGrowth.Uniform GrekosGroupOrders
open Pointwise
open scoped symmDiff

variable {H : Type*} [AddCommGroup H]

/-- The array argument rules out the specified number of bad elements. -/
theorem pool_lt [DecidableEq H] {T A : Set H} {m : ℕ} {pool : Finset H}
    (hm : 2 ≤ m) (hyp : Hyp T A m pool) : pool.card < (P m + m) * N m := by
  by_contra! many
  have hn : 0 < P m + m := by omega
  have hN : 0 < N m := Nat.pow_pos (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  have sz : 2*m*G m ≤ pool.card :=
    (reflection_capacity hm).2.trans ((Nat.le_mul_of_pos_left _ hn).trans many)
  have hd : d m + 1 ≤ pool.card := by
    have hp : d m ≤ P m := by
      unfold d P
      have hpow := Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 5)
      omega
    exact (show d m + 1 ≤ P m + m by omega).trans
      ((Nat.le_mul_of_pos_right _ hN).trans many)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d m + 1)) ≤ Fintype.card pool by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hd)
  let a : Fin (d m) → H := fun i => (b i.castSucc).val
  let e := (b (Fin.last (d m))).val
  have ha : Function.Injective a := by
    intro i j hij
    exact Fin.castSucc_injective _ (b.injective (Subtype.ext hij))
  have haC : ∀ i, Bad T A m (a i) := fun i => hyp.bad _ (b i.castSucc).property
  have he : e ∈ A := (hyp.bad _ (b (Fin.last (d m))).property).1
  have hea : ∀ i, e ≠ a i :=
    fun i h => Fin.castSucc_ne_last i (b.injective (Subtype.ext h.symm))
  obtain ⟨S,hS⟩ := hyp.sides (P m + m) (N m) many
  have mov := moves_of_pool hm hn hyp sz hS
  obtain ⟨I,f,hi,hp,act⟩ := grow hm rfl hS mov
  obtain ⟨z,U,M,_,hu,hM,hf⟩ :=
    attach_grid hm mov I f hi hp act a (fun i => (haC i).1) e he
  obtain ⟨t,ht⟩ : U.Nonempty := Finset.card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos hN) hu))
  have hag : ∀ i, a i ∈ guardSet pool S := fun i =>
    Finset.mem_union_left _ (b i.castSucc).property
  refine grid_contradiction hm hyp a ha haC hag e he hea (z + f t) (M t)
    (hM t ht).2 (fun w hw => ?_)
  rw [add_assoc]
  exact hf t ht w hw

/-- The relative bound requires only one direction of the translation hypothesis. -/
theorem relative_bound {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (P (h-1) + (h-1)) * N (h-1) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  have hm : 2 ≤ m := by omega
  intro E
  rw [nsmul_eq_sums] at base
  have small : ∀ p : Finset H, ↑p ⊆ E → p.card < (P m + m) * N m := by
    intro p sub
    refine pool_lt (T := T) (A := A) hm ⟨by omega,shift,base,?_⟩
    intro c hc
    obtain ⟨ha,he⟩ := sub hc
    rw [show 2*(m+1)-1 = 2*m+1 by omega, nsmul_eq_sums] at he
    exact ⟨ha,he⟩
  have fin : E.Finite := by
    by_contra bad
    obtain ⟨p,hp,sz⟩ := (Set.not_finite.mp bad).exists_subset_card_eq ((P m + m) * N m)
    exact (small p hp).ne sz
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin, Nat.succ_sub_one]
  exact small _ (by simp)

/-- Explicit count for a translation-invariant set up to finite symmetric differences. -/
theorem uniform_bound {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2^2^(6*(h-1)^5) := by
  have shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite := by
    intro g
    apply (diff g).subset
    rintro n ⟨hn,he⟩
    refine Set.mem_symmDiff.mpr (Or.inr ⟨hn,fun h => he ?_⟩)
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
    rw [Set.mem_singleton_iff] at hy
    rwa [hy,add_sub_cancel_right]
  obtain ⟨fin,sz⟩ := relative_bound hh T A shift base
  exact ⟨fin,sz.trans_le (pool_size (by omega))⟩

/-- The same count in a translatable semigroup in its group of differences. -/
theorem semigroup_bound {h : ℕ} (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2^2^(6*(h-1)^5) := by
  obtain ⟨fin,sz⟩ := relative_bound hh T A (translatable closed diff shift) base
  exact ⟨fin,sz.trans_le (pool_size (by omega))⟩

end GrekosDensity
