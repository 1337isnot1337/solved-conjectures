import GrekosSegmentDefs
import GrekosScalarReflect

/-!
# Reflection preserving conditional densities

A mark is unsuitable for a tuple if more than half the chosen
representations use the mark. Count incidences to bound the number
of unsuitable marks, then average over the fibers. The common
translation uses the omission argument of GrekosScalarReflect.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform Finset
open GrekosGroupOrders (Sums mem_sums_diff)
open Pointwise

variable {H α β : Type*} [DecidableEq H] {m : ℕ} {pool : Finset H}

/-- At most 2m marks are forbidden by a strict majority of the rows
when each row forbids at most m marks. -/
theorem few_unsuitable (U : Finset β) (F : β → Finset H)
    (few : ∀ y ∈ U, (F y).card ≤ m) :
    (pool.filter fun c => 2 * (U.filter fun y => c ∉ F y).card < U.card).card ≤ 2*m := by
  let B := pool.filter fun c => 2 * (U.filter fun y => c ∉ F y).card < U.card
  by_cases empty : U.card = 0
  · simp [empty]
  refine Nat.le_of_mul_le_mul_right (c := U.card) ?_ (Nat.pos_of_ne_zero empty)
  change B.card * U.card ≤ 2*m * U.card
  calc
    _ = ∑ _ ∈ B, U.card := by simp
    _ ≤ ∑ c ∈ B, 2 * (U.filter fun y => c ∈ F y).card := by
      refine sum_le_sum fun c hc => ?_
      have := (mem_filter.mp hc).2
      have := card_filter_add_card_filter_not (s := U) (fun y => c ∈ F y)
      omega
    _ = ∑ y ∈ U, 2 * (B.filter fun c => c ∈ F y).card := by
      simp only [card_filter, ← mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ U, 2*m := by
      refine sum_le_sum fun y hy => Nat.mul_le_mul_left 2 ((card_le_card ?_).trans (few y hy))
      exact fun _ hc => (mem_filter.mp hc).2
    _ = _ := by simp [mul_comm]

variable [AddCommGroup H] {T A : Set H}

/-- One common reflection retains at least half the support and half
the rows at each retained tuple, with every value outside the pool sums. -/
theorem reflect_card (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (size : 4*m ≤ pool.card) (S : Finset α) (U : α → Finset β) (f : α → β → H)
    (hf : ∀ t ∈ S, ∀ y ∈ U t, f t y ∈ Sums A m) :
    ∃ (z : H) (V : Finset α) (W : α → Finset β), V ⊆ S ∧ S.card ≤ 2*V.card ∧
      ∀ t ∈ V, W t ⊆ U t ∧ (U t).card ≤ 2*(W t).card ∧
        ∀ y ∈ W t, z - f t y ∈ Sums A m ∧ z - f t y ∉ Sums (↑pool : Set H) m := by
  choose! ρ hρ using hf
  let F (t : α) (y : β) := (ρ t y).toFinset
  let rows (c : H) (t : α) := (U t).filter fun y => c ∉ F t y
  let B (t : α) := pool.filter fun c => 2 * (rows c t).card < (U t).card
  have few (t : α) (ht : t ∈ S) : (B t).card ≤ 2*m :=
    few_unsuitable (U t) (F t) (fun y hy =>
      (Multiset.toFinset_card_le _).trans (hρ t ht y hy).1.le)
  obtain ⟨c, hc, keep⟩ := many_free (by omega : 0 < pool.card) (by omega : 2*(2*m) ≤ pool.card)
    S B few
  obtain ⟨z, hz⟩ := reflect_away hyp hc (S.sigma U) (fun p => f p.1 p.2)
  refine ⟨z, _, rows c, filter_subset _ _, keep, ?_⟩
  intro t ht
  obtain ⟨ht, good⟩ := mem_filter.mp ht
  refine ⟨filter_subset _ _, le_of_not_gt fun lt => good (mem_filter.mpr ⟨hc,lt⟩), ?_⟩
  intro y hy
  obtain ⟨hy, free⟩ := mem_filter.mp hy
  obtain ⟨len, inside, sum⟩ := hρ t ht y hy
  refine hz ⟨t,y⟩ (mem_sigma.mpr ⟨ht,hy⟩) ?_
  change f t y ∈ Sums (A \ {c}) m
  rw [← sum]
  exact mem_sums_diff len inside fun _ hx eq => free (Multiset.mem_toFinset.mpr (eq ▸ hx))

end GrekosScalar
