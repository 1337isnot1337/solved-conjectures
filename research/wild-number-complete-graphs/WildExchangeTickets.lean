import WildExchangeScore

/-!
# Paying once for all failed tests

Index a family of layouts with weights. A test can charge the
weight of the layouts it spoils plus a fixed amount to a set of
resources. When different tests have disjoint resources, the sum of
all prices covers all the spoiled layouts plus the fixed amounts.
A bound on each weight then gives a lower bound on the number of
winning indices.

For a one-factorization the tests are its colours. A colour
draws on just the prices of its own directed edges.
-/

namespace WildExchange
open Finset

variable {I A C : Type*} [DecidableEq C] [Fintype C]

theorem weight_bound (pool : Finset I) (used : Finset A) (cost : C → ℕ) (base : ℕ)
    (wt : I → ℕ) (scope : A → Finset C) (miss : A → I → Prop)
    [∀ a, DecidablePred (miss a)] (wins : I → Prop) [DecidablePred wins]
    (separate : (used : Set A).PairwiseDisjoint scope)
    (price : ∀ a ∈ used, (∑ i ∈ pool.filter (miss a), wt i) + base ≤ ∑ c ∈ scope a, cost c)
    (cover : ∀ i ∈ pool, ¬wins i → ∃ a ∈ used, miss a i) :
    (∑ i ∈ pool, wt i) + used.card*base ≤ (∑ c, cost c) + ∑ i ∈ pool.filter wins, wt i := by
  have cap : (∑ a ∈ used, ∑ i ∈ pool.filter (miss a), wt i) + used.card*base ≤ ∑ c, cost c := by
    rw [← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine (sum_le_sum price).trans ?_
    rw [← sum_biUnion separate]
    exact sum_le_sum_of_subset (subset_univ _)
  have h (i : I) (hi : i ∈ pool) :
      wt i ≤ (∑ a ∈ used, if miss a i then wt i else 0) + if wins i then wt i else 0 := by
    by_cases ok : wins i
    · rw [ite_eq_left ok]
      exact Nat.le_add_left _ _
    obtain ⟨a,h₁,h₂⟩ := cover i hi ok
    rw [ite_eq_right ok,add_zero]
    have b := single_le_sum (f := fun a => if miss a i then wt i else 0)
      (fun _ _ => Nat.zero_le _) h₁
    rwa [ite_eq_left h₂] at b
  have score := sum_le_sum h
  rw [sum_add_distrib,sum_comm,← sum_filter] at score
  simp_rw [← sum_filter] at score
  refine (Nat.add_le_add_right score (used.card*base)).trans ?_
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right cap _

theorem winning_count (pool : Finset I) (used : Finset A) (cost : C → ℕ) (base : ℕ)
    (wt : I → ℕ) (scope : A → Finset C) (miss : A → I → Prop)
    [∀ a, DecidablePred (miss a)] (wins : I → Prop) [DecidablePred wins] (top n : ℕ)
    (separate : (used : Set A).PairwiseDisjoint scope)
    (price : ∀ a ∈ used, (∑ i ∈ pool.filter (miss a), wt i) + base ≤ ∑ c ∈ scope a, cost c)
    (cover : ∀ i ∈ pool, ¬wins i → ∃ a ∈ used, miss a i)
    (le : ∀ i ∈ pool, wt i ≤ top)
    (margin : (∑ c, cost c) + n*top < (∑ i ∈ pool, wt i) + used.card*base) :
    n < (pool.filter wins).card := by
  have h := weight_bound pool used cost base wt scope miss wins separate price cover
  have w : (∑ i ∈ pool.filter wins, wt i) ≤ ∑ _i ∈ pool.filter wins, top :=
    sum_le_sum fun i hi => le i (mem_filter.mp hi).1
  rw [sum_const,Nat.nsmul_eq_mul] at w
  by_contra small
  have := Nat.mul_le_mul_right top (le_of_not_gt small)
  omega

end WildExchange
