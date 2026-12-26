import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting independent sets by the Moon–Moser recurrence

J. W. Moon and L. Moser, [On a Problem of Turán](https://real.mtak.hu/201267/)
(1962), count cliques. Here we work directly with independent sets of the
complementary graph, and keep the recurrence integral to allow empty levels.
-/

open Finset SimpleGraph

namespace MoonMoserSets

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private def extensions (S : Finset V) : Finset V :=
  univ.filter fun v => v ∉ S ∧ ∀ u ∈ S, ¬H.Adj v u

private lemma mem_ext {v : V} {S : Finset V} :
    v ∈ extensions H S ↔ v ∉ S ∧ ∀ u ∈ S, ¬H.Adj v u := by
  simp [extensions]

/-- Mark the vertex added in passing from one level to the next. -/
private theorem marked (j : ℕ) (w : Finset V → V → ℕ) :
    (∑ T ∈ H.indepSetFinset j, ∑ x ∈ extensions H T, w T x) =
    ∑ S ∈ H.indepSetFinset (j+1), ∑ x ∈ S, w (S.erase x) x := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, x⟩ hp
    simp only [mem_sigma, mem_indepSetFinset_iff, mem_ext] at hp ⊢
    obtain ⟨⟨ind, size⟩, hx, free⟩ := hp
    refine ⟨⟨?_, by rw [card_insert_of_notMem hx, size]⟩, mem_insert_self ..⟩
    intro a ha b hb hab
    simp only [mem_coe, mem_insert] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact False.elim (hab rfl)
    · exact free b hb
    · exact fun h => free a ha h.symm
    · exact ind ha hb hab
  · rintro ⟨S, x⟩ hp
    simp only [mem_sigma, mem_indepSetFinset_iff, mem_ext] at hp ⊢
    obtain ⟨⟨ind, size⟩, hx⟩ := hp
    refine ⟨⟨?_, by rw [card_erase_of_mem hx, size, Nat.add_sub_cancel]⟩,
      notMem_erase _ _, fun y hy => ind hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
    intro a ha b hb
    exact ind (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  · rintro ⟨T, x⟩ hp
    simp only [mem_sigma, mem_ext] at hp
    simp only [erase_insert hp.2.1]
  · rintro ⟨S, x⟩ hp
    simp only [mem_sigma] at hp
    simp only [insert_erase hp.2]
  · rintro ⟨T, x⟩ hp
    simp only [mem_sigma, mem_ext] at hp
    simp only [erase_insert hp.2.1]

private theorem first_moment (j : ℕ) :
    (∑ T ∈ H.indepSetFinset j, #(extensions H T)) =
    (j + 1) * #(H.indepSetFinset (j+1)) := by
  have h := marked H j (fun _ _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [h, sum_const_nat (fun _ hs => (mem_indepSetFinset_iff.mp hs).card_eq), mul_comm]

/-- The empty set is the unique independent set of size zero. -/
theorem at_zero : H.indepSetFinset 0 = {∅} := by
  ext S
  rw [mem_indepSetFinset_iff, mem_singleton]
  exact ⟨fun h => card_eq_zero.mp h.card_eq, by rintro rfl; exact ⟨by simp [isIndepSet_iff], rfl⟩⟩

private theorem at_one : #(H.indepSetFinset 1) = Fintype.card V := by
  have h := first_moment H 0
  rw [at_zero, sum_singleton] at h
  simpa [extensions] using h.symm

private theorem at_two :
    2 * #(H.indepSetFinset 2) + (Fintype.card V + 2 * #H.edgeFinset) =
      Fintype.card V ^ 2 := by
  have h := marked H 0 (fun T v => #(extensions H (insert v T)))
  rw [at_zero, sum_singleton, show extensions H ∅ = univ by ext; simp [extensions]] at h
  have h' : (∑ v, #(extensions H {v})) = 2 * #(H.indepSetFinset 2) := by
    apply Eq.trans h
    rw [← first_moment H 1]
    refine sum_congr rfl fun S hs => ?_
    obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_indepSetFinset_iff.mp hs).card_eq
    simp
  have cost (v : V) : #(extensions H {v}) + (1 + H.degree v) = Fintype.card V := by
    have he : extensions H {v} = univ \ insert v (H.neighborFinset v) := by
      ext w
      simp [extensions, adj_comm (v := w)]
    rw [he, add_comm 1, ← card_neighborFinset_eq_degree,
      ← card_insert_of_notMem (H.notMem_neighborFinset_self v),
      card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have e := sum_congr (s₁ := univ) rfl (fun v _ => cost v)
  rw [sum_add_distrib, sum_add_distrib, h', H.sum_degrees_eq_twice_card_edges] at e
  simpa [sq] using e

/-- A vertex which fails to extend S can extend at most one of the
one-vertex deletions of S. -/
private theorem local_sum (S : Finset V) (j : ℕ) (size : S.card = j + 1) :
    (∑ x ∈ S, #(extensions H (S.erase x))) ≤ Fintype.card V + j * #(extensions H S) := by
  let R := fun v => S.filter fun x => v ∈ extensions H (S.erase x)
  have one (v : V) (bad : v ∉ extensions H S) : (R v).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have a := (mem_ext H).mp (mem_filter.mp hx).2
    have b := (mem_ext H).mp (mem_filter.mp hy).2
    apply bad
    apply (mem_ext H).mpr
    constructor
    · intro hv
      by_cases e : v = x
      · exact b.1 (mem_erase.mpr ⟨e ▸ ne, hv⟩)
      · exact a.1 (mem_erase.mpr ⟨e, hv⟩)
    · intro u hu
      by_cases e : u = x
      · exact b.2 u (mem_erase.mpr ⟨e ▸ ne, hu⟩)
      · exact a.2 u (mem_erase.mpr ⟨e, hu⟩)
  calc
    _ = ∑ x ∈ S, ∑ _v ∈ extensions H (S.erase x), 1 := by simp
    _ = ∑ v, ∑ _x ∈ R v, 1 := sum_comm' (by intro x v; simp [R])
    _ ≤ ∑ v, (1 + j * (if v ∈ extensions H S then 1 else 0)) := by
      apply sum_le_sum
      intro v _
      simp only [sum_const, smul_eq_mul, mul_one]
      split_ifs with hv
      · have h : (R v).card ≤ S.card := card_le_card (filter_subset ..)
        omega
      · simpa using one v hv
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← card_filter, filter_mem_eq_inter, univ_inter]
      simp

/-- The Moon–Moser second-moment inequality, with j+1 at the middle level. -/
theorem recurrence (j : ℕ) :
    ((j+1) * #(H.indepSetFinset (j+1))) ^ 2 ≤
    #(H.indepSetFinset j) * (Fintype.card V * #(H.indepSetFinset (j+1)) +
      j * ((j+2) * #(H.indepSetFinset (j+2)))) := by
  rw [← first_moment H j, ← first_moment H (j+1)]
  refine le_trans (sq_sum_le_card_mul_sum_sq (s := H.indepSetFinset j)
    (f := fun T => #(extensions H T))) (Nat.mul_le_mul_left _ ?_)
  have eq := marked H j (fun T _ => #(extensions H T))
  simp only [sum_const, smul_eq_mul, ← sq] at eq
  rw [eq]
  have h := sum_le_sum (s := H.indepSetFinset (j+1)) fun S hs =>
    local_sum H S j (mem_indepSetFinset_iff.mp hs).card_eq
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ (Fintype.card V), ← mul_sum] at h
  exact h

private lemma ratio_step {p b c a ℓ q j : ℕ} (hj : 0 < j)
    (hc : ((j+1)*b)^2 ≤ p * (a*b + j*((j+2)*c)))
    (ih : ℓ*a*p ≤ ℓ*((j+1)*b) + j*q*p) :
    ℓ*a*b ≤ ℓ*((j+2)*c) + (j+1)*q*b := by
  by_cases hp : p = 0
  · have hb : b = 0 := by
      by_contra ne
      rw [hp, zero_mul] at hc
      exact (Nat.not_le.mpr (by positivity)) hc
    simp [hb]
  apply Nat.le_of_mul_le_mul_left (c := p*j) _ (by positivity)
  nlinarith only [Nat.mul_le_mul_left ℓ hc, Nat.mul_le_mul_right ((j+1)*b) ih]

/-- The Moon–Moser ratio inequality with denominators cleared. For positive
ℓ and a = card V, q / ℓ bounds the average closed neighbourhood size above,
and the average extension count on each nonempty level j is at least a − j q / ℓ. -/
theorem ratio {ℓ q : ℕ}
    (hd : ℓ * (Fintype.card V + 2 * H.edgeFinset.card) ≤ Fintype.card V * q) (j : ℕ) :
    ℓ * Fintype.card V * #(H.indepSetFinset j) ≤
      ℓ * ((j+1) * #(H.indepSetFinset (j+1))) + j * q * #(H.indepSetFinset j) := by
  induction j with
  | zero => simp [at_zero, at_one]
  | succ j ih =>
    cases j with
    | zero =>
      rw [at_one]
      have e := congrArg (ℓ * ·) (at_two H)
      change ℓ * Fintype.card V * Fintype.card V ≤
        ℓ * (2 * #(H.indepSetFinset 2)) + 1 * q * Fintype.card V
      nlinarith only [e, hd]
    | succ j => exact ratio_step (Nat.succ_pos j) (recurrence H (j+1)) ih

end MoonMoserSets
