import Conjectures.ListColourUniversal.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Fin

/-!
# The graphs built in rounds

The graph `roundGraph y` has the vertices `(t, b, i)` for `t : ℕ`, `b : Fin r` and `i : Fin d`,
where `d = e + 3`. The vertices with the same `t` and `b` form a clique `K_d`, and every vertex of
round `t + 2` is joined to one earlier vertex, which lies in round `t` or `t + 1` and is given by
the bijection `y t`. The rounds `0` and `1` have no edges to earlier vertices; they replace the
starting graph `J₀` of the written proof. We show that all these graphs are `d`-choosable and have
maximum degree at most `d + 2`.
-/

namespace ListColourUniversal

open Finset

/-- The `r d` vertices to which round `t + 2` is attached. Here `u` lists round `t` and `v` lists
round `t + 1`. We take the vertices `(b, i)` of round `t + 1` with `i ≠ d - 1` and the vertices
`(b, 0)` of round `t`. -/
def port {r e : ℕ} {X : Type*} (u v : Fin r × Fin (e + 3) → X) (p : Fin r × Fin (e + 3)) : X :=
  if p.2 = Fin.last (e + 2) then u (p.1, 0) else v p

/-- The graph `G_y` of Section 1. -/
def roundGraph {r e : ℕ} (y : ℕ → Equiv.Perm (Fin r × Fin (e + 3))) :
    SimpleGraph (ℕ × Fin r × Fin (e + 3)) :=
  SimpleGraph.fromRel fun v w => (v.1 = w.1 ∧ v.2.1 = w.2.1) ∨
    ∃ t, v.1 = t + 2 ∧ w = port (fun q => (t, q)) (fun q => (t + 1, q)) (y t v.2)

variable {r e : ℕ} (y : ℕ → Equiv.Perm (Fin r × Fin (e + 3)))

lemma port_injective (t : ℕ) : Function.Injective
    (port (r := r) (e := e) (fun q => (t, q)) (fun q => (t + 1, q))) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  simp only [port] at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq, true_and, and_true] at h
    exact Prod.ext h (h1.trans h2.symm)
  · simp at h
  · simp at h
  · simpa using h

/-- The at most two neighbours of a vertex in later rounds. -/
def later (v : ℕ × Fin r × Fin (e + 3)) : Finset (ℕ × Fin r × Fin (e + 3)) :=
  (if v.2.2 = 0 then {(v.1 + 2, (y v.1).symm (v.2.1, Fin.last (e + 2)))} else ∅) ∪
    (if v.2.2 = Fin.last (e + 2) then ∅ else {(v.1 + 1, (y (v.1 - 1)).symm v.2)})

/-- The at most one neighbour of a vertex in earlier rounds. -/
def earlier (v : ℕ × Fin r × Fin (e + 3)) : Finset (ℕ × Fin r × Fin (e + 3)) :=
  {port (fun q => (v.1 - 2, q)) (fun q => (v.1 - 2 + 1, q)) (y (v.1 - 2) v.2)}

/-- The other vertices of the block of `v`. -/
def block (v : ℕ × Fin r × Fin (e + 3)) : Finset (ℕ × Fin r × Fin (e + 3)) :=
  (univ.erase v.2.2).image fun i => (v.1, v.2.1, i)

lemma roundGraph_adj {v w : ℕ × Fin r × Fin (e + 3)} (h : (roundGraph y).Adj v w) :
    w ∈ block v ∨ (w ∈ earlier y v ∧ w.1 < v.1) ∨ (w ∈ later y v ∧ v.1 < w.1) := by
  have hblock : v ≠ w → v.1 = w.1 → v.2.1 = w.2.1 → w ∈ block v := by
    intro hne h1 h2
    refine mem_image.2 ⟨w.2.2, mem_erase.2 ⟨fun h3 => hne ?_, mem_univ _⟩, ?_⟩
    · exact Prod.ext h1 (Prod.ext h2 h3.symm)
    · exact Prod.ext h1 (Prod.ext h2 rfl)
  rw [roundGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, (⟨h1, h2⟩ | ⟨t, h1, h2⟩) | (⟨h1, h2⟩ | ⟨t, h1, h2⟩)⟩ := h
  · exact Or.inl (hblock hne h1 h2)
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [earlier, mem_singleton, h2, h1, Nat.add_sub_cancel]
    · rw [h2, h1, port]; split_ifs <;> simp
  · exact Or.inl (hblock hne h1.symm h2.symm)
  · refine Or.inr (Or.inr ?_)
    obtain ⟨s, q⟩ := w
    simp only at h1 h2
    subst h1
    simp only [port] at h2
    split_ifs at h2 with h3
    · subst h2
      refine ⟨mem_union_left _ ?_, by simp⟩
      simp only [ite_true, mem_singleton, Prod.mk.injEq, true_and]
      rw [← h3]; simp
    · subst h2
      refine ⟨mem_union_right _ ?_, by simp⟩
      simp [h3]

/-- Every vertex of `G_y` has at most `d + 2` neighbours. -/
theorem roundGraph_degree (v : ℕ × Fin r × Fin (e + 3)) :
    ((roundGraph y).neighborSet v).Finite ∧
      ((roundGraph y).neighborSet v).ncard ≤ (e + 3) + 2 := by
  have hsub : (roundGraph y).neighborSet v ⊆ (block v ∪ (earlier y v ∪ later y v) : Finset _) := by
    intro w hw
    rcases roundGraph_adj y hw with h | h | h
    · exact mem_coe.2 (mem_union_left _ h)
    · exact mem_coe.2 (mem_union_right _ (mem_union_left _ h.1))
    · exact mem_coe.2 (mem_union_right _ (mem_union_right _ h.1))
  refine ⟨(finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  have h1 : #(block v) ≤ e + 2 := card_image_le.trans (by simp [card_erase_of_mem])
  have h2 : #(earlier y v) = 1 := card_singleton _
  have h3 : #(later y v) ≤ 2 := by
    refine (card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_) <;>
      split_ifs <;> simp
  have h4 := card_union_le (block v) (earlier y v ∪ later y v)
  have h5 := card_union_le (earlier y v) (later y v)
  omega

/-- **Lemma 1.** Every graph `G_y` is `d`-choosable. In any finite set of vertices take a vertex of
the earliest round that occurs, with the largest index in its block. It has at most `d - 1`
neighbours in the set. -/
theorem roundGraph_choosable : Choosable (roundGraph y) (e + 3) := by
  refine Degenerate.choosable (D := e + 2) fun S hS => ?_
  obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image S (fun v => v.1) hS
  obtain ⟨v, hv, hmax⟩ := exists_max_image (S.filter fun v => v.1 = v₀.1) (fun v => v.2.2)
    ⟨v₀, by simp [hv₀]⟩
  obtain ⟨hvS, hvl⟩ := mem_filter.1 hv
  refine ⟨v, hvS, ?_⟩
  have hsub : {u ∈ (S : Set _) | (roundGraph y).Adj v u} ⊆
      (((univ.filter fun i => i < v.2.2).image fun i => (v.1, v.2.1, i)) ∪ later y v :
        Finset _) := by
    rintro w ⟨hwS, hw⟩
    rcases roundGraph_adj y hw with h | h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      refine mem_coe.2 (mem_union_left _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩))
      exact lt_of_le_of_ne (hmax _ (mem_filter.2 ⟨hwS, hvl⟩)) (ne_of_mem_erase hi)
    · have := hmin w hwS
      omega
    · exact mem_coe.2 (mem_union_right _ h.1)
  refine (Set.ncard_le_ncard hsub (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_union_le _ _).trans ?_
  have h1 : #((univ.filter fun i => i < v.2.2).image fun i => (v.1, v.2.1, i)) ≤ (v.2.2 : ℕ) := by
    refine card_image_le.trans ?_
    rw [show (univ.filter fun i => i < v.2.2) = Iio v.2.2 by ext i; simp, Fin.card_Iio]
  have h2 : #(later y v) ≤ (if v.2.2 = 0 then 1 else 0) +
      if v.2.2 = Fin.last (e + 2) then 0 else 1 := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;> split_ifs <;> simp
  have h3 := v.2.2.2
  refine (Nat.add_le_add h1 h2).trans ?_
  by_cases h4 : v.2.2 = 0
  · have : v.2.2 ≠ Fin.last (e + 2) := by rw [h4]; exact Fin.ne_of_val_ne (by simp)
    simp only [h4] at this ⊢
    simp [this]
  · by_cases h5 : v.2.2 = Fin.last (e + 2)
    · rw [ite_eq_right h4, ite_eq_left h5]; omega
    · have : (v.2.2 : ℕ) ≠ e + 2 := fun h => h5 (Fin.ext h)
      simp only [h4, h5, ite_false]
      omega

end ListColourUniversal
