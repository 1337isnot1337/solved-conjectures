import Conjectures.ZakGraphPacking.SquareMain

/-!
# Żak's graph packing conjecture for large orders

Two graphs of the same order pack (`ZakGraphPacking.Packs`) when a bijection of their vertices
sends every edge of the first graph to a non-edge of the second. The final statements, all for
sufficiently large order `n` and with no cited theorem assumed, are:

* `mixed_theorem`: if the larger maximum degree `M` satisfies `M ≤ n - 2` and
  `e(G) + e(H) + M ≤ 3n - 6`, then the graphs fail to pack exactly when each is a triangle and a
  star on `n - 3` vertices; `zak_large_order` is the bound `3n - 7`, `mixed_sharp` its sharpness.
* `size_theorem`: for `M ≤ (1 - γ) n` and `e(G) + e(H) ≤ 3n - 8` the nonpacking pairs are those of
  `SizeExc`; `size_theorem_sharp` shows that they occur for every `γ ≤ 1/3`.
* `square_theorem`: a nonpacking pair with `M = n - s ≤ n - 2` and at most `(3 - ε) n` edges has at
  least `2 (n - s) + (s - 1) √s` edges, with the equality case; `square_equality_iff` adds that the
  extremal pairs do not pack.
* `self_packing`: if `e(F) + Δ(F) ≤ 2n - 6`, then `F` fails to pack with itself exactly when it is
  two copies of `K₄` and a star on `n - 8` vertices.

`extend_bounded`, `first_extension` and `second_extension` are the extension facts of the written
proofs.
-/

namespace ZakGraphPacking

/-!
## The counterexample of order twelve

Győri, Kostochka, McConvey and Yager observed that four disjoint triangles do not pack with a
clique of order five and seven isolated vertices, so the threshold in `zak_large_order` cannot be
dropped.
-/

open Finset SimpleGraph
open scoped Classical

/-- Four disjoint triangles. -/
def fourTriangles : SimpleGraph (Fin 12) where
  Adj a b := a ≠ b ∧ a.val / 3 = b.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A clique of order five and seven isolated vertices. -/
def fiveClique : SimpleGraph (Fin 12) where
  Adj a b := a ≠ b ∧ a.val < 5 ∧ b.val < 5
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma degree_fourTriangles (x : Fin 12) : fourTriangles.degree x = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have : fourTriangles.neighborFinset x =
      univ.filter fun b : Fin 12 => x ≠ b ∧ x.val / 3 = b.val / 3 := by
    ext b; rw [mem_neighborFinset, mem_filter]; simp [fourTriangles]
  rw [this]; clear this; revert x; decide

lemma degree_fiveClique (x : Fin 12) : fiveClique.degree x = if x.val < 5 then 4 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  have : fiveClique.neighborFinset x =
      univ.filter fun b : Fin 12 => x ≠ b ∧ x.val < 5 ∧ b.val < 5 := by
    ext b; rw [mem_neighborFinset, mem_filter]; simp [fiveClique]
  rw [this]; clear this; revert x; decide

theorem not_packs_order_twelve : ¬ Packs fourTriangles fiveClique := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 5 => (⟨(f.symm ⟨i.val, by omega⟩).val / 3, by omega⟩ : Fin 4)) (by simp)
  have hne : (⟨a.val, by omega⟩ : Fin 12) ≠ ⟨b.val, by omega⟩ := fun e =>
    hab (Fin.ext (Fin.mk.inj_iff.mp e))
  refine hf _ _ ⟨f.symm.injective.ne hne, Fin.mk.inj_iff.mp h⟩ ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨hne, a.isLt, b.isLt⟩

/-- **The counterexample of order twelve** to the bound `3n - 7`: here the sum is `3n - 10`. -/
theorem order_twelve_counterexample :
    ∃ G H : SimpleGraph (Fin 12), max G.maxDegree H.maxDegree + 2 ≤ 12 ∧
      G.edgeFinset.card + H.edgeFinset.card + max G.maxDegree H.maxDegree + 10 = 3 * 12 ∧
      ¬ Packs G H := by
  have e1 := fourTriangles.sum_degrees_eq_twice_card_edges
  have e2 := fiveClique.sum_degrees_eq_twice_card_edges
  simp only [degree_fourTriangles] at e1
  simp only [degree_fiveClique] at e2
  have s1 : ∑ _x : Fin 12, 2 = 24 := by decide
  have s2 : ∑ x : Fin 12, (if x.val < 5 then 4 else 0) = 20 := by decide
  have d1 : fourTriangles.maxDegree ≤ 2 := maxDegree_le_of_forall_degree_le _ _ fun x =>
    (degree_fourTriangles x).le
  have d2 : fiveClique.maxDegree ≤ 4 := maxDegree_le_of_forall_degree_le _ _ fun x => by
    rw [degree_fiveClique]; split_ifs <;> omega
  have d3 := fiveClique.degree_le_maxDegree 0
  rw [degree_fiveClique] at d3
  norm_num at d3
  exact ⟨fourTriangles, fiveClique, by omega, by omega, not_packs_order_twelve⟩

end ZakGraphPacking
