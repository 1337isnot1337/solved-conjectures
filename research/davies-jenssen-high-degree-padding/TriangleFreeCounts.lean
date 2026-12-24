import TriangleFreeResidual

/-!
# Summing the local bounds

Edges are counted in both directions, in the convention of the published
`rk_residual` lemma. The two endpoints make equal total contributions.
-/

open Finset SimpleGraph

namespace TriangleFreeIndependenceRatio.Thinning
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma total_avail (hG : G.CliqueFree 3) :
    total G (fun J => (avail G J).card) =
      ∑ K ∈ indepSets G, ∑ v ∈ avail G K, (x + z ^ (nbr G K v).card) := by
  classical
  have h (J : Finset V) : ((avail G J).card : ℚ) =
      ∑ v, if Disjoint J (closed G v) then (1 : ℚ) else 0 := by
    simp only [closed_avoid, ← sum_filter]
    simp
  simp_rw [h]
  rw [total_sum, sum_comm' (s := indepSets G) (t' := (univ : Finset V))
    (s' := fun v => (indepSets G).filter (fun K => Disjoint K (closed G v)))
    (by intro K v; simp [closed_avoid])]
  refine sum_congr rfl fun v _ => ?_
  rw [group_disjoint]
  exact sum_congr rfl fun K hK => vertex_ways hG (closed_avoid.mp (mem_filter.mp hK).2)

open Classical in
def adjList (G : SimpleGraph V) (u : V) := univ.filter (G.Adj u)

omit [DecidableEq V] in
lemma adj_mem {v u : V} : v ∈ adjList G u ↔ G.Adj u v := by
  classical
  simp [adjList]

lemma double_swap (G : SimpleGraph V) (u v : V) (S : Finset (Finset V)) (f : Finset V → ℚ) :
    ∑ K ∈ S.filter (fun K => Disjoint K (closed G u ∪ closed G v)), f K =
      ∑ K ∈ S, if u ∈ avail G K ∧ v ∈ avail G K then f K else 0 := by
  simp only [sum_filter, Finset.disjoint_union_right, closed_avoid]

lemma edge_indicator (G : SimpleGraph V) (K : Finset V) (f : V → V → ℚ) :
    ∑ u ∈ avail G K, ∑ v ∈ nbr G K u, f u v =
      ∑ u, ∑ v ∈ adjList G u,
        if u ∈ avail G K ∧ v ∈ avail G K then f u v else 0 := by
  classical
  rw [← sum_filter_of_ne (s := univ) (p := fun u => u ∈ avail G K)]
  · simp only [filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun u hu => ?_
    have he : (adjList G u).filter (fun v => v ∈ avail G K) = nbr G K u := by
      ext v
      simp [mem_nbr, adj_mem, and_comm]
    simp only [hu, true_and, ← sum_filter, he]
  · intro u _ hn
    by_contra h
    exact hn (sum_eq_zero fun v _ => by simp [h])

lemma degree_count (G : SimpleGraph V) (J : Finset V) :
    ∑ u ∈ avail G J, ((nbr G J u).card : ℚ) =
      ∑ u, ∑ v ∈ adjList G u,
        if Disjoint J (closed G u ∪ closed G v) then (1 : ℚ) else 0 := by
  simpa [Finset.disjoint_union_right, closed_avoid] using edge_indicator G J (fun _ _ => 1)

lemma total_degree_eq (G : SimpleGraph V) :
    total G (fun J => ∑ u ∈ avail G J, ((nbr G J u).card : ℚ)) =
      ∑ K ∈ indepSets G, ∑ u ∈ avail G K, ∑ v ∈ nbr G K u,
        ways G (avail G K ∩ (closed G u ∪ closed G v)) := by
  simp_rw [degree_count, total_sum, group_disjoint, double_swap]
  simp_rw [edge_indicator]
  rw [sum_comm (s := indepSets G)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma price_sum (G : SimpleGraph V) (K : Finset V) :
    ∑ u ∈ avail G K, ∑ v ∈ nbr G K u,
      (price (nbr G K u).card + price (nbr G K v).card) / 2 =
      ∑ u ∈ avail G K, (nbr G K u).card * price (nbr G K u).card := by
  have sy : ∑ u ∈ avail G K, ∑ v ∈ nbr G K u, price (nbr G K v).card =
      ∑ v ∈ avail G K, ∑ _u ∈ nbr G K v, price (nbr G K v).card := by
    refine sum_comm' ?_
    intro u v
    simp only [mem_nbr]
    constructor
    · rintro ⟨a, b, e⟩
      exact ⟨⟨a, e.symm⟩, b⟩
    · rintro ⟨⟨a, e⟩, b⟩
      exact ⟨a, b, e.symm⟩
  simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sy]
  simp only [sum_const, nsmul_eq_mul]
  ring

lemma total_degree_le (G : SimpleGraph V) :
    total G (fun J => ∑ u ∈ avail G J, ((nbr G J u).card : ℚ)) ≤
      ∑ K ∈ indepSets G, ∑ u ∈ avail G K,
        (nbr G K u).card * price (nbr G K u).card := by
  rw [total_degree_eq]
  refine sum_le_sum fun K _ => ?_
  rw [← price_sum]
  exact sum_le_sum fun _ hu => sum_le_sum fun _ hv =>
    edge_ways hu (mem_nbr.mp hv).1 (mem_nbr.mp hv).2

end
end TriangleFreeIndependenceRatio.Thinning
