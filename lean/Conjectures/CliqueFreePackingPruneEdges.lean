import Conjectures.CliqueFreePackingCleanLevel

/-!
# Pruning edges with small common neighborhoods

Maximize ordered triangle mass minus six times the threshold
times directed edge mass. Deleting an edge with too little common
neighborhood would improve this score.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} {G K : SimpleGraph V} {q : V → ℝ} {u v : V} {a : ℝ}

def without (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬(i = u ∧ j = v) ∧ ¬(j = u ∧ i = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem without_le (G : SimpleGraph V) (u v : V) : without G u v ≤ G := fun _ _ e => e.1

theorem without_hit (G : SimpleGraph V) (u v i j k : V) (tri : Tri G i j k)
    (lost : ¬Tri (without G u v) i j k) : Hit (fun x y => x = u ∧ y = v) i j k := by
  unfold Hit
  by_contra! h
  exact lost ⟨⟨tri.1,fun e => h.1 e.1 e.2,fun e => h.2.2.1 e.1 e.2⟩,
    ⟨tri.2.1,fun e => h.2.1 e.1 e.2,fun e => h.2.2.2.2.1 e.1 e.2⟩,
    ⟨tri.2.2,fun e => h.2.2.2.1 e.1 e.2,fun e => h.2.2.2.2.2 e.1 e.2⟩⟩

variable [Fintype V]

def triangleTotal (G : SimpleGraph V) (q : V → ℝ) :=
  ∑ i, ∑ j, ∑ k, term G q i j k

def edgeTotal (G : SimpleGraph V) (q : V → ℝ) := arcs G (fun i j => q i*q j)

theorem edgeTotal_nonneg (G : SimpleGraph V) (hq : ∀ u, 0 < q u) : 0 ≤ edgeTotal G q :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hq i).le (hq j).le

theorem without_triangles (hq : ∀ u, 0 < q u) (e : G.Adj u v) :
    triangleTotal G q ≤ triangleTotal (without G u v) q +
      6*(q u*q v*common (neighbors G) q u v) := by
  have h := lost_mass G (without G u v) hq _ (without_hit G u v)
  have eq : (∑ i, ∑ j, ∑ k, affected G q (fun x y => x = u ∧ y = v) i j k) =
      q u*q v*common (neighbors G) q u v := by
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · rw [sum_eq_single_of_mem v (mem_univ _)]
      · simp only [affected,and_self,ite_true,term_sum,e]
      intro j _ h
      simp [affected,h]
    intro i _ h
    simp [affected,h]
  rw [eq] at h
  exact h

theorem without_edges (hq : ∀ u, 0 < q u) (e : G.Adj u v) :
    edgeTotal (without G u v) q + q u*q v ≤ edgeTotal G q := by
  let D := Sparse.ordered (without G u v) univ univ
  have absent : (u,v) ∉ D :=
    fun h => (Sparse.mem_ordered.mp h).2.2.1 ⟨rfl,rfl⟩
  have sub : insert (u,v) D ⊆ Sparse.ordered G univ univ := by
    refine insert_subset (Sparse.mem_ordered.mpr ⟨⟨mem_univ _,mem_univ _⟩,e⟩) ?_
    intro z hz
    obtain ⟨a,b⟩ := Sparse.mem_ordered.mp hz
    exact Sparse.mem_ordered.mpr ⟨a,b.1⟩
  rw [edgeTotal,edgeTotal,arcs_sum,arcs_sum,add_comm]
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun z => q z.1*q z.2) sub
    (fun z _ _ => mul_nonneg (hq _).le (hq _).le)
  rw [sum_insert absent] at h
  exact h

def Thick (G : SimpleGraph V) (q : V → ℝ) (a : ℝ) :=
  ∀ i j, G.Adj i j → a ≤ common (neighbors G) q i j

theorem prune_edges (G : SimpleGraph V) (hq : ∀ u, 0 < q u) (ha : 0 ≤ a) :
    ∃ K ≤ G, Thick K q a ∧ triangleTotal G q ≤ triangleTotal K q + 6*a*edgeTotal G q := by
  let graphs := univ.filter fun K : SimpleGraph V => K ≤ G
  let score (K : SimpleGraph V) := triangleTotal K q - 6*a*edgeTotal K q
  have hG : G ∈ graphs := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  obtain ⟨K,hK,best⟩ := exists_max_image graphs score ⟨G,hG⟩
  have sub := (mem_filter.mp hK).2
  refine ⟨K,sub,?_,?_⟩
  · intro u v e
    have mem : without K u v ∈ graphs :=
      mem_filter.mpr ⟨mem_univ _,(without_le K u v).trans sub⟩
    have h := best _ mem
    unfold score at h
    have tri := without_triangles hq e
    have edge := mul_le_mul_of_nonneg_left (without_edges hq e) ha
    apply le_of_mul_le_mul_left _ (mul_pos (hq u) (hq v))
    linarith only [h,tri,edge]
  have h := best G hG
  unfold score at h
  linarith only [h,mul_nonneg ha (edgeTotal_nonneg K hq)]

end Dual

end
end CliqueFreePacking.Drift
