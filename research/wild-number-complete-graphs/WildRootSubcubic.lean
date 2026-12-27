import WildRootBasic
import WildRootCentreCount
import WildRootOmissions
import WildRootLinks

/-!
# Triangle counts in the links of rooted triples

On an ordinary four-set, choosing three supported triples singles out
their common point. They form a triangle in its link. The decomposition
of each link into triangle blocks controls the total triangle count
in terms of its four-cliques.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V]

private theorem as_erasure {Q T : Finset V} (size : Q.card = 4)
    (sub : T ⊆ Q) (card : T.card = 3) : ∃ x ∈ Q, Q.erase x = T := by
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Q.card by omega)
  exact ⟨x,hx,(eq_of_subset_of_card_le (subset_erase.mpr ⟨sub,out⟩)
    (by rw [card_erase_of_mem hx, size, card])).symm⟩

/-- Each four-clique and each diamond uses four vertices for two units
of the adjusted count. Each isolated triangle uses three for one unit. -/
theorem triangle_bound (A : Finset V) (N : V → Finset V)
    (deg : ∀ x ∈ A, (N x).card ≤ 3) (size : A.card = 14) :
    (cliques A N 3).card ≤ 2 * (cliques A N 4).card + 6 := by
  obtain ⟨u,b,space,total⟩ := triangle_blocks A N deg
  -- With no isolated triangles the adjusted count is even.
  by_cases h : u = 0 <;> omega

variable [Fintype V] [Fintype C] (F : Factorization V C) (z : V)

/-- The three vertices omitted by the three chosen faces are precisely
the vertices other than their common point. -/
private theorem triangle_choices {Q : Finset V} (size : Q.card = 4) :
    (faces F z Q).card.choose 3 =
      (Q.filter fun x => ∀ T ∈ Q.powersetCard 3, x ∈ T → 0 < wt F z T).card := by
  rw [← omitted_card F z size, ← card_powersetCard]
  symm
  refine card_bij (fun x _ => Q.erase x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨xq,good⟩ := mem_filter.mp hx
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem xq, size]⟩
    intro y hy
    obtain ⟨ne,yq⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨yq, good (Q.erase y)
      (mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem yq, size]⟩)
      (mem_erase.mpr ⟨ne.symm,xq⟩)⟩
  · intro x hx y _ eq
    exact (Q.erase_inj (mem_filter.mp hx).1).mp eq
  intro B hb
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
  obtain ⟨x,xq,eq⟩ := as_erasure size (sub.trans (filter_subset _ _)) sz
  refine ⟨x,mem_filter.mpr ⟨xq,?_⟩,eq⟩
  intro T ht xt
  obtain ⟨st,nt⟩ := mem_powersetCard.mp ht
  obtain ⟨y,yq,rfl⟩ := as_erasure size st nt
  have yb : y ∈ B := eq ▸ mem_erase.mpr ⟨(mem_erase.mp xt).1.symm,yq⟩
  exact (mem_filter.mp (sub yb)).2

/-- The third binomial moment of the number of supported faces counts
the triangles in all links. -/
theorem triangles_eq :
    (∑ Q ∈ (pool z).powersetCard 4, (faces F z Q).card.choose 3) = triangles F z := by
  unfold triangles
  rw [← all_cliques F z 3]
  refine sum_congr rfl ?_
  intro Q hQ
  rw [triangle_choices F z (mem_powersetCard.mp hQ).2]
  exact congrArg Finset.card (filter_congr fun _ hx =>
    (erase_clique_iff F z (k := 3) hQ hx).symm)

/-- The link bound summed over the fifteen ordinary points. -/
theorem triangles_bound (nv : Fintype.card V = 16) :
    triangles F z ≤ 2 * fours F z + 90 := by
  classical
  unfold triangles fours
  calc
    _ ≤ ∑ x ∈ pool z, (2 * (cliques ((pool z).erase x) (nb F z x) 4).card + 6) := by
      refine sum_le_sum fun x hx => triangle_bound _ _ (fun _ hy => nb_le F z hx hy) ?_
      rw [card_erase_of_mem hx, pool_size z nv]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, pool_size z nv]
      rfl

end WildFour.Factorization.Rooted
