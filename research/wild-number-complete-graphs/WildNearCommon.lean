import WildNearGraph

/-!
# Common neighbours inside a cut
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {C : Type*} [DecidableEq C] (G : Finset C → Prop) [DecidablePred G]
  {A B L N S : Finset C} {x y : C}

def Blank (S : Finset C) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G {x,y}

theorem blank_edges (h : Blank G S) : (edges G S).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨m,e⟩ := mem_filter.mp hp
  obtain ⟨s,t⟩ := mem_powersetCard.mp m
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp t
  exact h x (s (by simp)) y (s (by simp)) n e

theorem small_blank (h : Blank G A) (sub : A ⊆ S) (best : MaxAt G S x) :
    (edges G S).card ≤ (S.card-A.card)*(nbr G S x).card := by
  have v := sum_le_sum (s := S \ A) fun y hy => best.2 y (mem_sdiff.mp hy).1
  have eq : S \ A ∪ A = S := sdiff_union_of_subset sub
  have sep : Disjoint (S \ A) A := sdiff_disjoint
  have w := cut_degree G sep
  have r := split_edges G sep
  rw [eq] at w r
  rw [blank_edges G h] at r
  rw [w,sum_const_nat (fun _ _ => rfl),card_sdiff_of_subset sub] at v
  omega

theorem free_neighbours (full : x ∈ S) (h : Free G S 4) : Free G (nbr G S x) 3 := by
  rintro ⟨K,sub,sz,cl⟩
  have out : x ∉ K := fun m => ((mem_nbr G).mp (sub m)).2.1 rfl
  refine h ⟨insert x K,insert_subset full (sub.trans (filter_subset ..)),
    by rw [card_insert_of_notMem out,sz],?_⟩
  intro y hy z hz ne
  rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|v
  · exact (ne rfl).elim
  · exact ((mem_nbr G).mp (sub v)).2.2
  · rw [pair_comm]
    exact ((mem_nbr G).mp (sub u)).2.2
  · exact cl _ u _ v ne

theorem blank_nbr (hx : x ∈ S) (h : Free G S 3) : Blank G (nbr G S x) := by
  intro y hy z hz ne e
  obtain ⟨sy,xy,p⟩ := (mem_nbr G).mp hy
  obtain ⟨sz,xz,q⟩ := (mem_nbr G).mp hz
  refine h ⟨{x,y,z},by simp [insert_subset_iff,hx,sy,sz],
    card_eq_three.mpr ⟨_,_,_,xy,xz,ne,rfl⟩,?_⟩
  intro i hi j hj ij
  have py : G {y,x} := by rwa [pair_comm]
  have pz : G {z,x} := by rwa [pair_comm]
  have yz : G {z,y} := by rwa [pair_comm]
  simp only [mem_insert,mem_singleton] at hi hj
  grind

theorem common (u : x ∈ A) (v : y ∈ A) (ne : x ≠ y) (sep : Disjoint A N) :
    N.card + across G A N ≤ A.card*N.card + (nbr G N x ∩ nbr G N y).card := by
  have miss : ∑ a ∈ A, (N.card-links G N a) + across G A N = A.card*N.card := by
    rw [across,← sum_add_distrib]
    exact sum_const_nat fun _ _ => Nat.sub_add_cancel (card_filter_le ..)
  have sub : ({x,y} : Finset C) ⊆ A := by simp [insert_subset_iff,u,v]
  have r := sum_le_sum_of_subset (f := fun a => N.card-links G N a) sub
  rw [sum_pair ne] at r
  have eq (a) (ha : a ∈ A) : links G N a = (nbr G N a).card := by
    apply congrArg card
    refine filter_congr fun b hb => ?_
    have n : a ≠ b := fun e => disjoint_left.mp sep ha (e ▸ hb)
    simp [n]
  rw [eq _ u,eq _ v] at r
  have l := card_le_card (union_subset (show nbr G N x ⊆ N from filter_subset ..)
    (show nbr G N y ⊆ N from filter_subset ..))
  have z := card_union_add_card_inter (nbr G N x) (nbr G N y)
  omega

theorem common_independent (e : G {x,y}) (cx : x ∈ S) (cy : y ∈ S) (ne : x ≠ y)
    (sub : N ⊆ S) (h : Free G S 4) : Blank G (nbr G N x ∩ nbr G N y) := by
  have b := blank_nbr G ((mem_nbr G).mpr ⟨cy,ne,e⟩) (free_neighbours G cx h)
  have s : nbr G N x ∩ nbr G N y ⊆ nbr G (nbr G S x) y := by
    intro z hz
    obtain ⟨n,p⟩ := mem_inter.mp hz
    exact (mem_nbr G).mpr ⟨filter_subset_filter _ sub n,((mem_nbr G).mp p).2⟩
  exact fun i hi j hj => b _ (s hi) _ (s hj)

end WildFour.Factorization.Rooted.Design.Tight.Near
