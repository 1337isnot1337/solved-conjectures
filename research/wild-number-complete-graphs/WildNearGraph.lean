import WildNearReserve

/-!
# Maximum degree cuts and their deficits

A predicate on pairs has no assumed value on singletons. All
neighbourhoods therefore exclude the vertex itself.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {C : Type*} [DecidableEq C] (G : Finset C → Prop) [DecidablePred G]
  {A B L N S : Finset C} {x y : C}

def nbr (S : Finset C) (x : C) := S.filter fun y => x ≠ y ∧ G {x,y}

theorem mem_nbr : y ∈ nbr G S x ↔ y ∈ S ∧ x ≠ y ∧ G {x,y} := mem_filter

theorem sum_degree (S : Finset C) : ∑ x ∈ S, (nbr G S x).card = 2*(edges G S).card := by
  have row (x) (hx : x ∈ S) :
      (nbr G S x).card = ((edges G S).filter (x ∈ ·)).card := by
    refine card_bij (fun y _ => ({x,y} : Finset C)) ?_ ?_ ?_
    · intro y hy
      obtain ⟨m,n,p⟩ := (mem_nbr G).mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff,hx,m],card_pair n⟩,p⟩,by simp⟩
    · intro y hy z hz eq
      have m : y ∈ ({x,z} : Finset C) := by rw [← eq]; simp
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left ((mem_nbr G).mp hy).2.1.symm)
    · intro P hp
      obtain ⟨p,m⟩ := mem_filter.mp hp
      obtain ⟨u,e⟩ := mem_filter.mp p
      obtain ⟨sub,t⟩ := mem_powersetCard.mp u
      obtain ⟨y,z,ne,rfl⟩ := card_eq_two.mp t
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact ⟨z,(mem_nbr G).mpr ⟨sub (by simp),ne,e⟩,rfl⟩
      · exact ⟨y,(mem_nbr G).mpr ⟨sub (by simp),ne.symm,by rwa [pair_comm]⟩,pair_comm ..⟩
  rw [sum_congr rfl row]
  simp_rw [card_filter]
  rw [sum_comm,mul_comm]
  refine sum_const_nat fun P hp => ?_
  obtain ⟨sub,n⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,n]

theorem cut_degree (sep : Disjoint A B) :
    ∑ x ∈ A, (nbr G (A ∪ B) x).card = 2*(edges G A).card + across G A B := by
  rw [← sum_degree,across,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h : B.filter (fun y => x ≠ y ∧ G {x,y}) = B.filter (fun y => G {x,y}) := by
    apply filter_congr
    intro y hy
    have ne : x ≠ y := fun e => disjoint_left.mp sep hx (e ▸ hy)
    simp [ne]
  rw [nbr,filter_union,card_union_of_disjoint (sep.mono (filter_subset ..) (filter_subset ..)),h]
  rfl

theorem split_edges (sep : Disjoint A B) :
    (edges G (A ∪ B)).card = (edges G A).card + (edges G B).card + across G A B := by
  have h := sum_degree G (A ∪ B)
  rw [sum_union sep,cut_degree G sep] at h
  conv_lhs at h =>
    rhs
    arg 2
    ext
    rw [union_comm A B]
  rw [cut_degree G sep.symm,across_symm G B A] at h
  omega

def MaxAt (S : Finset C) (x : C) :=
  x ∈ S ∧ ∀ y ∈ S, (nbr G S y).card ≤ (nbr G S x).card

theorem pick (pos : 0 < S.card) : ∃ x, MaxAt G S x :=
  exists_max_image S (fun x => (nbr G S x).card) (card_pos.mp pos)

theorem max_degree (hx : MaxAt G S x) :
    2*(edges G S).card ≤ S.card * (nbr G S x).card := by
  have v := sum_le_sum hx.2
  rwa [sum_degree,sum_const_nat (fun _ _ => rfl)] at v

/-- The shortfall dominates the number of edges inside A.
The missing edges across the cut cost at least half their number. -/
theorem max_cut (sep : Disjoint A N) (eq : A ∪ N = S) (hx : MaxAt G S x)
    (n : N = nbr G S x) :
    (edges G S).card + (edges G A).card ≤ (edges G N).card + A.card*N.card ∧
      2*(edges G S).card + A.card*N.card ≤ 2*((edges G N).card + A.card*N.card) +
        across G A N := by
  have le := sum_le_sum (s := A) fun y hy =>
    hx.2 y (show y ∈ S from eq ▸ mem_union_left N hy)
  rw [sum_const_nat (fun _ _ => rfl),← n,← eq,cut_degree G sep] at le
  rw [← eq,split_edges G sep]
  omega

theorem cross_cap (A N : Finset C) : across G A N ≤ A.card*N.card := by
  unfold across
  exact le_trans (sum_le_sum (g := fun _ => N.card) fun _ _ => card_filter_le ..)
    (sum_const_nat (fun _ _ => rfl)).le


end WildFour.Factorization.Rooted.Design.Tight.Near
