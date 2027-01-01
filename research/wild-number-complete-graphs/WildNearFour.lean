import WildNearOrbit

/-!
# The four-clique case

If a nine-set spans at least 35 edges, deleting an endpoint
of its only possible missing edge leaves a clique of size eight.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {C : Type*} [DecidableEq C] (G : Finset C → Prop) [DecidablePred G]
  {A B L N S : Finset C} {x y : C}

variable [Fintype C]

private theorem nine (no : Free G univ 8) : Limit G 9 34 := by
  intro S sz
  by_contra! big
  let bad := (S.powersetCard 2).filter fun P => ¬ G P
  have count : (edges G S).card + bad.card = (S.powersetCard 2).card :=
    card_filter_add_card_filter_not G
  rw [card_powersetCard,sz,show Nat.choose 9 2 = 36 by decide] at count
  have small : bad.card ≤ 1 := by omega
  have ex : ∃ z ∈ S, ∀ P ∈ bad, z ∈ P := by
    by_cases h : bad.Nonempty
    · obtain ⟨P,hp⟩ := h
      obtain ⟨s,t⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
      obtain ⟨z,m⟩ := card_pos.mp (show 0 < P.card by omega)
      refine ⟨z,s m,fun Q hq => ?_⟩
      rwa [card_le_one.mp small Q hq P hp]
    obtain ⟨z,m⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨z,m,fun P hp => (h ⟨P,hp⟩).elim⟩
  obtain ⟨z,hz,all⟩ := ex
  refine no ⟨S.erase z,subset_univ _,by rw [card_erase_of_mem hz,sz],?_⟩
  intro i hi j hj ne
  obtain ⟨p,m⟩ := mem_erase.mp hi
  obtain ⟨q,n⟩ := mem_erase.mp hj
  by_contra e
  have badpair : ({i,j} : Finset C) ∈ bad := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff,m,n],card_pair ne⟩,e⟩
  simpa [p.symm,q.symm] using all _ badpair

theorem four_case (no : Free G univ 8) (lim : Sparse G) (sz : S.card = 33)
    (has : ¬ Free G S 4) : (edges G S).card ≤ 358 := by
  have a : Limit G 13 68 := next G lim (nine G no) (by decide) (by decide)
  have b : Limit G 17 110 := next G lim a (by decide) (by decide)
  have c : Limit G 21 160 := next G lim b (by decide) (by decide)
  have d : Limit G 25 218 := next G lim c (by decide) (by decide)
  have e : Limit G 29 284 := next G lim d (by decide) (by decide)
  unfold Free at has
  obtain ⟨K,sub,num,cl⟩ := not_not.mp has
  have h := deletion_four G lim sub num cl
  have := card_sdiff_add_card_eq_card sub
  have v := e (S \ K) (by omega)
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
