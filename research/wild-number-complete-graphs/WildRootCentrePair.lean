import WildRootBasic
import WildRootCentreFaces

/-! # Pairs through a centre determine the group

Three supported extensions of one pair exhaust its total multiplicity.
The unordered pair therefore recovers the entire five-set.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G G' : Finset V} {x y a : V}

private theorem supported (hx : x ∈ centres F z G) (hy : y ∈ G.erase x) :
    G \ {x,y} ⊆ nb F z x y := by
  intro a ha
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
  exact (clique_member.mp (mem_filter.mp hx).2).2 _ hy _
    (mem_erase.mpr ⟨ha.2.1,ha.1⟩) (Ne.symm ha.2.2)

theorem centre_nb (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) (hy : y ∈ G.erase x) : nb F z x y = G \ {x,y} := by
  classical
  have px := (mem_powersetCard.mp hg).1 (mem_filter.mp hx).1
  have py := erase_subset_erase x (mem_powersetCard.mp hg).1 hy
  have sub : ({x,y} : Finset V) ⊆ G := insert_subset (mem_filter.mp hx).1
    (singleton_subset_iff.mpr (mem_of_mem_erase hy))
  symm
  apply eq_of_subset_of_card_le (supported F z hx hy)
  rw [card_sdiff_of_subset sub, (mem_powersetCard.mp hg).2, card_pair (mem_erase.mp hy).1.symm]
  exact nb_le F z px py

theorem centre_wt_one (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) (hy : y ∈ G.erase x) (ha : a ∈ G \ {x,y}) :
    wt F z {x,y,a} = 1 := by
  classical
  let P : Finset V := {x,y}
  have sub : P ⊆ G := insert_subset (mem_filter.mp hx).1
    (singleton_subset_iff.mpr (mem_of_mem_erase hy))
  have size : P.card = 2 := card_pair (mem_erase.mp hy).1.symm
  have three : (G \ P).card = 3 := by
    rw [card_sdiff_of_subset sub, (mem_powersetCard.mp hg).2, size]
  have all := pair_mass F z (P := P) (mem_powersetCard.mpr
    ⟨sub.trans (mem_powersetCard.mp hg).1, size⟩)
  have up : (∑ a ∈ G \ P, wt F z (insert a P)) ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff (mem_powersetCard.mp hg).1 (Subset.refl P))
      (fun _ _ _ => Nat.zero_le _)).trans_eq all
  have low (a) (h : a ∈ G \ P) : 1 ≤ wt F z (insert a P) := by
    have pos := (mem_filter.mp (supported F z hx hy h)).2.2
    unfold P
    rwa [insert_comm a x, pair_comm a y]
  have eq := (sum_eq_sum_iff_of_le low).mp ((sum_le_sum low).antisymm
    (by rw [sum_const, three]; exact up))
  have one := (eq a ha).symm
  unfold P at one
  rwa [insert_comm a x, pair_comm a y] at one

theorem centre_cover (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) (hy : y ∈ G.erase x) :
    G = {x,y} ∪ nb F z x y := by
  have sub : ({x,y} : Finset V) ⊆ G := insert_subset (mem_filter.mp hx).1
    (singleton_subset_iff.mpr (mem_of_mem_erase hy))
  rw [centre_nb F z hg hx hy, union_sdiff_of_subset sub]

theorem centre_nb_swap (x y : V) : nb F z x y = nb F z y x := by
  ext a
  simp only [nb, mem_filter, mem_erase, insert_comm x y]
  tauto

theorem centre_pair (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) (hy : y ∈ G.erase x)
    (hg' : G' ∈ (pool z).powersetCard 5)
    (hx' : x ∈ centres F z G') (hy' : y ∈ G'.erase x) : G = G' := by
  rw [centre_cover F z hg hx hy, centre_cover F z hg' hx' hy']

theorem centre_pair_cross (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) (hy : y ∈ G.erase x)
    (hg' : G' ∈ (pool z).powersetCard 5)
    (hy' : y ∈ centres F z G') (hx' : x ∈ G'.erase y) : G = G' := by
  rw [centre_cover F z hg hx hy, centre_cover F z hg' hy' hx',
    pair_comm x y, centre_nb_swap F z x y]

end WildFour.Factorization.Rooted
