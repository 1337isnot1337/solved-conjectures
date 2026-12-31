import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-! # Overlap of the two seed obstructions -/

namespace WildExchange.Teams.Fourth.Seeds
open Finset

abbrev Pair := Fin 11 × Fin 11

def choices (p : Pair) : Finset Pair :=
  (univ.erase p.1) ×ˢ (univ.erase p.2)

private theorem size (p : Pair) : (choices p).card = 100 := by
  simp [choices,card_product,card_erase_of_mem]

private theorem symmetric (p q : Pair) : q ∈ choices p ↔ p ∈ choices q := by
  simp [choices,ne_comm]

def hit (V : Finset Pair) (p : Pair) := ((choices p) ∩ V).card

def Sparse (V : Finset Pair) :=
  (∀ x, (V.filter (fun q => q.1 = x)).card ≤ 3) ∧
    (∀ x, (V.filter (fun q => q.2 = x)).card ≤ 3)

theorem overlap {V : Finset Pair} (h : Sparse V) (p : Pair) : V.card ≤ hit V p + 6 := by
  have sub : V ⊆ (choices p ∩ V) ∪
      (V.filter (fun q => q.1 = p.1) ∪ V.filter (fun q => q.2 = p.2)) := by
    intro q hq
    by_cases a : q.1 = p.1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hq,a⟩))
    by_cases b : q.2 = p.2
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hq,b⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨by simp [choices,a,b],hq⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (h.1 _) (h.2 _))) _))

private theorem incidence (V : Finset Pair) : ∑ p, hit V p = 100*V.card := by
  have eq (p) : hit V p = ∑ q ∈ V, if p ∈ choices q then 1 else 0 := by
    rw [← sum_filter]
    have same : V.filter (fun q => p ∈ choices q) = choices p ∩ V := by
      ext q
      simp only [mem_filter,mem_inter,symmetric p q,and_comm]
    simp [same,hit]
  simp_rw [eq]
  rw [sum_comm]
  have h (q : Pair) : (∑ p, if p ∈ choices q then 1 else 0) = 100 := by
    rw [← sum_filter]
    simp [size]
  simp [h,Nat.mul_comm]

def pool (U V : Finset Pair) :=
  (univ \ U).biUnion fun p => (choices p \ V).image (fun q => (p,q))

theorem count (U V : Finset Pair) (h : Sparse V) :
    12100 + U.card*V.card ≤ (pool U V).card + 106*U.card + 100*V.card := by
  have dis : (↑(univ \ U) : Set Pair).PairwiseDisjoint
      (fun p => (choices p \ V).image (fun q => (p,q))) := by
    intro p _ q _ ne
    refine disjoint_left.mpr ?_
    intro x a b
    obtain ⟨r,_,rfl⟩ := mem_image.mp a
    obtain ⟨s,_,e⟩ := mem_image.mp b
    exact ne (congrArg Prod.fst e).symm
  have z : (pool U V).card + ∑ p ∈ univ \ U, hit V p = (121-U.card)*100 := by
    rw [pool,card_biUnion dis,← sum_add_distrib]
    have each (p : Pair) : ((choices p \ V).image (fun q => (p,q))).card + hit V p = 100 := by
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),hit,
        card_sdiff_add_card_inter,size]
    simp only [each,sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_prod,Fintype.card_fin]
  have x := sum_le_sum (s := U) (fun p _ => overlap h p)
  rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at x
  have y : (∑ p ∈ univ \ U, hit V p) + (∑ p ∈ U, hit V p) = ∑ p, hit V p :=
    sum_sdiff (subset_univ U)
  rw [incidence] at y
  have hU : U.card ≤ 121 := by simpa using card_le_univ U
  omega

private theorem arithmetic {u v j k good : ℕ}
    (a : 1 ≤ j) (b : j ≤ 5) (c : 1 ≤ k) (d : k ≤ 5)
    (x : u ≤ 33-2*j) (y : v ≤ 33-2*k)
    (h : 12100 + u*v ≤ good + 106*u + 100*v) :
    5231 + 200*(j+k) + 660 ≤ good := by
  let s := 33-2*j
  let t := 33-2*k
  have eq : s+t+2*(j+k) = 66 := by dsimp [s,t]; omega
  have w : 106*u + 100*v + 391 ≤ 100*(s+t) + u*v := by
    have one := Nat.mul_le_mul_right (106-t) (show u ≤ s from x)
    have two := Nat.mul_le_mul_right (100-u) (show v ≤ t from y)
    have three := Nat.mul_le_mul (show 23 ≤ s by dsimp [s]; omega)
      (show 17 ≤ t-6 by dsimp [t]; omega)
    have ht : t ≤ 106 := by dsimp [t]; omega
    have hu : u ≤ 100 := by omega
    have lo : 6 ≤ t := by dsimp [t]; omega
    have e1 : 106-t+t = 106 := by omega
    have e2 : 100-u+u = 100 := by omega
    have e3 : t-6+6 = t := by omega
    nlinarith only [one,two,three,e1,e2,e3]
  omega

theorem choose (U V : Finset Pair) (D : Finset (Pair × Pair)) {j k n : ℕ}
    (a : 1 ≤ j) (b : j ≤ 5) (c : 1 ≤ k) (d : k ≤ 5)
    (x : U.card ≤ 33-2*j) (y : V.card ≤ 33-2*k) (h : Sparse V)
    (f : D.card ≤ 660) (sizeN : n ≤ 5231 + 200*(j+k)) :
    ∃ G ⊆ pool U V \ D, G.card = n := by
  apply exists_subset_card_eq
  have m := arithmetic a b c d x y (count U V h)
  have z := le_card_sdiff D (pool U V)
  omega

end WildExchange.Teams.Fourth.Seeds
