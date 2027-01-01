import WildNearCentres
import WildNearFour

/-!
# At most 358 tight pairs in a one-factorization of 34 points

In the four-clique-free case take a largest neighbourhood N.
If there are 359 edges, a second maximum degree cut inside N is
almost complete. More than 22 neighbours violate the square budget,
and 22 would force two incompatible centres.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {S : Finset C}

theorem free_bound (nv : Fintype.card V = 34) (sz : S.card = 33)
    (free : Free (tight F) S 4) : (edges (tight F) S).card ≤ 358 := by
  by_contra! big
  obtain ⟨x,mx⟩ := pick (tight F) (show 0 < S.card by omega)
  let N := nbr (tight F) S x
  have k : 22 ≤ N.card := by
    have d := max_degree _ mx
    rw [sz] at d
    unfold N
    omega
  obtain ⟨y,my⟩ := pick (tight F) (show 0 < N.card by omega)
  let L := nbr (tight F) N y
  let B := N \ L
  let A := S \ N
  have ns : N ⊆ S := filter_subset ..
  have ln : L ⊆ N := filter_subset ..
  have sep : Disjoint B L := sdiff_disjoint
  have eq : B ∪ L = N := sdiff_union_of_subset ln
  have dis : Disjoint A N := sdiff_disjoint
  obtain ⟨rs,_,_,_,e⟩ := nested (tight F) sz free big mx rfl my rfl rfl
  have cf : Close F x N := fun _ m => ⟨(mem_filter.mp m).2.1,(mem_filter.mp m).2.2⟩
  have deg : N.card = 22 := by
    change Regime N.card L.card at rs
    change (edges (tight F) N).card = across (tight F) B L at e
    rcases rs with r|r
    · exact r.1
    have h := (max_cut (tight F) dis (sdiff_union_of_subset ns) mx rfl).1
    have w := loss_eq F B L
    have b : B.card = N.card-L.card := card_sdiff_of_subset ln
    have a : A.card = 33-N.card := by rw [show A = S \ N by rfl,card_sdiff_of_subset ns,sz]
    rw [a,e] at h
    have shape : Dense B.card L.card (loss F B L) := by
      unfold Dense
      rcases (show N.card = 23 ∨ N.card = 24 by omega) with i|i <;>
        rcases (show L.card = 12 ∨ L.card = 13 by omega) with j|j <;>
        rw [i,j] at b <;> rw [i] at h <;> rw [b,j] at w <;> omega
    have u : Close F x B := fun _ m => cf _ (mem_sdiff.mp m).1
    have v : Close F x L := fun _ m => cf _ (ln m)
    have := (dense_neighbours nv u v sep shape).2.1
    omega
  obtain ⟨ac,bc,lc,t⟩ := balanced (tight F) sz free big mx rfl my rfl rfl rfl deg
  exact balanced_impossible nv ac bc lc (dis.mono_right sdiff_subset) (dis.mono_right ln) sep t

theorem tight_bound (F : Factorization V C) (nv : Fintype.card V = 34) :
    (edges (tight F) univ).card ≤ 358 := by
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ,nv]; decide)
  have sz : (univ : Finset C).card = 33 := by rw [card_univ,colour_count F z nv]
  by_cases h : Free (tight F) univ 4
  · exact free_bound nv sz h
  exact four_case _ (no_eight F nv) (sparse_of_ten nv (ten_rule F nv)) sz h

theorem squares_bound (F : Factorization V C) (nv : Fintype.card V = 34) :
    allSquares F ≤ 3526 := by
  have h := tight_bound F nv
  have e := squares_excess F nv
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
