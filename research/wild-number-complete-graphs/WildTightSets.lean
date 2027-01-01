import WildTightSquares

/-!
# Invariant sets of tight pairs

A tight pair leaves six points outside its squares. Any ten-set
preserved by both matchings contains those six points.
-/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} (F : Factorization V C)

/-- All matchings in P pair H internally. -/
def Stable (P : Finset C) (H : Finset V) : Prop :=
  ∀ c ∈ P, ∀ x ∈ H, F.mate c x ∈ H

variable {F} {P L : Finset C} {H J : Finset V}

theorem Stable.restrict (h : Stable F P H) (sub : L ⊆ P) : Stable F L H :=
  fun c hc => h c (sub hc)

variable [DecidableEq V]

theorem Stable.inter (h : Stable F P H) (j : Stable F P J) : Stable F P (H ∩ J) := by
  intro c hc x hx
  exact mem_inter.mpr ⟨h c hc _ (mem_inter.mp hx).1,j c hc _ (mem_inter.mp hx).2⟩

theorem Stable.diff (h : Stable F P H) (j : Stable F P J) : Stable F P (H \ J) := by
  intro c hc x hx
  refine mem_sdiff.mpr ⟨h c hc _ (mem_sdiff.mp hx).1,fun he => (mem_sdiff.mp hx).2 ?_⟩
  simpa only [F.invol] using j c hc _ he

theorem Stable.large (h : Stable F P H) (pos : 0 < H.card) : P.card < H.card := by
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have sub : (P.image fun c => F.mate c x) ⊆ H.erase x := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨F.ne c x,h c hc x hx⟩
  have b := card_le_card sub
  rw [card_image_of_injective _ (F.colour_mate_inj x),card_erase_of_mem hx] at b
  omega

private theorem whole_piece (h : Stable F P H) (p : P.card = 2)
    (j : Stable F P J) (four : J.card = 4) {x : V} (hx : x ∈ H) (jx : x ∈ J) :
    J ⊆ H := by
  have a := (j.inter h).large (card_pos.mpr ⟨x,mem_inter.mpr ⟨jx,hx⟩⟩)
  intro y hy
  by_contra no
  have b := (j.diff h).large (card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hy,no⟩⟩)
  have := card_sdiff_add_card_inter J H
  omega

variable [Fintype V] [Fintype C] [DecidableEq C]

private theorem piece_data {Q : Finset V} (hq : Q ∈ pieces F P) :
    Q.card = 4 ∧ Stable F P Q := by
  obtain ⟨card,sub⟩ := mem_filter.mp hq
  have four := (mem_powersetCard.mp card).2
  refine ⟨four,fun c hc => ?_⟩
  have dbl := sub hc
  rw [doubles,mem_filter,ends,← four,card_filter_eq_iff] at dbl
  exact dbl.2

private theorem covered {A : Finset (Finset V)} (sub : A ⊆ pieces F P) (p : P.card = 2) :
    (A.biUnion id).card = A.card * 4 ∧ Stable F P (A.biUnion id) := by
  have dis : (A : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT st
    refine disjoint_left.mpr fun x hx ht => st ?_
    obtain ⟨s4,s⟩ := piece_data (sub hS)
    obtain ⟨t4,t⟩ := piece_data (sub hT)
    exact eq_of_subset_of_card_le (whole_piece t p s s4 ht hx) (by omega)
  constructor
  · rw [card_biUnion dis]
    exact sum_const_nat fun Q hq => (piece_data (sub hq)).1
  · intro c hc x hx
    obtain ⟨Q,hq,qx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨Q,hq,(piece_data (sub hq)).2 c hc x qx⟩

def leftover (F : Factorization V C) (P : Finset C) :=
  (univ : Finset V) \ (pieces F P).biUnion id

theorem leftover_size (nv : Fintype.card V = 34) (p : P.card = 2)
    (full : tight F P) : (leftover F P).card = 6 := by
  have h := (covered (F := F) (A := pieces F P) Subset.rfl p).1
  unfold leftover
  rw [card_sdiff_of_subset (subset_univ _),card_univ,nv,h,show (pieces F P).card = 7 from full]

theorem leftover_subset (nv : Fintype.card V = 34) (p : P.card = 2)
    (full : tight F P) (ten : H.card = 10) (h : Stable F P H) :
    leftover F P ⊆ H := by
  let A := (pieces F P).filter (· ⊆ H)
  let U := A.biUnion id
  have sub : A ⊆ pieces F P := filter_subset ..
  obtain ⟨card,st⟩ := covered sub p
  have uh : U ⊆ H := by
    intro x hx
    obtain ⟨Q,hq,qx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hq).2 qx
  have rest : H \ U ⊆ leftover F P := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun he => (mem_sdiff.mp hx).2 ?_⟩
    obtain ⟨Q,hq,qx⟩ := mem_biUnion.mp he
    obtain ⟨four,j⟩ := piece_data hq
    have inside := whole_piece h p j four (mem_sdiff.mp hx).1 qx
    exact mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨hq,inside⟩,qx⟩
  change U.card = _ at card
  have b := card_sdiff_add_card_eq_card uh
  have many := (h.diff st).large (show 0 < (H \ U).card by omega)
  change P.card < (H \ U).card at many
  have eq := eq_of_subset_of_card_le rest (by rw [leftover_size nv p full]; omega)
  exact eq ▸ (sdiff_subset : H \ U ⊆ H)

end WildFour.Factorization.Rooted.Design.Tight
