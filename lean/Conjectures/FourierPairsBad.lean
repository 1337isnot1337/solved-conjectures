import Conjectures.FourierPairsFree

/-! Different stable four-sets require different sums of a missed
frequency and an arbitrary frequency. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G]

def support (f : G → ℝ) := univ.filter fun x => f x ≠ 0

def covered (L : Finset G) (z : G) (f : G → ℝ) :=
  (support f).filter (Represented L z)

variable {L : Finset G} {bad : Finset (Finset G)} {f : G → ℝ}

theorem good_card (z : G) (clean : ∀ Q ⊆ L, Q.card = 4 → Q ∉ bad → Stable L Q)
    (corr : ∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) :
    (good L (weight f z)).card ≤ bad.card +
      ((support f).card - (covered L z f).card) * (support f).card := by
  let T := good L (weight f z) \ bad
  let U := support f \ covered L z f
  let total := fun Q : Finset G => ∑ i ∈ Q, i
  have stable (Q) (h : Q ∈ T) : Stable L Q := by
    obtain ⟨inG,out⟩ := mem_sdiff.mp h
    obtain ⟨sub,four,_⟩ := good_mem L (weight f z) inG
    exact clean Q sub four out
  have inj : Set.InjOn total ↑T := by
    intro Q hQ P hP e
    obtain ⟨sub,four,_⟩ := good_mem L (weight f z) (mem_sdiff.mp hQ).1
    exact stable P hP Q sub four.le e
  have sub : T.image total ⊆ (U ×ˢ support f).image (fun p => p.1+p.2) := by
    intro t h
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h
    obtain ⟨x,y,hx,miss,hy,add⟩ := escape corr (stable Q hQ) (mem_sdiff.mp hQ).1
    have mx : x ∈ support f := mem_filter.mpr ⟨mem_univ _,hx⟩
    have my : y ∈ support f := mem_filter.mpr ⟨mem_univ _,hy⟩
    have xu : x ∈ U := mem_sdiff.mpr ⟨mx,fun hc => miss (mem_filter.mp hc).2⟩
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨xu,my⟩,add⟩
  have bound : T.card ≤ ((support f).card - (covered L z f).card) * (support f).card := calc
    T.card = (T.image total).card := (card_image_iff.mpr inj).symm
    _ ≤ (U ×ˢ support f).card := (card_le_card sub).trans card_image_le
    _ = _ := by rw [card_product,show U.card = _ from card_sdiff_of_subset
      (show covered L z f ⊆ support f from filter_subset _ _)]
  have join : good L (weight f z) ⊆ bad ∪ T := by
    intro Q hQ
    by_cases h : Q ∈ bad
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hQ,h⟩)
  exact (card_le_card join).trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

end
end FourierDim.Pairs
