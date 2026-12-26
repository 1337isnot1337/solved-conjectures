import StarOneSmall
import StarPuncture

/-!
# A unique short block through each prefix

Deleting P from its incident blocks partitions the remaining vertices.
An edge through P also belongs to exactly one incident block, so the
degree counts the subsets of size r-i in these parts.
-/

namespace Stars
open Finset

/-- Equality with the rounded degree bound forces exactly one short
block through P when the remainder is t. -/
theorem single_short {A : Type*} [DecidableEq A] {V : Finset A} {B : Finset (Finset A)}
    {i t r : ℕ} (sub : ∀ X ∈ B, X ⊆ V)
    (shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i+t)
    (cover : ∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X)
    (gap : i+3 ≤ r) (fit : r ≤ i+t) (rem : (V.card-i) % (t+1) = t)
    (P : Finset A) (pv : P ⊆ V) (hp : P.card = i)
    (eq : linkDegree (B.biUnion (powersetCard r)) P = rounded (V.card-i) (t+1) (r-i)) :
    ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = i+t := by
  let C := B.filter (P ⊆ ·)
  let parts := C.image (· \ P)
  have inj : Set.InjOn (· \ P) (C : Set _) := by
    intro X hx Y hy same
    exact (sdiff_union_of_subset (mem_filter.mp hx).2).symm.trans
      ((congrArg (· ∪ P) same).trans (sdiff_union_of_subset (mem_filter.mp hy).2))
  have dis : (C : Set _).PairwiseDisjoint (· \ P) := by
    apply pairwiseDisjoint_iff.mpr
    rintro X hx Y hy ⟨w, hw⟩
    obtain ⟨wx, wy⟩ := mem_inter.mp hw
    obtain ⟨wx, wp⟩ := mem_sdiff.mp wx
    obtain ⟨bx, px⟩ := mem_filter.mp hx
    obtain ⟨by', py⟩ := mem_filter.mp hy
    have size : (insert w P).card = i+1 := by rw [card_insert_of_notMem wp, hp]
    exact (cover _ (insert_subset (sub X bx wx) pv) size).unique
      ⟨bx, insert_subset wx px⟩ ⟨by', insert_subset (mem_sdiff.mp wy).1 py⟩
  have union : C.biUnion (· \ P) = V \ P := by
    ext w
    constructor
    · intro h
      obtain ⟨X, hx, hw⟩ := mem_biUnion.mp h
      obtain ⟨wx, wp⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨sub _ (mem_filter.mp hx).1 wx, wp⟩
    intro h
    obtain ⟨wv, wp⟩ := mem_sdiff.mp h
    obtain ⟨X, ⟨bx, wx⟩, _⟩ := cover _ (insert_subset wv pv) (by rw [card_insert_of_notMem wp, hp])
    exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨bx, (subset_insert _ _).trans wx⟩,
      mem_sdiff.mpr ⟨wx (mem_insert_self ..), wp⟩⟩
  have size : ∑ X ∈ parts, X.card = V.card-i := by
    unfold parts
    rw [sum_image inj, ← card_biUnion dis, union, card_sdiff_of_subset pv, hp]
  have sizes (Y : Finset A) (hy : Y ∈ parts) : Y.card = t+1 ∨ Y.card = t := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨bx, px⟩ := mem_filter.mp hx
    rw [card_sdiff_of_subset px, hp]
    have := shapes X bx
    omega
  let through (X : Finset A) := (powersetCard r X).filter (P ⊆ ·)
  have split : (B.biUnion (powersetCard r)).filter (P ⊆ ·) = C.biUnion through := by
    ext F
    constructor
    · intro h
      obtain ⟨h, pf⟩ := mem_filter.mp h
      obtain ⟨X, bx, fx⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨bx, pf.trans (mem_powersetCard.mp fx).1⟩,
        mem_filter.mpr ⟨fx, pf⟩⟩
    intro h
    obtain ⟨X, hx, mem⟩ := mem_biUnion.mp h
    obtain ⟨fx, pf⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨X, (mem_filter.mp hx).1, fx⟩, pf⟩
  have apart : (C : Set _).PairwiseDisjoint through := by
    apply pairwiseDisjoint_iff.mpr
    rintro X hx Y hy ⟨F, hf⟩
    obtain ⟨fx, fy⟩ := mem_inter.mp hf
    obtain ⟨fx, cardF⟩ := mem_powersetCard.mp (mem_filter.mp fx).1
    have fy := (mem_powersetCard.mp (mem_filter.mp fy).1).1
    obtain ⟨w, hw, wp⟩ := exists_mem_notMem_of_card_lt_card (show P.card < F.card by omega)
    exact pairwiseDisjoint_iff.mp dis hx hy ⟨w, mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨fx hw, wp⟩, mem_sdiff.mpr ⟨fy hw, wp⟩⟩⟩
  have count : ∑ X ∈ parts, X.card.choose (r-i) = rounded (V.card-i) (t+1) (r-i) := by
    unfold parts
    rw [sum_image inj, ← eq, linkDegree, split, card_biUnion apart]
    refine sum_congr rfl fun X hx => ?_
    have px := (mem_filter.mp hx).2
    unfold through
    rw [card_filter_powersetCard_subset P X r px (by omega), card_sdiff_of_subset px, hp]
  obtain ⟨Y, ⟨hy, sy⟩, unique⟩ := one_small (by omega : 3 ≤ r-i) (by omega) rem sizes size count
  obtain ⟨X, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨bx, px⟩ := mem_filter.mp hx
  rw [card_sdiff_of_subset px, hp] at sy
  refine ⟨X, ⟨bx, px, by omega⟩, ?_⟩
  rintro Z ⟨bz, pz, sz⟩
  have hz : Z ∈ C := mem_filter.mpr ⟨bz, pz⟩
  exact inj hz hx (unique _ ⟨mem_image_of_mem _ hz, by rw [card_sdiff_of_subset pz, hp, sz]; omega⟩)

end Stars
