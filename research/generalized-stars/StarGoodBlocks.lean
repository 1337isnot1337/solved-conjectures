import StarExceptionalPairs
import StarRoundedEquality

/-!
# Full blocks through a point of zero defect

Apply the singleton equality case just inside the link of one point.
An arbitrary pair in a full block can reach every other point via an
edge through the original point. This forces the entire pair support
and allows a maximal family to fill the block.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E B : Finset (Finset A)} {V X Y : Finset A}
    {v y : A} {r t : ℕ}

/-- Every pair of points determines this entire block. -/
structure FullPairBlock (E : Finset (Finset A)) (t : ℕ) (X : Finset A) : Prop where
  size : X.card = t+2
  recover : ∀ P ⊆ X, P.card = 2 → linkBlock E P = X

/-- A part in a rounded partition is recovered from any of its points,
including a singleton part representing an uncovered point. -/
theorem RoundedBlocks.singleton_block (d : RoundedBlocks V B 0 t r)
    (gap : 3 ≤ r) (fit : r ≤ t+1) (hx : X ∈ B) (hy : y ∈ X) :
    linkBlock (B.biUnion (powersetCard r)) {y} = X := by
  have yx := singleton_subset_iff.mpr hy
  have unique := d.cover {y} (yx.trans (d.inside X hx)) (card_singleton y)
  refine Subset.antisymm ?_ ?_
  · intro z hz
    rcases mem_union.mp hz with zy | edge
    · exact yx zy
    obtain ⟨F, hf, zf⟩ := mem_biUnion.mp edge
    obtain ⟨mem, yf⟩ := mem_filter.mp hf
    obtain ⟨W, hw, fw⟩ := mem_biUnion.mp mem
    have sub := (mem_powersetCard.mp fw).1
    rw [unique.unique ⟨hx, yx⟩ ⟨hw, yf.trans sub⟩]
    exact sub zf
  by_cases tiny : X.card = 1
  · have eq := eq_of_subset_of_card_le yx (tiny.trans (card_singleton y).symm).le
    rw [← eq]
    exact subset_linkBlock _ _
  have enough : r ≤ X.card := by
    rcases d.shapes X hx with size | size
    · omega
    unfold shortWidth at size
    split at size <;> omega
  intro z hz
  have both : insert z {y} ⊆ X := insert_subset hz yx
  obtain ⟨F, through, inside, size⟩ := exists_subsuperset_card_eq both
    ((card_insert_le z {y}).trans (by rw [card_singleton]; omega)) enough
  have mem : F ∈ B.biUnion (powersetCard r) :=
    mem_biUnion.mpr ⟨X, hx, mem_powersetCard.mpr ⟨inside, size⟩⟩
  exact subset_linkBlock_of_edge mem ((subset_insert _ _).trans through)
    (through (mem_insert_self _ _))

/-- A full group in a point link determines every ambient pair in the
enlarged block, even pairs avoiding the original point. -/
private theorem full_of_group (cap : ShortLinks E 2 t) (gap : 4 ≤ r) (fit : r ≤ t+2)
    (shadow : linkFamily E {v} = B.biUnion (powersetCard (r-1)))
    (hx : X ∈ B) (out : v ∉ X) (full : X.card = t+1) :
    FullPairBlock E t (insert v X) := by
  have size : (insert v X).card = t+2 := by rw [card_insert_of_notMem out, full]
  refine ⟨size, ?_⟩
  intro P px hp
  refine (eq_of_subset_of_card_le ?_ ((cap.block_card_le hp).trans (by omega))).symm
  intro z hz
  have inside : (insert z P).erase v ⊆ X := subset_insert_iff.mp (insert_subset hz px)
  have small : ((insert z P).erase v).card ≤ r-1 :=
    (card_le_card (erase_subset _ _)).trans ((card_insert_le _ _).trans (by omega))
  obtain ⟨W, through, wx, hw⟩ := exists_subsuperset_card_eq inside small (by omega)
  have mem : W ∈ linkFamily E {v} := by
    rw [shadow]
    exact mem_biUnion.mpr ⟨X, hx, mem_powersetCard.mpr ⟨wx, hw⟩⟩
  obtain ⟨F, hf, rfl⟩ := mem_image.mp mem
  obtain ⟨edge, vf⟩ := mem_filter.mp hf
  have all : insert z P ⊆ insert v F := subset_insert_iff.mpr (through.trans sdiff_subset)
  rw [insert_eq_of_mem (singleton_subset_iff.mp vf)] at all
  exact subset_linkBlock_of_edge edge ((subset_insert _ _).trans all) (all (mem_insert_self ..))

/-- At a good point the incident edges are exactly the shadow of a
rounded partition after removing the point. Each group is recovered by
a pair, and every group of full size gives a full ambient block. -/
theorem ShortLinks.good_partition (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ t+2) (V : Finset A) (sub : ∀ F ∈ E, F ⊆ V)
    (hv : v ∈ V) (good : v ∉ badPoints V E r t) :
    ∃ B, RoundedBlocks (V \ {v}) B 0 t (r-1) ∧
      linkFamily E {v} = B.biUnion (powersetCard (r-1)) ∧
      ∀ X ∈ B, (∀ y ∈ X, linkBlock E {v,y} = insert v X) ∧
        (X.card = t+1 → FullPairBlock E t (insert v X)) := by
  have hc : ShortLinks (linkFamily E {v}) 1 t := cap.in_link (i := 1) (card_singleton v)
  have hu : Uniform (linkFamily E {v}) (r-1) := by
    intro Y hy
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hy
    obtain ⟨fe, vf⟩ := mem_filter.mp hf
    rw [card_sdiff_of_subset vf, u F fe, card_singleton]
  have hs : ∀ Y ∈ linkFamily E {v}, Y ⊆ V \ {v} := by
    intro Y hy
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hy
    exact sdiff_subset_sdiff (sub F (mem_filter.mp hf).1) (Subset.refl _)
  obtain ⟨B, d, shadow⟩ := hc.blocks_of_rounded (i := 0) hu (by omega) (by omega)
    (V \ {v}) hs (by
      simp only [Nat.choose_zero_right, mul_one, one_mul, Nat.sub_zero, linkFamily_card,
        card_sdiff_of_subset (singleton_subset_iff.mpr hv), card_singleton]
      exact cap.point_degree_eq u gap V sub hv good)
  refine ⟨B, d, shadow, fun X hx => ?_⟩
  have out (z) (hz : z ∈ X) := (mem_sdiff.mp (d.inside X hx hz)).2
  refine ⟨?_, full_of_group cap gap fit shadow hx
    (fun mem => out v mem (mem_singleton_self _))⟩
  intro y hy
  have block := d.singleton_block (by omega) (by omega) hx hy
  rw [← shadow, linkFamily_block (out y hy), pair_comm y v] at block
  rw [← block, sdiff_singleton_eq_erase, insert_erase]
  exact subset_linkBlock _ _ (mem_insert_self ..)

/-- Full support at a pair through a good point forces the same
block for every pair inside it. -/
theorem ShortLinks.full_pair_of_good (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ t+2) (V : Finset A) (sub : ∀ F ∈ E, F ⊆ V)
    (hv : v ∈ V) (good : v ∉ badPoints V E r t) (hy : y ∈ V) (ne : y ≠ v)
    (full : (linkBlock E {v,y}).card = t+2) : FullPairBlock E t (linkBlock E {v,y}) := by
  obtain ⟨B, d, _, recover⟩ := cap.good_partition u gap fit V sub hv good
  have inside : {y} ⊆ V \ {v} := singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨hy, by simpa using ne⟩)
  obtain ⟨X, ⟨hx, yx⟩, _⟩ := d.cover {y} inside (card_singleton _)
  have out : v ∉ X := fun mem => (mem_sdiff.mp (d.inside X hx mem)).2 (mem_singleton_self _)
  rw [(recover X hx).1 y (singleton_subset_iff.mp yx)] at full ⊢
  rw [card_insert_of_notMem out] at full
  exact (recover X hx).2 (by omega)

/-- Distinct full blocks share at most one point. -/
theorem FullPairBlock.inter_le_one (hx : FullPairBlock E t X) (hy : FullPairBlock E t Y)
    (ne : X ≠ Y) : (X ∩ Y).card ≤ 1 := by
  by_contra! many
  obtain ⟨P, sub, hp⟩ := exists_subset_card_eq (show 2 ≤ (X ∩ Y).card from many)
  exact ne ((hx.recover P (sub.trans inter_subset_left) hp).symm.trans
    (hy.recover P (sub.trans inter_subset_right) hp))

/-- No edge meeting a full block in a pair can leave that block. -/
theorem FullPairBlock.edge_subset (hx : FullPairBlock E t X) {F : Finset A}
    (hf : F ∈ E) (meet : 2 ≤ (F ∩ X).card) : F ⊆ X := by
  obtain ⟨P, sub, hp⟩ := exists_subset_card_eq meet
  rw [← hx.recover P (sub.trans inter_subset_right) hp]
  exact subset_linkBlock_of_edge hf (sub.trans inter_subset_left)

/-- Adjoining every r-set of a full block preserves the cap. -/
theorem FullPairBlock.complete (hx : FullPairBlock E t X) (cap : ShortLinks E 2 t)
    (r : ℕ) : ShortLinks (E ∪ powersetCard r X) 2 t := by
  intro P hp
  have small : (linkBlock E P \ P).card ≤ t := by
    rw [linkBlock, union_sdiff_left]
    exact cap P hp
  refine (card_le_card ?_).trans small
  intro z hz
  obtain ⟨mem, out⟩ := mem_sdiff.mp hz
  obtain ⟨F, hf, zf⟩ := mem_biUnion.mp mem
  obtain ⟨edge, pf⟩ := mem_filter.mp hf
  refine mem_sdiff.mpr ⟨?_, out⟩
  rcases mem_union.mp edge with old | added
  · exact subset_linkBlock_of_edge old pf zf
  have fx := (mem_powersetCard.mp added).1
  rw [hx.recover P (pf.trans fx) hp]
  exact fx zf

/-- Inclusion maximality forces every r-set in a full block to be present. -/
theorem FullPairBlock.fill (hx : FullPairBlock E t X) (cap : ShortLinks E 2 t)
    (u : Uniform E r) (sub : ∀ F ∈ E, F ⊆ V) (inside : X ⊆ V)
    (maximal : ∀ G, E ⊆ G → Uniform G r → (∀ F ∈ G, F ⊆ V) → ShortLinks G 2 t → G ⊆ E) :
    powersetCard r X ⊆ E := by
  refine subset_union_right.trans (maximal _ subset_union_left ?_ ?_ (hx.complete cap r))
  · intro F hf
    rcases mem_union.mp hf with old | added
    · exact u F old
    exact (mem_powersetCard.mp added).2
  intro F hf
  rcases mem_union.mp hf with old | added
  · exact sub F old
  exact (mem_powersetCard.mp added).1.trans inside

/-- This counts *all* full blocks through the good point, including
ones initially recovered at a different point. -/
theorem ShortLinks.good_full_blocks (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ t+2) (V : Finset A) (sub : ∀ F ∈ E, F ⊆ V)
    (hv : v ∈ V) (good : v ∉ badPoints V E r t) :
    ∃ C : Finset (Finset A), C.card = (V.card-1)/(t+1) ∧
      ∀ Y, Y ∈ C ↔ Y ⊆ V ∧ v ∈ Y ∧ FullPairBlock E t Y := by
  obtain ⟨B, d, _, recover⟩ := cap.good_partition u gap fit V sub hv good
  let D := B.filter fun X => X.card = t+1
  have out (X) (hx : X ∈ B) : v ∉ X :=
    fun mem => (mem_sdiff.mp (d.inside X hx mem)).2 (mem_singleton_self _)
  refine ⟨D.image (insert v), ?_, ?_⟩
  · have inj : Set.InjOn (insert v) (↑D : Set (Finset A)) := by
      intro X hx Y hy eq
      have ee := congrArg (fun Z : Finset A => Z.erase v) eq
      simpa only [erase_insert (out X (mem_filter.mp hx).1),
        erase_insert (out Y (mem_filter.mp hy).1)] using ee
    rw [card_image_of_injOn inj]
    simpa [D, Nat.add_comm 1 t, card_sdiff_of_subset (singleton_subset_iff.mpr hv)]
      using d.count ∅ (empty_subset _) rfl
  intro Y
  constructor
  · intro mem
    obtain ⟨X, hx, rfl⟩ := mem_image.mp mem
    obtain ⟨inB, size⟩ := mem_filter.mp hx
    exact ⟨insert_subset hv ((d.inside X inB).trans sdiff_subset), mem_insert_self ..,
      (recover X inB).2 size⟩
  rintro ⟨yv, vy, full⟩
  obtain ⟨z, zy, outz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset A).card < Y.card by rw [card_singleton, full.size]; omega)
  obtain ⟨X, ⟨hx, zx⟩, _⟩ := d.cover {z}
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨yv zy, outz⟩)) (card_singleton z)
  have pair : ({v,z} : Finset A).card = 2 :=
    card_pair (show v ≠ z from fun eq => outz (mem_singleton.mpr eq.symm))
  have eq := ((recover X hx).1 z (singleton_subset_iff.mp zx)).symm.trans
    (full.recover _ (insert_subset vy (singleton_subset_iff.mpr zy)) pair)
  have size := congrArg Finset.card eq
  rw [card_insert_of_notMem (out X hx), full.size] at size
  exact mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, by omega⟩, eq⟩

/-- Precisely the remainder many neighbours have deficient pair
support. A small remainder gives uncovered pairs. Otherwise all of them
recover the same short block through v. -/
theorem ShortLinks.good_deficient (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ t+2) (V : Finset A) (sub : ∀ F ∈ E, F ⊆ V)
    (hv : v ∈ V) (good : v ∉ badPoints V E r t) :
    let b := (V.card-1) % (t+1)
    let W := deficientNeighbors V E t v
    W.card = b ∧ ∀ y ∈ W, linkBlock E {v,y} = if b < r-1 then {v,y} else insert v W := by
  intro b W
  obtain ⟨B, d, _, recover⟩ := cap.good_partition u gap fit V sub hv good
  let D := B.filter fun X => X.card = t+1
  have localSize : (V \ {v}).card = V.card-1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hv), card_singleton]
  have small (X) (hx : X ∈ B) (y) (hy : y ∈ X) : y ∈ W ↔ X.card ≠ t+1 := by
    have mem := d.inside X hx hy
    have out : v ∉ X := fun h => (mem_sdiff.mp (d.inside X hx h)).2 (mem_singleton_self _)
    rw [sdiff_singleton_eq_erase] at mem
    have pair : ({v,y} : Finset A).card = 2 := card_pair (mem_erase.mp mem).1.symm
    have le := cap.block_card_le pair
    rw [(recover X hx).1 y hy, card_insert_of_notMem out] at le
    change y ∈ deficientNeighbors V E t v ↔ _
    rw [deficientNeighbors, mem_filter, and_iff_right mem,
      card_sdiff_of_subset (subset_linkBlock E _), pair, (recover X hx).1 y hy,
      card_insert_of_notMem out]
    omega
  have left : W = (V \ {v}) \ D.biUnion (fun X => X) := by
    ext y
    rw [mem_sdiff]
    constructor
    · intro mem
      refine ⟨by rw [sdiff_singleton_eq_erase]; exact (mem_filter.mp mem).1, ?_⟩
      intro bad
      obtain ⟨X, hx, yx⟩ := mem_biUnion.mp bad
      obtain ⟨hx, full⟩ := mem_filter.mp hx
      exact (small X hx y yx).mp mem full
    rintro ⟨mem, out⟩
    obtain ⟨X, ⟨hx, yx⟩, _⟩ := d.cover {y} (singleton_subset_iff.mpr mem) (card_singleton _)
    have yx := singleton_subset_iff.mp yx
    exact (small X hx y yx).mpr fun full =>
      out (mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hx, full⟩, yx⟩)
  have size : W.card = b := by
    rw [left]
    simpa [D, b, Nat.add_comm 1 t, localSize] using d.leave_size ∅ (empty_subset _) rfl
  refine ⟨size, ?_⟩
  intro y mem
  have yv := (mem_sdiff.mp (show y ∈ (V \ {v}) \ D.biUnion (fun X => X) by rwa [← left])).1
  obtain ⟨X, ⟨hx, yx⟩, _⟩ := d.cover {y} (singleton_subset_iff.mpr yv) (card_singleton _)
  have ys := singleton_subset_iff.mp yx
  have shape := (d.shapes X hx).resolve_left (by
    have := (small X hx y ys).mp mem
    omega)
  rw [Nat.zero_add, Nat.sub_zero, Nat.sub_zero, localSize, shortWidth] at shape
  rw [(recover X hx).1 y ys]
  change X.card = if b < r-1 then 1 else b at shape
  split
  · rename_i tiny
    rw [ite_eq_left tiny] at shape
    rw [← eq_of_subset_of_card_le yx (by rw [shape, card_singleton])]
  rename_i large
  rw [ite_eq_right large] at shape
  have subW : X ⊆ W := fun z hz => (small X hx z hz).mpr ((small X hx y ys).mp mem)
  rw [eq_of_subset_of_card_le subW (by omega)]

end Stars
