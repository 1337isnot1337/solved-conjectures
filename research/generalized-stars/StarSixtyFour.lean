import StarResidue
import Mathlib.Algebra.Field.ZMod

/-!
# A 64-point design with blocks of sizes four and six

The cosets of the subgroup of elements killed by two give the small
blocks. Translating two six-point sets gives a group divisible design
of type 4^16. The finite certificate consists of the 60 differences
from the two sets. The rest of the argument uses translation.

For the general method see Buratti and Nakić, Designs over finite fields
by difference methods, arXiv:1808.06657v2, Definition 1.5 and Theorem 1.6.
The two starters below were obtained by searching for complementary
sets of differences in the product of two cyclic groups of order eight.
-/

namespace Stars
open Finset

namespace SixtyFour

private abbrev G := ZMod 8 × ZMod 8

private def H : Finset G := {(0,0), (4,0), (0,4), (4,4)}

private def base (b : Bool) : Finset G :=
  if b then {(0,0), (2,0), (0,1), (2,3), (1,5), (5,7)}
  else {(0,0), (1,0), (2,1), (1,2), (6,2), (4,5)}

private theorem order : (univ : Finset G).card = 64 := by
  rw [card_univ, Fintype.card_prod, ZMod.card]

private theorem short_card : H.card = 4 := by decide
private theorem base_card (b : Bool) : (base b).card = 6 := by cases b <;> decide
private theorem zero_in : (0 : G) ∈ H := by decide
private theorem closed : ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H := by decide

private def tag {A : Type*} [DecidableEq A] (s : Bool → Finset A) : Finset (Bool × A) :=
  (univ : Finset Bool).biUnion fun b => (s b).image (Prod.mk b)

private theorem mem_tag {A : Type*} [DecidableEq A] {s : Bool → Finset A} {b : Bool} {u : A} :
    (b,u) ∈ tag s ↔ u ∈ s b := by cases b <;> simp [tag]

private theorem card_tag {A : Type*} [DecidableEq A] (s : Bool → Finset A) :
    (tag s).card = (s false).card + (s true).card := by
  rw [tag, card_biUnion]
  · have inj (b : Bool) : Function.Injective (Prod.mk b : A → Bool × A) :=
      fun _ _ h => (Prod.mk.inj h).2
    simp only [card_image_of_injective _ (inj _), Fintype.sum_bool, add_comm]
  intro b _ c _ ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, _, hu⟩ := mem_image.mp hx
  obtain ⟨v, _, hv⟩ := mem_image.mp hy
  exact ne (Prod.mk.inj (hu.trans hv.symm)).1

private def pairs := tag fun b => (base b).offDiag

private def diff (p : Bool × G × G) := p.2.1 - p.2.2

private theorem mem_pairs {b : Bool} {u v : G} :
    (b,u,v) ∈ pairs ↔ u ∈ base b ∧ v ∈ base b ∧ u ≠ v := by
  rw [pairs, mem_tag, mem_offDiag]

/- Compute only the size of the image of the 60 ordered pairs. -/
set_option maxRecDepth 5000 in
private theorem diff_check : (pairs.image diff).card = 60 := by decide

private theorem pair_card : pairs.card = 60 := by
  simp [pairs, card_tag, offDiag_card, base_card]

private theorem avoids : ∀ b, ∀ u ∈ base b, ∀ v ∈ base b, u ≠ v → u - v ∉ H := by decide

private theorem complete : pairs.image diff = univ \ H := by
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨⟨b,u,v⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hu, hv, ne⟩ := mem_pairs.mp hp
    exact mem_sdiff.mpr ⟨mem_univ _, avoids b u hu v hv ne⟩
  rw [card_sdiff_of_subset (subset_univ _), order, short_card, diff_check]

private theorem diff_inj : Set.InjOn diff pairs :=
  card_image_iff.mp (diff_check.trans pair_card.symm)

private def shift (t : G) (S : Finset G) : Finset G := S.image (fun x => x + t)

private theorem mem_shift {x t : G} {S : Finset G} :
    x ∈ shift t S ↔ x - t ∈ S := by
  rw [shift, mem_image]
  exact ⟨fun ⟨y, h, e⟩ => (sub_eq_iff_eq_add.mpr e.symm).symm ▸ h,
    fun h => ⟨_, h, sub_add_cancel _ _⟩⟩

private theorem shift_card (t : G) (S : Finset G) : (shift t S).card = S.card :=
  card_image_of_injective S (add_left_injective t)

private theorem coset {x t : G} (h : x ∈ shift t H) : shift t H = shift x H := by
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [mem_shift] at h hy ⊢
    simpa only [sub_sub_sub_cancel_right] using closed _ hy _ h
  rw [shift_card, shift_card]

private def blocks : Finset (Finset G) :=
  (univ : Finset G).biUnion fun t => {shift t H, shift t (base false), shift t (base true)}

private theorem mem_blocks {S : Finset G} : S ∈ blocks ↔
    (∃ t, S = shift t H) ∨ (∃ b t, S = shift t (base b)) := by
  simp only [blocks, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨t,h|h|h⟩
    · exact .inl ⟨t,h⟩
    · exact .inr ⟨false,t,h⟩
    exact .inr ⟨true,t,h⟩
  rintro (⟨t,h⟩ | ⟨b,t,h⟩)
  · exact ⟨t,.inl h⟩
  cases b
  · exact ⟨t,.inr (.inl h)⟩
  exact ⟨t,.inr (.inr h)⟩

attribute [local irreducible] blocks

private theorem long_diff {x y t : G} {b : Bool} (ne : x ≠ y)
    (hx : x ∈ shift t (base b)) (hy : y ∈ shift t (base b)) :
    (b,x-t,y-t) ∈ pairs ∧ x-y ∉ H := by
  have h : x-t ≠ y-t := fun e => ne (sub_left_inj.mp e)
  rw [mem_shift] at hx hy
  refine ⟨mem_pairs.mpr ⟨hx, hy, h⟩, ?_⟩
  simpa only [sub_sub_sub_cancel_right] using avoids b _ hx _ hy h

/-- Two distinct common points identify both the starter and its translation. -/
private theorem unique_long {x y t s : G} {b c : Bool} (ne : x ≠ y)
    (hx : x ∈ shift t (base b)) (hy : y ∈ shift t (base b))
    (gx : x ∈ shift s (base c)) (gy : y ∈ shift s (base c)) :
    b = c ∧ t = s := by
  have eq := diff_inj (long_diff ne hx hy).1 (long_diff ne gx gy).1
    (by simp [diff, sub_sub_sub_cancel_right])
  obtain ⟨h, e⟩ := Prod.mk.inj eq
  exact ⟨h, sub_right_injective (Prod.mk.inj e).1⟩

private theorem pair_cover {x y : G} (ne : x ≠ y) :
    ∃! S, S ∈ blocks ∧ x ∈ S ∧ y ∈ S := by
  by_cases h : x - y ∈ H
  · refine ⟨shift y H, ⟨mem_blocks.mpr (.inl ⟨y,rfl⟩), mem_shift.mpr h, ?_⟩, ?_⟩
    · rw [mem_shift, sub_self]
      exact zero_in
    rintro S ⟨hs, hx, hy⟩
    rcases mem_blocks.mp hs with ⟨t,rfl⟩ | ⟨b,t,rfl⟩
    · exact coset hy
    exact ((long_diff ne hx hy).2 h).elim
  have covered : x-y ∈ pairs.image diff := by
    rw [complete]
    exact mem_sdiff.mpr ⟨mem_univ _, h⟩
  obtain ⟨⟨b,u,v⟩, hp, e⟩ := mem_image.mp covered
  obtain ⟨hu, hv, _⟩ := mem_pairs.mp hp
  change u - v = x - y at e
  let t := x-u
  have hx : x ∈ shift t (base b) := by
    rw [mem_shift, show t = x-u from rfl, sub_sub_self]
    exact hu
  have hy : y ∈ shift t (base b) := by
    have eq : t = y-v := sub_eq_sub_iff_sub_eq_sub.mp e.symm
    rw [mem_shift, eq, sub_sub_self]
    exact hv
  refine ⟨shift t (base b), ⟨mem_blocks.mpr (.inr ⟨b,t,rfl⟩), hx, hy⟩, ?_⟩
  rintro S ⟨hs, gx, gy⟩
  rcases mem_blocks.mp hs with ⟨s,rfl⟩ | ⟨c,s,rfl⟩
  · rw [coset gy, mem_shift] at gx
    exact (h gx).elim
  obtain ⟨rfl, eq⟩ := unique_long ne gx gy hx hy
  rw [eq]

/-- Choose a starter and one of its six points to be translated to x. -/
private theorem count_at (x : G) :
    (blocks.filter fun S => x ∈ S ∧ S.card = 6).card = 12 := by
  let f (p : Bool × G) := shift (x-p.2) (base p.1)
  have hit (b : Bool) (u : G) (hu : u ∈ base b) : x ∈ shift (x-u) (base b) := by
    rwa [mem_shift, sub_sub_self]
  have eq : blocks.filter (fun S => x ∈ S ∧ S.card = 6) = (tag base).image f := by
    ext S
    rw [mem_filter, mem_blocks, mem_image]
    constructor
    · rintro ⟨(⟨t,rfl⟩ | ⟨b,t,rfl⟩), hx, sz⟩
      · rw [shift_card, short_card] at sz
        contradiction
      refine ⟨(b,x-t), mem_tag.mpr (mem_shift.mp hx), ?_⟩
      simp [f]
    rintro ⟨⟨b,u⟩, hp, rfl⟩
    exact ⟨.inr ⟨b,x-u,rfl⟩, hit b u (mem_tag.mp hp), (shift_card _ _).trans (base_card b)⟩
  have inj : Set.InjOn f (tag base) := by
    rintro ⟨b,u⟩ hu ⟨c,v⟩ hv e
    change shift (x-u) (base b) = shift (x-v) (base c) at e
    have card : (shift (x-u) (base b)).card = 6 := (shift_card _ _).trans (base_card b)
    obtain ⟨y, hy, ne⟩ := exists_mem_ne (show 1 < (shift (x-u) (base b)).card by omega) x
    have hx := hit b u (mem_tag.mp hu)
    obtain ⟨h, g⟩ := unique_long ne hy hx (e ▸ hy : y ∈ shift (x-v) (base c)) (hit c v (mem_tag.mp hv))
    exact Prod.ext h (sub_right_injective g)
  rw [eq, card_image_of_injOn inj, card_tag, base_card, base_card]

private theorem design : RoundedBlocks univ blocks 1 4 4 := by
  refine ⟨fun _ _ => subset_univ _, ?_, ?_, ?_⟩
  · intro S hs
    rw [order]
    rcases mem_blocks.mp hs with ⟨t,rfl⟩ | ⟨b,t,rfl⟩
    · exact .inr ((shift_card _ _).trans short_card)
    exact .inl ((shift_card _ _).trans (base_card b))
  · intro P _ hp
    obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp hp
    simpa only [insert_subset_iff, singleton_subset_iff] using pair_cover ne
  intro P _ hp
  obtain ⟨x,rfl⟩ := card_eq_one.mp hp
  rw [order]
  simpa only [singleton_subset_iff] using count_at x

end SixtyFour

/-- The two block sizes six and four realize the rounded profile
on 64 points, with twelve full blocks through each point. -/
theorem sixty_four_blocks :
    ∃ B : Finset (Finset (ZMod 8 × ZMod 8)), RoundedBlocks univ B 1 4 4 :=
  ⟨SixtyFour.blocks, SixtyFour.design⟩

end Stars
