import StarResidue
import Mathlib.Algebra.Field.ZMod

/-!
# A cyclic example on 23 points

The twenty ordered differences of the five-point starter are distinct
and avoid 4 and −4. Its translates therefore cover every pair except
the translates of {0,4}. Use each uncovered pair as a block of its own.
-/

namespace Stars
open Finset

namespace TwentyThree

private abbrev G := ZMod 23

private def starter : Finset G := {0, 1, 3, 8, 14}

private def diff (p : G × G) : G := p.1 - p.2

private def differences := starter.offDiag.image diff

private theorem starter_card : starter.card = 5 := by decide

/-- Only the differences of the starter need to be checked. -/
private theorem certificate : differences.card = 20 ∧
    (4 : G) ∉ differences ∧ (-4 : G) ∉ differences := by decide

private theorem unique_diff : Set.InjOn diff (↑starter.offDiag : Set (G × G)) := by
  apply card_image_iff.mp
  rw [offDiag_card, starter_card]
  exact certificate.1

private theorem all_diffs {x y : G} (ne : x ≠ y) :
    x - y ∈ differences ↔ x - y ≠ 4 ∧ x - y ≠ -4 := by
  have eq : differences = (univ : Finset G) \ {0, 4, -4} := by
    apply eq_of_subset_of_card_le
    · intro d hd
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      · obtain ⟨⟨u, v⟩, h, e⟩ := mem_image.mp hd
        exact (mem_offDiag.mp h).2.2 (sub_eq_zero.mp e)
      · exact certificate.2.1 hd
      · exact certificate.2.2 hd
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, certificate.1,
      show ({0, 4, -4} : Finset G).card = 3 by decide]
  rw [eq]
  simp [sub_eq_zero, ne]

private def block (a : G) := starter.image (a + ·)

private def full := univ.image block

private def leave := (univ : Finset G).image fun a => ({a, a + 4} : Finset G)

private theorem block_card (a : G) : (block a).card = 5 :=
  (card_image_of_injective _ (add_right_injective a)).trans starter_card

private theorem leave_card {X : Finset G} (h : X ∈ leave) : X.card = 2 := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp h
  exact card_eq_two.mpr ⟨a, a + 4, fun e => (by decide : (0 : G) ≠ 4)
    (add_left_cancel (show a + 0 = a + 4 by rwa [add_zero])), rfl⟩

private theorem pair_data {x y a : G} (ne : x ≠ y) (sub : ({x,y} : Finset G) ⊆ block a) :
    ∃ p ∈ starter.offDiag, diff p = x - y ∧ a + p.1 = x := by
  obtain ⟨u, hu, e⟩ := mem_image.mp (sub (mem_insert_self _ _))
  obtain ⟨v, hv, f⟩ := mem_image.mp (sub (mem_insert_of_mem (mem_singleton_self _)))
  have uv : u ≠ v := fun h => ne (e.symm.trans ((congrArg (a + ·) h).trans f))
  refine ⟨(u,v), mem_offDiag.mpr ⟨hu, hv, uv⟩, ?_, e⟩
  rw [← e, ← f, add_sub_add_left_eq_sub]
  rfl

private theorem same_shift {x y a b : G} (ne : x ≠ y)
    (left : ({x,y} : Finset G) ⊆ block a) (right : ({x,y} : Finset G) ⊆ block b) : a = b := by
  obtain ⟨p, hp, ep, ap⟩ := pair_data ne left
  obtain ⟨q, hq, eq, bq⟩ := pair_data ne right
  have pq : p = q := unique_diff hp hq (ep.trans eq.symm)
  subst q
  exact add_right_cancel (ap.trans bq.symm)

private theorem block_injective : Function.Injective block := by
  intro a b eq
  have inside : ({a + 0, a + 1} : Finset G) ⊆ block a :=
    insert_subset (mem_image.mpr ⟨0, by decide, rfl⟩)
      (singleton_subset_iff.mpr (mem_image.mpr ⟨1, by decide, rfl⟩))
  have ne : a + 0 ≠ a + 1 := fun e => (by decide : (0 : G) ≠ 1) (add_left_cancel e)
  exact same_shift ne inside (by rw [← eq]; exact inside)

private theorem leave_iff {x y : G} (ne : x ≠ y) :
    ({x,y} : Finset G) ∈ leave ↔ x - y ∉ differences := by
  rw [all_diffs ne, not_and_or, not_not, not_not]
  constructor
  · intro h
    obtain ⟨a, _, e⟩ := mem_image.mp h
    have hx : x ∈ ({a, a + 4} : Finset G) := e.symm ▸ mem_insert_self _ _
    have hy : y ∈ ({a, a + 4} : Finset G) := e.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with h | h <;> rcases hy with k | k <;> simp [h, k] at ne ⊢
  rintro (e | e)
  · exact mem_image.mpr ⟨y, mem_univ _, by rw [sub_eq_iff_eq_add'.mp e, pair_comm]⟩
  · have e' : y - x = 4 := by rw [← neg_sub, e, neg_neg]
    exact mem_image.mpr ⟨x, mem_univ _, by rw [sub_eq_iff_eq_add'.mp e']⟩

private theorem cover_pair {x y : G} (ne : x ≠ y) :
    ∃! X, X ∈ full ∪ leave ∧ ({x,y} : Finset G) ⊆ X := by
  have small {X : Finset G} (h : X ∈ leave) (sub : ({x,y} : Finset G) ⊆ X) : X = {x,y} :=
    (eq_of_subset_of_card_le sub ((leave_card h).trans
      (card_eq_two.mpr ⟨x, y, ne, rfl⟩).symm).le).symm
  by_cases found : x - y ∈ differences
  · obtain ⟨⟨u, v⟩, h, e⟩ := mem_image.mp found
    have shift : x - u = y - v := sub_eq_sub_iff_sub_eq_sub.mp e.symm
    obtain ⟨hu, hv, _⟩ := mem_offDiag.mp h
    have sub : ({x,y} : Finset G) ⊆ block (x-u) :=
      insert_subset (mem_image.mpr ⟨u, hu, sub_add_cancel _ _⟩)
        (singleton_subset_iff.mpr (mem_image.mpr ⟨v, hv, eq_sub_iff_add_eq.mp shift⟩))
    refine ⟨_, ⟨mem_union_left leave (mem_image.mpr ⟨x-u, mem_univ _, rfl⟩), sub⟩, ?_⟩
    rintro X ⟨hx, px⟩
    rcases mem_union.mp hx with large | short
    · obtain ⟨a, _, rfl⟩ := mem_image.mp large
      exact congrArg block (same_shift ne px sub)
    exact ((leave_iff ne).mp (small short px ▸ short) found).elim
  refine ⟨{x,y}, ⟨mem_union_right full ((leave_iff ne).mpr found), Subset.rfl⟩, ?_⟩
  rintro X ⟨hx, px⟩
  rcases mem_union.mp hx with large | short
  · obtain ⟨a, _, rfl⟩ := mem_image.mp large
    obtain ⟨p, hp, ep, _⟩ := pair_data ne px
    exact (found (mem_image.mpr ⟨p, hp, ep⟩)).elim
  exact small short px

/-- Once the point x is fixed, the five possible preimages of x in the
starter give five different full blocks through x. -/
private theorem count_full (x : G) :
    ((full ∪ leave).filter fun X => ({x} : Finset G) ⊆ X ∧ X.card = 5).card = 5 := by
  have eq : ((full ∪ leave).filter fun X => ({x} : Finset G) ⊆ X ∧ X.card = 5) =
      starter.image fun u => block (x-u) := by
    ext X
    rw [mem_filter, singleton_subset_iff]
    constructor
    · rintro ⟨h, hx, size⟩
      have large := (mem_union.mp h).resolve_right fun short =>
        (by decide : 2 ≠ 5) ((leave_card short).symm.trans size)
      obtain ⟨a, _, rfl⟩ := mem_image.mp large
      obtain ⟨u, hu, e⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨u, hu, congrArg block (eq_sub_iff_add_eq.mpr e).symm⟩
    intro h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact ⟨mem_union_left leave (mem_image.mpr ⟨x-u, mem_univ _, rfl⟩),
      mem_image.mpr ⟨u, hu, sub_add_cancel _ _⟩, block_card _⟩
  rw [eq, card_image_of_injective, starter_card]
  exact fun _ _ h => sub_right_inj.mp (block_injective h)

end TwentyThree

open TwentyThree in
/-- A rounded block family whose remainder is too small to support
a triple in a point link. -/
theorem twenty_three_blocks :
    ∃ B : Finset (Finset (ZMod 23)), RoundedBlocks univ B 1 3 4 := by
  refine ⟨full ∪ leave, fun _ _ => subset_univ _, ?_, ?_, ?_⟩
  · intro X hx
    rcases mem_union.mp hx with large | short
    · obtain ⟨a, _, rfl⟩ := mem_image.mp large
      exact .inl (block_card a)
    rw [card_univ, ZMod.card]
    exact .inr (leave_card short)
  · intro P _ hp
    obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp hp
    exact cover_pair ne
  · intro P _ hp
    obtain ⟨x, rfl⟩ := card_eq_one.mp hp
    rw [card_univ, ZMod.card]
    exact count_full x

end Stars
