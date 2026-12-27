import StarSevenDefs

/-!
# Counting the two types of optimal families at degree seven

Each core in the exceptional nine-point remainder gives three different
four-sets, and no four-set can contain both cores. Adjoining all
four-sets of a fresh five-set then increases both counts by five.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {V P L : Finset A} {E : Finset (Finset A)}

private theorem seven_extensions (size : P.card = 3) (apart : Disjoint P L)
    (core : P ⊆ V) (leaves : L ⊆ V) :
    (L.image fun x => insert x P).card = L.card ∧
      ∀ F ∈ L.image (fun x => insert x P), P ⊆ F ∧ F ∈ V.powersetCard 4 := by
  constructor
  · apply card_image_of_injOn
    intro x hx y _ eq
    exact (insert_inj (disjoint_right.mp apart hx)).mp eq
  intro F hf
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
  refine ⟨subset_insert _ _, mem_powersetCard.mpr ⟨insert_subset (leaves hx) core, ?_⟩⟩
  rw [card_insert_of_notMem (disjoint_right.mp apart hx), size]

private theorem seven_nine_count (special : SevenNine V E) :
    E ⊆ V.powersetCard 4 ∧ E.card = rounded V.card 5 4 := by
  obtain ⟨P, Q, L, p, q, l, pq, pl, ql, rfl, rfl⟩ := special
  obtain ⟨cp, hp⟩ := seven_extensions p pl
    (show P ⊆ P ∪ Q ∪ L from subset_union_left.trans subset_union_left) subset_union_right
  obtain ⟨cq, hq⟩ := seven_extensions q ql
    (show Q ⊆ P ∪ Q ∪ L from subset_union_right.trans subset_union_left) subset_union_right
  have apart : Disjoint (L.image fun x => insert x P) (L.image fun x => insert x Q) := by
    apply disjoint_left.mpr
    intro F a b
    have count := card_le_card (union_subset (hp F a).1 (hq F b).1)
    rw [card_union_of_disjoint pq, p, q, (mem_powersetCard.mp (hp F a).2).2] at count
    omega
  refine ⟨union_subset (fun F h => (hp F h).2) (fun F h => (hq F h).2), ?_⟩
  rw [card_union_of_disjoint apart, cp, cq, card_union_of_disjoint
    (disjoint_union_left.mpr ⟨pl, ql⟩), card_union_of_disjoint pq, p, q, l]
  decide

/-- Both remainders, followed by any number of disjoint complete five-sets,
give exactly the rounded number of four-sets on the prescribed vertices. -/
theorem SevenPattern.data (pat : SevenPattern V E) :
    Uniform E 4 ∧ (∀ F ∈ E, F ⊆ V) ∧ E.card = rounded V.card 5 4 := by
  induction pat with
  | small size =>
    refine ⟨fun _ h => (mem_powersetCard.mp h).2, fun _ h => (mem_powersetCard.mp h).1, ?_⟩
    simp [rounded, Nat.div_eq_of_lt size, Nat.mod_eq_of_lt size]
  | nine special =>
    obtain ⟨sub, count⟩ := seven_nine_count special
    exact ⟨fun _ h => (mem_powersetCard.mp (sub h)).2,
      fun _ h => (mem_powersetCard.mp (sub h)).1, count⟩
  | @add X V E size apart _ ih =>
    obtain ⟨u, onV, count⟩ := ih
    have separate : Disjoint (X.powersetCard 4) E := by
      apply disjoint_left.mpr
      intro F hf he
      obtain ⟨inside, four⟩ := mem_powersetCard.mp hf
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < F.card by omega)
      exact disjoint_left.mp apart (inside hx) (onV F he hx)
    refine ⟨?_, ?_, ?_⟩
    · intro F hf
      exact (mem_union.mp hf).elim (fun h => (mem_powersetCard.mp h).2) (u F)
    · intro F hf
      rcases mem_union.mp hf with h | h
      · exact (mem_powersetCard.mp h).1.trans subset_union_left
      exact (onV F h).trans subset_union_right
    rw [card_union_of_disjoint separate, card_powersetCard, count,
      card_union_of_disjoint apart, size, Nat.add_comm 5 V.card]
    unfold rounded
    rw [Nat.add_div_right _ (by decide : 0 < 5), Nat.add_mod_right]
    ring

end Stars
