import WildElevenActive

/-!
# Collision counts in the two parts

Every collision has zero, two or four endpoints in the full part.
Every pair of full vertices belongs to ten collisions, of which six
lie entirely in the full part.
-/

namespace WildFour.Factorization.Eleven
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {O : Finset V}


namespace Dense

variable (d : Dense F O)
include d

private theorem full_ends (c : C) :
    (F.ends (full F O) c).card = if c ∈ colours F O 10 then 6 else 0 := by
  by_cases high : c ∈ colours F O 10
  · have eq : F.ends (full F O) c = full F O :=
      filter_true_of_mem fun _ hx => (d.full_mate hx).mpr high
    rw [eq, d.size_full, ite_eq_left high]
  have eq : F.ends (full F O) c = ∅ :=
    filter_eq_empty_iff.mpr fun _ hx h => high ((d.full_mate hx).mp h)
  rw [eq, card_empty, ite_eq_right high]

private theorem rest_ends (c : C) :
    (F.ends (rest F O) c).card = if c ∈ colours F O 10 then 4 else 0 := by
  by_cases high : c ∈ colours F O 10
  · have eq : F.ends O c = full F O ∪ F.ends (rest F O) c := by
      ext x
      constructor
      · intro h
        obtain ⟨ho, hm⟩ := mem_filter.mp h
        by_cases hx : x ∈ full F O
        · exact mem_union_left _ hx
        have hr := mem_sdiff.mpr ⟨ho, hx⟩
        have no : F.mate c x ∉ full F O := by
          intro w
          have := mem_colours.mp (row_sub _ _ _ ((d.rest_mate hr).mp w))
          have := mem_colours.mp high
          omega
        exact mem_union_right _ (mem_filter.mpr ⟨hr, mem_sdiff.mpr ⟨hm, no⟩⟩)
      intro h
      rcases mem_union.mp h with hx | hx
      · exact mem_filter.mpr ⟨full_sub _ _ hx, mem_hit.mp (full_hits hx high)⟩
      · exact mem_filter.mpr ⟨rest_sub _ _ (mem_filter.mp hx).1, rest_sub _ _ (mem_filter.mp hx).2⟩
    have h := mem_colours.mp high
    have ds : Disjoint (full F O) (F.ends (rest F O) c) :=
      disjoint_left.mpr fun _ hx hm => rest_out (mem_filter.mp hm).1 hx
    rw [eq, card_union_of_disjoint ds, d.size_full] at h
    rw [ite_eq_left high]
    omega
  have eq : F.ends (rest F O) c = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hm
    have lo := (d.dichotomy c).resolve_right (fun h => high (mem_colours.mpr h))
    exact rest_out hm ((d.rest_mate hx).mpr (mem_inter.mpr
      ⟨mem_colours.mpr lo, mem_hit.mpr (rest_sub _ _ hm)⟩))
  rw [eq, card_empty, ite_eq_right high]

private theorem part_weight {S : Finset V} {a : ℕ}
    (h : ∀ c, (F.ends S c).card = if c ∈ colours F O 10 then a else 0) :
    8 * (F.collisions S).card = a * (a - 2) * 5 := by
  have e (c : C) : (F.ends S c).card * ((F.ends S c).card - 2) =
      a * (a - 2) * (if c ∈ colours F O 10 then 1 else 0) := by
    rw [h]
    split <;> simp
  rw [F.collision_mass, sum_congr rfl (fun c _ => e c), ← mul_sum, ← card_filter,
    filter_mem_eq_inter, univ_inter, d.counts.1]

theorem weight_full : (F.collisions (full F O)).card = 15 := by
  have := d.part_weight d.full_ends
  omega

theorem weight_rest : (F.collisions (rest F O)).card = 5 := by
  have := d.part_weight d.rest_ends
  omega

private theorem four_lower {S : Finset V} {a : ℕ}
    (h : ∀ c, (F.ends S c).card = if c ∈ colours F O 10 then a else 0)
    {Y : Finset V} (sub : Y ⊆ S) (sz : Y.card = 4) : 1 ≤ (F.collisions Y).card := by
  by_contra low
  have point (c : C) (_ : c ∈ univ) :
      (F.ends Y c).card ≤ 2 * (if c ∈ colours F O 10 then 1 else 0) := by
    by_cases hc : c ∈ colours F O 10
    · rw [ite_eq_left hc]
      have p := single_le_sum (f := fun i => (F.ends Y i).card * ((F.ends Y i).card - 2))
        (fun _ _ => Nat.zero_le _) (mem_univ c)
      rw [← F.collision_mass] at p
      by_contra no
      have := Nat.mul_pos (show 0 < (F.ends Y c).card by omega)
        (show 0 < (F.ends Y c).card - 2 by omega)
      omega
    have le : F.ends Y c ⊆ F.ends S c := by
      intro x hx
      exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1, sub (mem_filter.mp hx).2⟩
    have := card_le_card le
    rw [h, ite_eq_right hc] at this
    omega
  have q := sum_le_sum point
  rw [F.mass, sz, ← mul_sum, ← card_filter, filter_mem_eq_inter, univ_inter, d.counts.1] at q
  omega

theorem full_four : ∀ A ⊆ full F O, A.card = 4 → (F.collisions A).card = 1 := by
  apply F.collision_uniform (by decide) (fun _ sub sz => d.four_lower d.full_ends sub sz)
  rw [d.size_full, d.weight_full]
  decide

theorem rest_four : ∀ A ⊆ rest F O, A.card = 4 → (F.collisions A).card = 1 := by
  apply F.collision_uniform (by decide) (fun _ sub sz => d.four_lower d.rest_ends sub sz)
  rw [d.size_rest, d.weight_rest]
  decide

private theorem full_five {x : V} (hx : x ∈ full F O) :
    (F.collisions ((full F O).erase x)).card = 5 := by
  have h := sum_const_nat (s := ((full F O).erase x).powersetCard 4)
    (f := fun Y => (F.collisions Y).card) (m := 1) (fun Y hy => d.full_four Y
      ((mem_powersetCard.mp hy).1.trans (erase_subset x _)) (mem_powersetCard.mp hy).2)
  rw [F.collision_sum _ _ (by decide), card_powersetCard, card_erase_of_mem hx, d.size_full,
    show Nat.choose (6 - 1) 4 = 5 by decide, Nat.choose_zero_right] at h
  omega

/-- Both edges stay within the parts, or both cross. -/
theorem split_collision {p : C × Finset V} (hp : p ∈ F.collisions O) :
    (p.2 ∩ full F O).card = 0 ∨ (p.2 ∩ full F O).card = 2 ∨ (p.2 ∩ full F O).card = 4 := by
  obtain ⟨⟨sub, sz⟩, closed⟩ := F.mem_collisions.mp hp
  have mates (x : V) (hx : x ∈ p.2) : F.mate p.1 x ∈ p.2 :=
    (mem_filter.mp (show x ∈ F.ends p.2 p.1 from closed.symm ▸ hx)).2
  by_cases hi : p.1 ∈ colours F O 10
  · have eq : F.ends (p.2 ∩ full F O) p.1 = p.2 ∩ full F O :=
      filter_true_of_mem fun x hx => mem_inter.mpr
        ⟨mates x (mem_inter.mp hx).1, (d.full_mate (mem_inter.mp hx).2).mpr hi⟩
    have even := F.endpoints_even (p.2 ∩ full F O) p.1
    rw [eq] at even
    have := card_le_card (show p.2 ∩ full F O ⊆ p.2 from inter_subset_left)
    omega
  have lo := (d.dichotomy p.1).resolve_right (fun e => hi (mem_colours.mpr e))
  have eq : (p.2 ∩ full F O).card = (p.2 \ full F O).card := by
    refine card_bij (fun x _ => F.mate p.1 x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h, f⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨mates x h, fun m => hi ((d.full_mate f).mp m)⟩
    · exact fun _ _ _ _ he => F.mate_inj _ he
    intro y hy
    obtain ⟨h, no⟩ := mem_sdiff.mp hy
    have r : y ∈ rest F O := mem_sdiff.mpr ⟨sub h, no⟩
    have f := (d.rest_mate r).mpr (mem_inter.mpr ⟨mem_colours.mpr lo,
      mem_hit.mpr (sub (mates y h))⟩)
    exact ⟨_, mem_inter.mpr ⟨mates y h, f⟩, F.invol _ _⟩
  have := card_sdiff_add_card_inter p.2 (full F O)
  omega

end Dense

variable (F O) in
def both (x y : V) : Finset (C × Finset V) :=
  (F.collisions O).filter fun p => x ∈ p.2 ∧ y ∈ p.2

variable (F O) in
def mixed (x y : V) : Finset (C × Finset V) :=
  (F.collisions O).filter fun p => p.2 ∩ full F O = {x, y}

omit [DecidableEq C] in
theorem restrict {S : Finset V} (F : Factorization V C) (sub : S ⊆ O) :
    F.collisions S = (F.collisions O).filter fun p => p.2 ⊆ S := by
  ext ⟨c, A⟩
  rw [mem_filter, F.mem_collisions, F.mem_collisions]
  exact ⟨fun h => ⟨⟨⟨h.1.1.trans sub, h.1.2⟩, h.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩

omit [DecidableEq C] in
private theorem count_both (F : Factorization V C) (O : Finset V) (x y : V) :
    (both F O x y).card + (F.collisions (O.erase x)).card + (F.collisions (O.erase y)).card =
    (F.collisions O).card + (F.collisions ((O.erase x).erase y)).card := by
  unfold both
  rw [restrict F (erase_subset x O), restrict F (erase_subset y O),
    restrict F ((erase_subset y _).trans (erase_subset x O))]
  simp only [card_filter]
  have h : (F.collisions O).card = ∑ _ ∈ F.collisions O, (1 : ℕ) := by simp
  rw [h, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have sub := (F.mem_collisions.mp hp).1.1
  simp only [subset_erase, sub]
  split_ifs <;> simp_all

namespace Dense

variable (d : Dense F O)
include d

theorem mixed_card {x y : V} (hx : x ∈ full F O) (hy : y ∈ full F O) (ne : x ≠ y) :
    (mixed F O x y).card = 4 := by
  have total := count_both F O x y
  rw [d.full_ten hx, d.full_ten hy, d.counts.2.2, d.full_nine hx (full_sub _ _ hy) ne] at total
  have small := count_both F (full F O) x y
  have tiny : (F.collisions (((full F O).erase x).erase y)).card = 1 :=
    d.full_four _ ((erase_subset _ _).trans (erase_subset _ _)) (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hy⟩), card_erase_of_mem hx, d.size_full])
  rw [d.full_five hx, d.full_five hy, d.weight_full, tiny] at small
  have sub : both F (full F O) x y ⊆ both F O x y := by
    unfold both
    rw [restrict F (full_sub _ _)]
    exact filter_subset_filter _ (filter_subset _ _)
  have eq : mixed F O x y = both F O x y \ both F (full F O) x y := by
    ext p
    unfold mixed both
    rw [restrict F (full_sub _ _)]
    simp only [mem_sdiff, mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      have e : ({x, y} : Finset V) ⊆ p.2 := h ▸ (inter_subset_left : p.2 ∩ full F O ⊆ p.2)
      have pair : x ∈ p.2 ∧ y ∈ p.2 := ⟨e (by simp), e (by simp)⟩
      refine ⟨⟨hp, pair⟩, fun rest => ?_⟩
      have size := (F.mem_collisions.mp hp).1.2
      have four := congrArg Finset.card h
      rw [inter_eq_left.mpr rest.1.2, card_pair ne, size] at four
      omega
    rintro ⟨⟨hp, pair⟩, no⟩
    have size := (F.mem_collisions.mp hp).1.2
    have le : (p.2 ∩ full F O).card < 4 := by
      by_contra big
      have e : p.2 ∩ full F O = p.2 := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact no ⟨⟨hp, inter_eq_left.mp e⟩, pair⟩
    have par := d.split_collision hp
    refine ⟨hp, (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨pair.1, hx⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨pair.2, hy⟩))) ?_).symm⟩
    rw [card_pair ne]
    omega
  rw [eq, card_sdiff_of_subset sub]
  omega

end Dense
end WildFour.Factorization.Eleven
