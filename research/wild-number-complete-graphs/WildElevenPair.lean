import WildElevenRows

/-!
# Incidence of three-edge colours

The vertices meeting all five frequent colours have rigid pairwise
intersections in the incidence matrix of the ten remaining colours.
-/

namespace WildFour.Factorization.Eleven
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {O : Finset V}

variable (F O) in
def row (x : V) := colours F O 6 ∩ hit F O x

variable (F O) in
def gap (x : V) := (colours F O 10 \ hit F O x).card

variable (F O) in
def full := O.filter fun x => gap F O x = 0

variable (F O) in
def rest := O \ full F O

theorem row_sub (F : Factorization V C) (O : Finset V) (x : V) :
    row F O x ⊆ colours F O 6 := inter_subset_left

@[simp] theorem mem_full {x : V} : x ∈ full F O ↔ x ∈ O ∧ gap F O x = 0 := mem_filter

theorem full_hits {x : V} (hx : x ∈ full F O) : colours F O 10 ⊆ hit F O x :=
  sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (mem_full.mp hx).2)

theorem full_sub (F : Factorization V C) (O : Finset V) : full F O ⊆ O := filter_subset _ _

theorem rest_sub (F : Factorization V C) (O : Finset V) : rest F O ⊆ O := sdiff_subset

theorem rest_out {x : V} (hx : x ∈ rest F O) : x ∉ full F O := (mem_sdiff.mp hx).2

theorem out_ne {x y : V} (hx : x ∈ full F O) (hy : y ∈ rest F O) : x ≠ y :=
  fun e => rest_out hy (e ▸ hx)

namespace Dense

variable (d : Dense F O)
include d

theorem gap_sum : ∑ x ∈ O, gap F O x = 5 := by
  unfold gap
  rw [gaps, d.size, d.counts.1]

theorem row_card {x : V} (hx : x ∈ O) : (row F O x).card = 5 + gap F O x := by
  have e : hit F O x \ colours F O 10 = row F O x := by
    ext c
    simp only [mem_sdiff, mem_colours, row, mem_inter]
    rcases d.dichotomy c with h | h <;> simp [h]
  have h := card_sdiff_add_card_inter (hit F O x) (colours F O 10)
  have h' := card_sdiff_add_card_inter (colours F O 10) (hit F O x)
  rw [e, inter_comm, hit_card F hx, d.size] at h
  rw [d.counts.1] at h'
  unfold gap
  omega

theorem full_card {x : V} (hx : x ∈ full F O) : (row F O x).card = 5 := by
  rw [d.row_card (mem_full.mp hx).1, (mem_full.mp hx).2]

theorem full_ten {x : V} (hx : x ∈ full F O) : (F.collisions (O.erase x)).card = 50 := by
  have h := d.lose (mem_full.mp hx).1 (fun c ne =>
    mem_hit.mp (full_hits hx (mem_colours.mpr ((d.dichotomy c).resolve_left ne))))
  rw [d.counts.2.2] at h
  omega

theorem full_nine {x y : V} (hx : x ∈ full F O) (hy : y ∈ O) (ne : x ≠ y) :
    (F.collisions ((O.erase x).erase y)).card = 30 := by
  have s : (O.erase x).card = 10 := by rw [card_erase_of_mem (mem_full.mp hx).1, d.size]
  have h : y ∈ O.erase x := mem_erase.mpr ⟨ne.symm, hy⟩
  apply F.collision_uniform (X := O.erase x) (k := 9) (by decide)
    (fun _ yx sz => F.nine_lower_bound d.seven (yx.trans (erase_subset x O)) sz) _
    _ (erase_subset y _)
  · rw [card_erase_of_mem h, s]
  · rw [s, d.full_ten hx]
    decide

private theorem pair_cost {x y : V} (hx : x ∈ full F O) (hy : y ∈ O) (ne : x ≠ y) (c : C) :
    (F.ends (O.erase x) c).card * ((F.ends (O.erase x) c).card - 2) +
      8 * (if c ∈ row F O x ∩ row F O y then 1 else 0) +
      8 * (if c = F.colour y x then (if (F.ends O c).card = 10 then 3 else 1) else 0) =
    (F.ends ((O.erase x).erase y) c).card * ((F.ends ((O.erase x).erase y) c).card - 2) +
      16 * (if F.mate c y ∈ O then 1 else 0) +
      8 * (if c ∈ colours F O 10 ∩ hit F O y then 1 else 0) := by
  have mx := (mem_full.mp hx).1
  have a := erase_ends F mx c
  have b := erase_ends F (mem_erase.mpr ⟨ne.symm, hy⟩) c
  have h : (F.ends O c).card = 10 → F.mate c x ∈ O :=
    fun e => mem_hit.mp (full_hits hx (mem_colours.mpr e))
  have linked : c = F.colour y x ↔ F.mate c y = x := eq_comm.trans (F.edge c _ _ ne.symm)
  simp only [row, mem_inter, mem_colours, mem_hit, linked]
  simp only [mem_erase] at b
  by_cases e : F.mate c y = x
  · have v : F.mate c x ∈ O := by rw [← e, F.invol]; exact hy
    rcases d.dichotomy c with t | t <;> rw [t] at a ⊢ <;> simp [e, v, mx] at a b ⊢ <;>
      have l : (F.ends (O.erase x) c).card = (F.ends ((O.erase x).erase y) c).card := by omega
    all_goals rw [l]
  by_cases u : F.mate c y ∈ O
  · rcases d.dichotomy c with t | t <;> rw [t] at a h ⊢ <;>
      by_cases v : F.mate c x ∈ O <;> simp [e, u, v] at a b h ⊢
    all_goals
      have p : (F.ends (O.erase x) c).card = 4 ∨ (F.ends (O.erase x) c).card = 6 ∨
          (F.ends (O.erase x) c).card = 8 := by omega
      rcases p with p | p | p <;> rw [p] at a b ⊢ <;> try omega
    all_goals
      have q : (F.ends ((O.erase x).erase y) c).card = 2 ∨
          (F.ends ((O.erase x).erase y) c).card = 4 ∨
          (F.ends ((O.erase x).erase y) c).card = 6 := by omega
      rcases q with q | q | q <;> rw [q] at b ⊢ <;> omega
  · simp [e, u] at b ⊢
    rw [b]

/-- The colour of the edge itself accounts for the difference between
the two possible intersection sizes. -/
theorem pair {x y : V} (hx : x ∈ full F O) (hy : y ∈ O) (ne : x ≠ y) :
    (row F O x ∩ row F O y).card + gap F O y =
      if F.colour x y ∈ colours F O 10 then 2 else 4 := by
  have total := sum_congr (s₁ := univ) rfl (fun c _ => d.pair_cost hx hy ne c)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← F.collision_mass, ← F.collision_mass, d.full_ten hx, d.full_nine hx hy ne,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter, ← card_filter,
    filter_mem_eq_inter, univ_inter, filter_mem_eq_inter, univ_inter, sum_ite_eq',
    ite_eq_left (mem_univ _), F.symm y x] at total
  have h := card_sdiff_add_card_inter (colours F O 10) (hit F O y)
  rw [d.counts.1] at h
  have h' := hit_card F hy
  rw [d.size] at h'
  unfold hit at h'
  unfold gap
  simp only [mem_colours]
  split <;> split at total <;> omega

theorem few_rest : (rest F O).card ≤ 5 := by
  have point (x : V) (_ : x ∈ O) :
      (if gap F O x ≠ 0 then 1 else 0) ≤ gap F O x := by split <;> omega
  have all := sum_le_sum point
  rw [← card_filter, d.gap_sum] at all
  have eq : rest F O = O.filter (fun x => gap F O x ≠ 0) := by
    ext x
    simp only [rest, mem_sdiff, mem_full, mem_filter, ne_eq]
    tauto
  rwa [eq]

theorem enough : 6 ≤ (full F O).card := by
  have h : (rest F O).card + (full F O).card = O.card :=
    card_sdiff_add_card_eq_card (full_sub F O)
  have := d.few_rest
  rw [d.size] at h
  omega

theorem small_gap {y : V} (hy : y ∈ O) : gap F O y ≤ 1 := by
  by_contra big
  have high (x : V) (hx : x ∈ full F O) :
      row F O x ∪ row F O y = colours F O 6 := by
    have ne : x ≠ y := by
      rintro rfl
      exact big (by rw [(mem_full.mp hx).2]; decide)
    have p := d.pair hx hy ne
    have h := card_union_add_card_inter (row F O x) (row F O y)
    rw [d.full_card hx, d.row_card hy] at h
    refine eq_of_subset_of_card_le (union_subset (row_sub _ _ _) (row_sub _ _ _)) ?_
    rw [d.threes]
    split at p <;> omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (full F O).card by have := d.enough; omega)
  have ne : x ≠ y := by
    rintro rfl
    exact big (by rw [(mem_full.mp hx).2]; decide)
  have p := d.pair hx hy ne
  have h := card_union_add_card_inter (row F O x) (row F O y)
  rw [high x hx, d.threes, d.full_card hx, d.row_card hy] at h
  have pos : 0 < (colours F O 6 \ row F O y).card := by
    rw [card_sdiff_of_subset (row_sub _ _ _), d.threes, d.row_card hy]
    split at p <;> omega
  obtain ⟨c, hc⟩ := card_pos.mp pos
  obtain ⟨c6, miss⟩ := mem_sdiff.mp hc
  have cover : full F O ⊆ F.ends O c := by
    intro z hz
    have cz := mem_union.mp (show c ∈ row F O z ∪ row F O y by rwa [high z hz])
    exact mem_filter.mpr ⟨full_sub F O hz, mem_hit.mp (mem_inter.mp (cz.resolve_right miss)).2⟩
  have upper := card_le_card cover
  rw [mem_colours.mp c6] at upper
  have one (z : V) (hz : z ∈ rest F O) : 1 ≤ gap F O z := by
    have no := rest_out hz
    rw [mem_full] at no
    exact Nat.one_le_iff_ne_zero.mpr (fun e => no ⟨rest_sub F O hz, e⟩)
  have low := sum_le_sum (s := (rest F O).erase y) (f := fun _ => 1) (g := gap F O)
    (fun z hz => one z (erase_subset _ _ hz))
  have yr : y ∈ rest F O := mem_sdiff.mpr ⟨hy, fun h => big (by rw [(mem_full.mp h).2]; decide)⟩
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem yr, Nat.cast_id] at low
  have su := sum_le_sum_of_subset (f := gap F O) (rest_sub F O)
  rw [d.gap_sum, ← add_sum_erase _ _ yr] at su
  have size : (rest F O).card = 11 - (full F O).card := by
    unfold rest
    rw [card_sdiff_of_subset (full_sub _ _), d.size]
  omega

theorem rest_gap {x : V} (hx : x ∈ rest F O) : gap F O x = 1 := by
  have h := rest_sub _ _ hx
  have no : gap F O x ≠ 0 := fun e => rest_out hx (mem_full.mpr ⟨h, e⟩)
  have := d.small_gap h
  omega

theorem size_rest : (rest F O).card = 5 := by
  have eq : ∑ x ∈ O, (if x ∈ rest F O then 1 else 0) = ∑ x ∈ O, gap F O x := by
    refine sum_congr rfl fun x hx => ?_
    split
    · exact (d.rest_gap ‹_›).symm
    · have f : x ∈ full F O := Classical.byContradiction fun h =>
        ‹x ∉ rest F O› (mem_sdiff.mpr ⟨hx, h⟩)
      exact (mem_full.mp f).2.symm
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (rest_sub _ _), d.gap_sum] at eq
  exact eq

theorem size_full : (full F O).card = 6 := by
  have m : (rest F O).card + (full F O).card = O.card :=
    card_sdiff_add_card_eq_card (full_sub F O)
  rw [d.size_rest, d.size] at m
  omega

theorem inside {x y : V} (hx : x ∈ full F O) (hy : y ∈ full F O) (ne : x ≠ y) :
    (row F O x ∩ row F O y).card = if F.colour x y ∈ colours F O 10 then 2 else 4 := by
  simpa only [(mem_full.mp hy).2, Nat.add_zero] using d.pair hx (full_sub _ _ hy) ne

theorem across {x y : V} (hx : x ∈ full F O) (hy : y ∈ rest F O) :
    (row F O x ∩ row F O y).card = if F.colour x y ∈ colours F O 10 then 1 else 3 := by
  have p := d.pair hx (rest_sub _ _ hy) (out_ne hx hy)
  rw [d.rest_gap hy] at p
  by_cases h : F.colour x y ∈ colours F O 10 <;> simp [h] at p ⊢ <;> omega

end Dense
end WildFour.Factorization.Eleven
