import WildElevenPair

/-!
# All edges between full vertices use frequent colours

An endpoint of an infrequent edge between full vertices has a colour
that occurs in no other full vertex's row. Counting such colours outside
unions of two or three rows rules out all such edges.
-/

namespace WildFour.Factorization.Eleven
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {O : Finset V}

variable (F O) in
def active := (full F O).filter fun x =>
  ∃ y ∈ full F O, x ≠ y ∧ F.colour x y ∉ colours F O 10

theorem active_sub (F : Factorization V C) (O : Finset V) : active F O ⊆ full F O :=
  filter_subset _ _

theorem inactive_edge {x y : V} (hx : x ∈ full F O \ active F O)
    (hy : y ∈ full F O) (ne : x ≠ y) : F.colour x y ∈ colours F O 10 := by
  obtain ⟨h, n⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction fun no => n (mem_filter.mpr ⟨h, y, hy, ne, no⟩)

namespace Dense

variable (d : Dense F O)
include d

private theorem frequent_cross {x y : V} (hx : x ∈ full F O) (hy : y ∈ full F O)
    (ne : x ≠ y) (edge : F.colour x y ∉ colours F O 10) :
    ∃ z ∈ rest F O, F.colour x z ∈ colours F O 10 := by
  by_contra no
  have le : (colours F O 10).card ≤ (((full F O).erase x).erase y).card := by
    apply card_le_card_of_injOn (fun c => F.mate c x) _ (F.colour_mate_inj x).injOn
    intro c hc
    have ho := mem_hit.mp (full_hits hx hc)
    have hf : F.mate c x ∈ full F O :=
      Classical.byContradiction fun e => no ⟨_, mem_sdiff.mpr ⟨ho, e⟩, by rwa [F.mate_colour]⟩
    refine mem_erase.mpr ⟨fun e => edge ?_, mem_erase.mpr ⟨F.ne _ _, hf⟩⟩
    rwa [← e, F.mate_colour]
  rw [d.counts.1, card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hy⟩),
    card_erase_of_mem hx, d.size_full] at le
  omega

/-- The four colours missed by a vertex in the rest meet any full row
in two or four entries. -/
private theorem core_size {z w : V} (hz : z ∈ rest F O) (hw : w ∈ full F O) :
    ((colours F O 6 \ row F O z) ∩ row F O w).card =
      if F.colour w z ∈ colours F O 10 then 4 else 2 := by
  have eq : (colours F O 6 \ row F O z) ∩ row F O w = row F O w \ row F O z := by
    ext c
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨row_sub _ _ _ h.1, h.2⟩, h.1⟩⟩
  rw [eq]
  have h := card_sdiff_add_card_inter (row F O w) (row F O z)
  rw [d.full_card hw, d.across hw hz] at h
  by_cases e : F.colour w z ∈ colours F O 10 <;> simp [e] at h ⊢ <;> omega

private theorem private_colour {x : V} (ha : x ∈ active F O) :
    ∃ c ∈ row F O x, ∀ w ∈ full F O, w ≠ x → c ∉ row F O w := by
  obtain ⟨hx, y, hy, ne, edge⟩ := mem_filter.mp ha
  obtain ⟨z, hz, cross⟩ := d.frequent_cross hx hy ne edge
  let A := colours F O 6 \ row F O z
  have sa : A.card = 4 := by
    unfold A
    rw [card_sdiff_of_subset (row_sub _ _ _), d.threes, d.row_card (rest_sub _ _ hz), d.rest_gap hz]
  have ax : A ⊆ row F O x := by
    have h := d.core_size hz hx
    rw [ite_eq_left cross] at h
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (le_of_eq (sa.trans h.symm)))
  have one : (row F O x \ A).card = 1 := by
    rw [card_sdiff_of_subset ax, d.full_card hx, sa]
  obtain ⟨c, ec⟩ := card_eq_one.mp one
  obtain ⟨cx, ca⟩ := mem_sdiff.mp (show c ∈ row F O x \ A by simp [ec])
  refine ⟨c, cx, ?_⟩
  intro w hw wx cw
  have roweq : row F O x = insert c A := by
    rw [← singleton_union, ← ec, sdiff_union_of_subset ax]
  have h := d.inside hx hw wx.symm
  rw [roweq, insert_inter_of_mem cw, card_insert_of_notMem (fun e => ca (mem_inter.mp e).1)] at h
  have q : (A ∩ row F O w).card = 4 ∨ (A ∩ row F O w).card = 2 := by
    unfold A
    rw [d.core_size hz hw]
    split <;> simp
  split at h <;> omega

private theorem private_bound (A : Finset V) (B : Finset C) (sub : B ⊆ colours F O 6)
    (covered : ∀ c ∈ B, ∃ x ∈ A, x ∈ full F O ∧ c ∈ row F O x) :
    (active F O \ A).card + B.card ≤ 10 := by
  classical
  let f (x : V) := if h : x ∈ active F O then (d.private_colour h).choose else F.colour x x
  have spec {x : V} (hx : x ∈ active F O \ A) :
      f x ∈ row F O x ∧ ∀ w ∈ full F O, w ≠ x → f x ∉ row F O w := by
    unfold f
    rw [dite_eq_left (mem_sdiff.mp hx).1]
    exact (d.private_colour (mem_sdiff.mp hx).1).choose_spec
  have h : (active F O \ A).card ≤ (colours F O 6 \ B).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      refine mem_sdiff.mpr ⟨row_sub _ _ _ (spec hx).1, ?_⟩
      intro mem
      obtain ⟨w, wa, hw, hitw⟩ := covered _ mem
      exact (spec hx).2 w hw (fun e => (mem_sdiff.mp hx).2 (e ▸ wa)) hitw
    · intro x hx y hy eq
      by_contra ne
      exact (spec hy).2 x (active_sub _ _ (mem_sdiff.mp hx).1) ne (eq ▸ (spec hx).1)
  rw [card_sdiff_of_subset sub, d.threes] at h
  have := card_le_card sub
  rw [d.threes] at this
  omega

private theorem first_pair :
    ∃ x ∈ full F O, ∃ y ∈ full F O, x ≠ y ∧ F.colour x y ∈ colours F O 10 := by
  by_contra none
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (rest F O).card by rw [d.size_rest]; decide)
  have le : (full F O).card ≤ (colours F O 10).card := by
    apply card_le_card_of_injOn (F.colour z)
    · intro x hx
      have eq : (colours F O 10).image (fun c => F.mate c x) = rest F O := by
        apply eq_of_subset_of_card_le
        · intro w hw
          obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
          exact mem_sdiff.mpr ⟨mem_hit.mp (full_hits hx hc), fun h =>
            none ⟨x, hx, _, h, (F.ne c x).symm, by rwa [F.mate_colour]⟩⟩
        rw [card_image_of_injective _ (F.colour_mate_inj x), d.counts.1, d.size_rest]
      obtain ⟨c, hc, eqc⟩ := mem_image.mp (show z ∈ (colours F O 10).image
        (fun c => F.mate c x) from eq.symm ▸ hz)
      change F.colour z x ∈ colours F O 10
      rwa [F.symm, ← eqc, F.mate_colour]
    · intro x hx y hy h
      exact F.colour_inj (out_ne hx hz).symm (out_ne hy hz).symm h
  rw [d.size_full, d.counts.1] at le
  omega

private theorem pair_private {x y : V} (hx : x ∈ full F O) (hy : y ∈ full F O)
    (ne : x ≠ y) (edge : F.colour x y ∈ colours F O 10) :
    (active F O \ {x, y}).card ≤ 2 := by
  have h := d.private_bound {x, y} (row F O x ∪ row F O y)
    (union_subset (row_sub _ _ _) (row_sub _ _ _)) (by
      intro c hc
      rcases mem_union.mp hc with m | m
      · exact ⟨x, by simp, hx, m⟩
      · exact ⟨y, by simp, hy, m⟩)
  have u := card_union_add_card_inter (row F O x) (row F O y)
  rw [d.full_card hx, d.full_card hy, d.inside hx hy ne, ite_eq_left edge] at u
  omega

private theorem few_active : (active F O).card ≤ 2 := by
  obtain ⟨x, hx, y, hy, ne, edge⟩ := d.first_pair
  have p := d.pair_private hx hy ne edge
  have sub := card_sdiff_add_card_inter (active F O) {x, y}
  have lim := card_le_card (show active F O ∩ {x, y} ⊆ ({x, y} : Finset V) from inter_subset_right)
  rw [card_pair ne] at lim
  have m : 1 < (full F O \ active F O).card := by
    rw [card_sdiff_of_subset (active_sub _ _), d.size_full]
    omega
  obtain ⟨u, v, hu, hv, uv⟩ := one_lt_card_iff.mp m
  have vu := (mem_sdiff.mp hv).1
  have q := d.pair_private (mem_sdiff.mp hu).1 vu uv (inactive_edge hu vu uv)
  have eq : active F O \ {u, v} = active F O := by
    ext w
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨And.left, fun hw => ⟨hw, by
      rintro (rfl | rfl)
      · exact (mem_sdiff.mp hu).2 hw
      · exact (mem_sdiff.mp hv).2 hw⟩⟩
  rwa [eq] at q

omit d [Fintype C] [DecidableEq C] in
theorem three_points {S : Finset V} (h : 3 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y, z, hy, hz, ne⟩ := one_lt_card_iff.mp (show 1 < (S.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  exact ⟨x, hx, y, (mem_erase.mp hy).2, z, (mem_erase.mp hz).2,
    (mem_erase.mp hy).1.symm, (mem_erase.mp hz).1.symm, ne⟩

private theorem one_active : (active F O).card ≤ 1 := by
  let A := full F O \ active F O
  have sz : 3 ≤ A.card := by
    unfold A
    rw [card_sdiff_of_subset (active_sub _ _), d.size_full]
    have := d.few_active
    omega
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := three_points sz
  have fx := (mem_sdiff.mp hx).1
  have fy := (mem_sdiff.mp hy).1
  have fz := (mem_sdiff.mp hz).1
  have h := d.private_bound A (row F O x ∪ row F O y ∪ row F O z)
    (union_subset (union_subset (row_sub _ _ _) (row_sub _ _ _)) (row_sub _ _ _)) (by
      intro c hc
      simp only [mem_union] at hc
      rcases hc with (m | m) | m
      · exact ⟨x, hx, fx, m⟩
      · exact ⟨y, hy, fy, m⟩
      · exact ⟨z, hz, fz, m⟩)
  have eq : active F O \ A = active F O := by
    ext w
    exact ⟨fun e => (mem_sdiff.mp e).1, fun e => mem_sdiff.mpr ⟨e, fun k => (mem_sdiff.mp k).2 e⟩⟩
  rw [eq] at h
  have u := card_union_add_card_inter (row F O x) (row F O y)
  rw [d.full_card fx, d.full_card fy, d.inside fx fy xy, ite_eq_left (inactive_edge hx fy xy)] at u
  have v := card_union_add_card_inter (row F O x ∪ row F O y) (row F O z)
  rw [d.full_card fz, union_inter_distrib_right] at v
  have cap := card_union_le (row F O x ∩ row F O z) (row F O y ∩ row F O z)
  rw [d.inside fx fz xz, ite_eq_left (inactive_edge hx fz xz), d.inside fy fz yz,
    ite_eq_left (inactive_edge hy fz yz)] at cap
  omega

theorem frequent {x y : V} (hx : x ∈ full F O) (hy : y ∈ full F O) (ne : x ≠ y) :
    F.colour x y ∈ colours F O 10 := by
  by_contra edge
  have a : x ∈ active F O := mem_filter.mpr ⟨hx, y, hy, ne, edge⟩
  have b : y ∈ active F O := mem_filter.mpr ⟨hy, x, hx, ne.symm, by rwa [F.symm]⟩
  exact (Nat.not_lt_of_le d.one_active) (one_lt_card_iff.mpr ⟨x, y, a, b, ne⟩)

theorem full_mate {x : V} (hx : x ∈ full F O) {c : C} :
    F.mate c x ∈ full F O ↔ c ∈ colours F O 10 := by
  have eq : ((full F O).erase x).image (F.colour x) = colours F O 10 := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
      exact d.frequent hx (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm
    rw [card_image_of_injOn (fun _ hu _ hv =>
      F.colour_inj (mem_erase.mp hu).1.symm (mem_erase.mp hv).1.symm),
      card_erase_of_mem hx, d.size_full, d.counts.1]
  constructor
  · intro h
    simpa only [F.mate_colour] using d.frequent hx h (F.ne _ _).symm
  intro hc
  obtain ⟨w, hw, he⟩ := mem_image.mp (eq.symm ▸ hc : c ∈ ((full F O).erase x).image (F.colour x))
  rw [(F.edge _ _ _ (mem_erase.mp hw).1.symm).mp he]
  exact (mem_erase.mp hw).2

theorem rest_mate {y : V} (hy : y ∈ rest F O) {c : C} :
    F.mate c y ∈ full F O ↔ c ∈ row F O y := by
  have inc (x : V) (hx : x ∈ full F O) : F.colour y x ∈ row F O y := by
    have link := (F.edge (F.colour y x) _ _ (out_ne hx hy).symm).mp rfl
    refine mem_inter.mpr ⟨mem_colours.mpr ((d.dichotomy _).resolve_right ?_),
      mem_hit.mpr (by rw [link]; exact full_sub _ _ hx)⟩
    intro high
    have h := (d.full_mate hx).mpr (mem_colours.mpr high)
    rw [F.symm y x, (F.edge _ _ _ (out_ne hx hy)).mp rfl] at h
    exact rest_out hy h
  have eq : (full F O).image (F.colour y) = row F O y := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
      exact inc w hw
    rw [card_image_of_injOn (fun _ hu _ hv =>
      F.colour_inj (out_ne hu hy).symm (out_ne hv hy).symm),
      d.size_full, d.row_card (rest_sub _ _ hy), d.rest_gap hy]
  constructor
  · intro h
    simpa only [F.mate_colour] using inc _ h
  intro hc
  obtain ⟨w, hw, he⟩ := mem_image.mp (eq.symm ▸ hc : c ∈ (full F O).image (F.colour y))
  rw [(F.edge _ _ _ (out_ne hw hy).symm).mp he]
  exact hw

end Dense
end WildFour.Factorization.Eleven
