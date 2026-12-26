import WildThreeStars

/-!
# Exterior incidences of the doubled and missing colours

The matching in a fixed colour pairs the uncovered base vertices with
the exterior stars carrying that colour. Summing first by colour gives
the total numbers of doubled-colour spokes and missing-colour spokes.
-/

namespace WildThree.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

theorem cross [Fintype V] (U : Finset V) (c : C) :
    #(Uᶜ.filter fun x => F.mate c x ∈ U) + (F.ends U c).card = U.card := by
  have h : #(Uᶜ.filter fun x => F.mate c x ∈ U) = #(U.filter fun x => F.mate c x ∉ U) := by
    refine card_bij (fun x _ => F.mate c x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hm⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm, by rw [F.invol]; exact mem_compl.mp hx⟩
    · exact fun _ _ _ _ e => F.mate_inj c e
    intro y hy
    obtain ⟨hy, hm⟩ := mem_filter.mp hy
    exact ⟨F.mate c y, mem_filter.mpr ⟨mem_compl.mpr hm, by rwa [F.invol]⟩, F.invol c y⟩
  rw [h, add_comm]
  exact card_filter_add_card_filter_not _

variable {x y : V} {U : Finset V} {n : ℕ}

theorem spoke_inj (E : Finset V) (hx : x ∉ U) : Function.Injective (F.star E U x).spoke := by
  intro i j he
  exact Subtype.ext (F.colour_inj (x := x) (fun h => hx (h.symm ▸ i.2)) (fun h => hx (h.symm ▸ j.2)) he)

theorem spoke_free (E : Finset V) (hx : x ∉ U) (i : U) :
    i.val ∉ F.ends U ((F.star E U x).spoke i) := by
  have hm : F.mate (F.colour x i) i = x :=
    (F.edge _ i x (fun h => hx (h ▸ i.2))).mp (F.symm i x)
  exact fun h => hx (hm ▸ (mem_filter.mp h).2)

theorem spoke_distinct (E : Finset V) (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) (i : U) :
    (F.star E U x).spoke i ≠ (F.star E U y).spoke i := by
  intro h
  apply hne
  exact F.colour_inj (x := i) (fun e => hx (e ▸ i.2)) (fun e => hy (e ▸ i.2))
    ((F.symm i x).trans (h.trans (F.symm y i)))

variable [DecidableEq C]

theorem mem_used (E : Finset V) (hx : x ∉ U) (c : C) :
    c ∈ (F.star E U x).used ↔ F.mate c x ∈ U := by
  constructor
  · intro h
    obtain ⟨i, _, he⟩ := mem_image.mp h
    have hm := (F.edge c x i (fun e => hx (e.symm ▸ i.2))).mp he
    exact hm.symm ▸ i.2
  · intro h
    exact mem_image.mpr ⟨⟨F.mate c x, h⟩, mem_univ _, F.mate_colour c x⟩

theorem join_free (E : Finset V) (hx : x ∉ U) (hy : y ∉ U) (hne : x ≠ y) :
    F.colour x y ∉ (F.star E U x).used := by
  rw [F.mem_used E hx, (F.edge _ _ _ hne).mp rfl]
  exact hy

variable [Fintype V] [Fintype C]

omit [Fintype C] in
private theorem count_colour (E : Finset V) (U : Finset V) (c : C) :
    #(Uᶜ.filter fun x => c ∈ (F.star E U x).used) + (F.ends U c).card = U.card := by
  have h := filter_congr (s := Uᶜ) (fun x hx => F.mem_used E (mem_compl.mp hx) c)
  rw [h, F.cross]

/-- Each doubled colour leaves four fewer vertices to cover. -/
theorem sum_hits_all (E U : Finset V) :
    ∑ x ∈ Uᶜ, F.hits (F.star E U x) = (F.doubles U).card * (U.card - 4) := by
  unfold hits
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_const_nat fun c hc => ?_
  rw [← card_filter]
  have h := F.count_colour E U c
  rw [(mem_filter.mp hc).2] at h
  omega

/-- Each doubled colour leaves exactly three of the seven vertices uncovered. -/
theorem sum_hits (E : Finset V) (hU : U.card = 7) :
    ∑ x ∈ Uᶜ, F.hits (F.star E U x) = (F.doubles U).card * 3 := by
  rw [F.sum_hits_all, hU]

/-- Every missing colour occurs in one star per base vertex. -/
theorem sum_carries (E : Finset V) (U : Finset V) :
    ∑ x ∈ Uᶜ, F.carries (F.star E U x) = (F.missing U).card * U.card := by
  unfold carries
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_const_nat fun c hc => ?_
  rw [← card_filter]
  have h := F.count_colour E U c
  rwa [(mem_filter.mp hc).2, add_zero] at h

omit [Fintype C] [DecidableEq C] in
/-- The total of the exceptional flags counts the exceptions outside the base. -/
theorem flag_total (E U : Finset V) :
    ∑ x ∈ Uᶜ, (F.star E U x).e = (E \ U).card := by
  have hw : Uᶜ.filter (fun x => x ∈ E) = E \ U := by
    ext x
    simp [and_comm]
  rw [← hw, card_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ E <;> simp [Star.e, star, h]

end WildThree.Factorization
