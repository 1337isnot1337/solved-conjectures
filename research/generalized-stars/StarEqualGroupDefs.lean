import StarElevenGroup

/-!
# The ten-point family in the degree-eleven equality case

Starting with two complete five-sets meeting in a triple, use all three
outsiders with each point on the rim. Two additional four-sets pair up
the rim points, with any two outsiders assigned to each pair.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A]

/-- Two four-sets whose intersections with the rim form a perfect matching.
The two pairs of outsiders may coincide. -/
structure Matched (V L R : Finset A) (M : Finset (Finset A)) : Prop where
  size : M.card = 2
  member : ∀ F ∈ M, F.card = 4 ∧ F ⊆ V ∧ Disjoint F (L ∩ R) ∧ (F ∩ rim L R).card = 2
  degree : ∀ x ∈ rim L R, linkDegree M {x} = 1

/-- The four-sets inside the two sides, the four with one rim point,
and the two with matched pairs of rim points. -/
def groupFamily (V L R : Finset A) (M : Finset (Finset A)) :=
  powersetCard 4 L ∪ powersetCard 4 R ∪
    (rim L R).image (fun x => insert x (V \ (L ∪ R))) ∪ M

variable {H M : Finset (Finset A)} {V L R F : Finset A}

theorem Group.seven (g : Group H V L R) : (L ∪ R).card = 7 := by
  have h := card_union_add_card_inter L R
  rw [g.three, g.fiveL, g.fiveR] at h
  omega

theorem Group.four (g : Group H V L R) : (rim L R).card = 4 := by
  rw [rim, card_sdiff_of_subset (inter_subset_left.trans subset_union_left), g.seven, g.three]

theorem Group.outsideSize (g : Group H V L R) : (V \ (L ∪ R)).card = V.card - 7 := by
  rw [card_sdiff_of_subset (union_subset g.left g.right), g.seven]

theorem Group.ten (g : Group H V L R) :
    (powersetCard 4 L ∪ powersetCard 4 R).card = 10 := by
  rw [card_union, ← powersetCard_inter, card_powersetCard, card_powersetCard,
      card_powersetCard, g.fiveL, g.fiveR, g.three]
  decide

theorem rim_outside_disjoint (V L R : Finset A) :
    Disjoint (rim L R) (V \ (L ∪ R)) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1

theorem single_rim {W Z : Finset A} (dis : Disjoint W Z) {x : A} (hx : x ∈ W) :
    insert x Z ∩ W = {x} := by
  rw [insert_inter_of_mem hx, disjoint_iff_inter_eq_empty.mp dis.symm, insert_empty_eq]

private theorem meets_centre (g : Group H V L R)
    (h : F ∈ powersetCard 4 L ∪ powersetCard 4 R) : ¬ Disjoint F (L ∩ R) := by
  intro dis
  have fail {B : Finset A} (five : B.card = 5) (sub : L ∩ R ⊆ B)
      (mem : F ∈ powersetCard 4 B) : False := by
    obtain ⟨inc, four⟩ := mem_powersetCard.mp mem
    have bound := card_le_card (subset_sdiff.mpr ⟨inc, dis⟩ : F ⊆ B \ (L ∩ R))
    rw [card_sdiff_of_subset sub, four, five, g.three] at bound
    omega
  exact (mem_union.mp h).elim (fail g.fiveL inter_subset_left)
    (fail g.fiveR inter_subset_right)

/-- The family has sixteen members, regardless of the two outsider pairs. -/
theorem groupFamily_card (g : Group H V L R) (_ten : V.card = 10)
    (m : Matched V L R M) : (groupFamily V L R M).card = 16 := by
  let W := rim L R
  let Z := V \ (L ∪ R)
  let J := W.image (fun x => insert x Z)
  have dis : Disjoint W Z := rim_outside_disjoint V L R
  have inj : Set.InjOn (fun x => insert x Z) (↑W : Set A) := by
    intro x hx y hy eq
    have h : insert x Z ∩ W = insert y Z ∩ W := by rw [show insert x Z = insert y Z from eq]
    rw [single_rim dis hx, single_rim dis hy] at h
    exact singleton_inj.mp h
  have count : J.card = 4 := (card_image_of_injOn inj).trans g.four
  have jm : Disjoint J M := by
    refine disjoint_left.mpr ?_
    intro F hF f
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hF
    have two : (insert x Z ∩ W).card = 2 := (m.member _ f).2.2.2
    rw [single_rim dis hx, card_singleton] at two
    omega
  have avoid : Disjoint (powersetCard 4 L ∪ powersetCard 4 R) (J ∪ M) := by
    refine disjoint_left.mpr ?_
    intro F hF f
    apply meets_centre g hF
    rcases mem_union.mp f with j | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp j
      refine disjoint_left.mpr ?_
      intro y hy hit
      rcases mem_insert.mp hy with rfl | out
      · exact (mem_sdiff.mp hx).2 hit
      exact (mem_sdiff.mp out).2 (mem_union_left _ (mem_inter.mp hit).1)
    exact (m.member F h).2.2.1
  unfold groupFamily
  rw [union_assoc, card_union_of_disjoint avoid, card_union_of_disjoint jm, g.ten,
    count, m.size]

/-- All members of the prescribed family are four-subsets of the ten points. -/
theorem groupFamily_data (g : Group H V L R) (ten : V.card = 10) (m : Matched V L R M) :
    Uniform (groupFamily V L R M) 4 ∧ ∀ F ∈ groupFamily V L R M, F ⊆ V := by
  have sub : groupFamily V L R M ⊆ powersetCard 4 V := by
    intro F h
    rcases mem_union.mp h with part | right
    · rcases mem_union.mp part with sides | single
      · exact (mem_union.mp sides).elim (fun h => powersetCard_mono g.left h)
          (fun h => powersetCard_mono g.right h)
      obtain ⟨x, hx, rfl⟩ := mem_image.mp single
      have out := disjoint_left.mp (rim_outside_disjoint V L R) hx
      exact mem_powersetCard.mpr ⟨insert_subset
        (union_subset g.left g.right (mem_sdiff.mp hx).1) sdiff_subset,
        by rw [card_insert_of_notMem out, g.outsideSize, ten]⟩
    exact mem_powersetCard.mpr ⟨(m.member _ right).2.1, (m.member _ right).1⟩
  exact ⟨fun _ h => (mem_powersetCard.mp (sub h)).2, fun _ h => (mem_powersetCard.mp (sub h)).1⟩

end Stars.Eleven
