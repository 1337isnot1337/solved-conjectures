import StarElevenBound

/-!
# Equality after removing complete six-sets

At degree eleven, a complete six-set leaves one spare triple at each
of its points. Every crossing four-set would need at least two such
triples at one point. The deletion bound for arbitrary subfamilies
then forces all fifteen internal four-sets and equality on the remainder.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)}
    {V C : Finset A}

/-- At equality, deleting any six points costs at least fifteen members.
When the cost is fifteen, the remaining family again attains the bound. -/
private theorem equality_delete (s : Setup E H V) (eq : E.card = rounded V.card 6 4)
    (sub : C ⊆ V) (six : C.card = 6) :
    let D := E.filter fun T => Disjoint T C
    let loss := (E.filter fun T => ¬ Disjoint T C).card
    Setup D (D.biUnion (powersetCard 3)) (V \ C) ∧
      15 ≤ loss ∧ (loss ≤ 15 → D.card = rounded (V \ C).card 6 4) := by
  intro D loss
  have less : D ⊆ E := filter_subset _ _
  have inside (T) (ht : T ∈ D) : T ⊆ V \ C :=
    subset_sdiff.mpr ⟨s.inside T (less ht), (mem_filter.mp ht).2⟩
  have keep := trim s.degree (less.trans s.sub) inside
  have bound := delete_bound keep stopped_bound
  have drop := rounded_step (n := (V \ C).card) (r := 4) (k := 6) six.le
    (by decide) (by decide)
  rw [card_sdiff_add_card_eq_card sub, six, show Nat.choose 6 4 = 15 by decide] at drop
  have parts : D.card + loss = E.card :=
    card_filter_add_card_filter_not (s := E) (fun T => Disjoint T C)
  exact ⟨keep, by omega, by omega⟩

/-- Every six-set of an extremal family meets at least fifteen members. -/
theorem equality_loss (s : Setup E H V) (eq : E.card = rounded V.card 6 4)
    (sub : C ⊆ V) (six : C.card = 6) :
    15 ≤ (E.filter fun T => ¬ Disjoint T C).card :=
  (equality_delete s eq sub six).2.1

/-- A four-set meeting a complete six-set must lie entirely inside it. -/
private theorem closed_six (s : Setup E H V) (six : C.card = 6)
    (full : powersetCard 3 C ⊆ H) {T : Finset A}
    (mem : T ∈ E) (meet : ¬ Disjoint T C) : T ⊆ C := by
  obtain ⟨x, xt, xc⟩ := not_disjoint_iff.mp meet
  have sub : through x C ∪ through x T ⊆ H.filter ({x} ⊆ ·) :=
    union_subset (filter_subset_filter _ full)
      (filter_subset_filter _ (mem_filter.mp (s.sub mem)).2)
  have cap := (card_le_card sub).trans (s.cap x)
  have overlap : through x C ∩ through x T = through x (C ∩ T) := by
    ext P
    simp only [through, powersetCard_inter, mem_filter, mem_inter]
    tauto
  have count := card_union_add_card_inter (through x C) (through x T)
  rw [overlap, through_count (mem_inter.mpr ⟨xc, xt⟩), through_count xc, through_count xt,
    six, s.uniform T mem, show Nat.choose (6-1) 2 = 10 by decide,
    show Nat.choose (4-1) 2 = 3 by decide] at count
  by_contra outside
  have lt : (C ∩ T).card < T.card :=
    card_lt_card ⟨inter_subset_right, fun h => outside (h.trans inter_subset_left)⟩
  rw [s.uniform T mem] at lt
  have : ((C ∩ T).card - 1).choose 2 ≤ 1 :=
    Nat.choose_le_choose 2 (show (C ∩ T).card - 1 ≤ 2 by omega)
  omega

/-- Split off disjoint complete six-sets until none remains in the
shadow of the residual family. The residual family is still extremal. -/
theorem peel_equality (s : Setup E H V) (eq : E.card = rounded V.card 6 4) :
    ∃ (B : Finset (Finset A)) (W : Finset A) (F K : Finset (Finset A)),
      (∀ C ∈ B, C ⊆ V ∧ C.card = 6) ∧
      (B : Set (Finset A)).Pairwise Disjoint ∧
      W = V \ B.biUnion id ∧
      E = B.biUnion (powersetCard 4) ∪ F ∧
      Setup F K W ∧ F.card = rounded W.card 6 4 ∧
      (∀ C ⊆ W, C.card = 6 → ¬ powersetCard 3 C ⊆ K) ∧
      (∀ C ⊆ W, C.card = 6 → 15 ≤ (F.filter fun T => ¬ Disjoint T C).card) := by
  induction V using Finset.strongInductionOn generalizing E H with
  | _ V ih =>
    by_cases stop : ∀ C ⊆ V, C.card = 6 → ¬ powersetCard 3 C ⊆ H
    · exact ⟨∅, V, E, H, by simp, by simp, by simp, by simp, s, eq, stop,
        fun _ sub six => equality_loss s eq sub six⟩
    push Not at stop
    obtain ⟨C, sub, six, full⟩ := stop
    let D := E.filter fun T => Disjoint T C
    obtain ⟨keep, many, same⟩ := equality_delete s eq sub six
    have hit : (E.filter fun T => ¬ Disjoint T C) = powersetCard 4 C := by
      apply eq_of_subset_of_card_le
      · intro T ht
        obtain ⟨mem, meet⟩ := mem_filter.mp ht
        exact mem_powersetCard.mpr ⟨closed_six s six full mem meet, s.uniform T mem⟩
      rw [card_powersetCard, six]
      exact many
    have split : E = powersetCard 4 C ∪ D := by
      rw [← hit, union_comm]
      exact (filter_union_filter_not_eq (fun T => Disjoint T C) E).symm
    have next : D.card = rounded (V \ C).card 6 4 := by
      apply same
      rw [hit, card_powersetCard, six]
      decide
    have strict : V \ C ⊂ V := by
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by omega)
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (sub hx))).2 hx⟩
    obtain ⟨B, W, F, K, blocks, apart, left, rest, done⟩ := ih _ strict keep next
    refine ⟨insert C B, W, F, K, ?_, ?_, ?_, ?_, done⟩
    · intro X hx
      rcases mem_insert.mp hx with rfl | h
      · exact ⟨sub, six⟩
      exact ⟨(blocks X h).1.trans sdiff_subset, (blocks X h).2⟩
    · rw [coe_insert]
      exact apart.insert_of_symm fun X hx _ => disjoint_sdiff.mono_right (blocks X hx).1
    · rw [left, biUnion_insert]
      ext x
      simp only [id_eq, mem_sdiff, mem_union]
      tauto
    · rw [split, biUnion_insert, union_assoc]
      exact congrArg (powersetCard 4 C ∪ ·) rest

end Stars.Eleven
