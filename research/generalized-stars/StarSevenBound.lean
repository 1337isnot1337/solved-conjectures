import StarSevenBlock
import StarSevenCubic
import StarSevenNine
import StarSevenPattern

/-!
# The rounded bound for triples of vertex degree at most seven

Remove closed five-sets while a vertex belongs to at least four
four-cliques. The group and incidence bounds force the exceptional
nine-point family if at least five vertices remain at equality.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {H E : Finset (Finset A)} {V : Finset A}

/-- With every clique degree at most three, equality on at least
five vertices forces the exceptional nine-point family. -/
theorem seven_light_bound (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V)
    (large : 5 ≤ V.card) (light : ∀ x : A, linkDegree E {x} ≤ 3) :
    E.card ≤ rounded V.card 5 4 ∧ (E.card = rounded V.card 5 4 → SevenNine V E) := by
  have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
  have apart := seven_groups_disjoint (V := V) degree sub light
  obtain ⟨families, pts, cores⟩ := seven_grouping u apart
  obtain ⟨bound, tight⟩ := seven_arithmetic large (seven_incidence u onV light) families pts
  refine ⟨bound, fun eq => ?_⟩
  obtain ⟨sv, se, sh, sg⟩ := tight eq
  exact seven_nine u onV apart sv se sg (cores (by omega))

/-- The rounded upper bound on a prescribed ground set, including
the structure forced at equality. -/
private theorem seven_on (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) :
    E.card ≤ rounded V.card 5 4 ∧ (E.card = rounded V.card 5 4 → SevenPattern V E) := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
    by_cases small : V.card < 5
    · have inc : E ⊆ V.powersetCard 4 :=
        fun F h => mem_powersetCard.mpr ⟨onV F h, u F h⟩
      have shape : SevenPattern V (V.powersetCard 4) := .small small
      have count := shape.data.2.2
      refine ⟨(card_le_card inc).trans_eq count, fun eq => ?_⟩
      rwa [eq_of_subset_of_card_le inc (by omega)]
    by_cases light : ∀ x : A, linkDegree E {x} ≤ 3
    · obtain ⟨bound, special⟩ := seven_light_bound degree sub onV (by omega) light
      exact ⟨bound, fun eq => .nine (special eq)⟩
    obtain ⟨x, high⟩ := not_forall.mp light
    obtain ⟨X, inc, five, closed⟩ := seven_block degree sub onV (x := x) (by omega)
    let R := E.filter (fun T => Disjoint T X)
    have less : R ⊆ E := filter_subset _ _
    have inside (T) (ht : T ∈ R) : T ⊆ V \ X :=
      subset_sdiff.mpr ⟨onV T (less ht), (mem_filter.mp ht).2⟩
    have strict : V \ X ⊂ V := by
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (inc hy))).2 hy⟩
    obtain ⟨rem, classify⟩ := ih _ strict (less.trans sub) inside
    have take : E.filter (fun T => ¬ Disjoint T X) ⊆ X.powersetCard 4 := by
      intro T ht
      obtain ⟨t, hit⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨closed T (sub t) hit, u _ t⟩
    have bound := card_le_card take
    rw [card_powersetCard] at bound
    have step := rounded_step (n := (V \ X).card) (r := 4) (k := 5) five.le
      (by decide) (by decide)
    rw [card_sdiff_add_card_eq_card inc] at step
    have parts := card_filter_add_card_filter_not (s := E) (fun T => Disjoint T X)
    change R.card + _ = _ at parts
    refine ⟨by omega, fun eq => ?_⟩
    have full := eq_of_subset_of_card_le take (by rw [card_powersetCard]; omega)
    have cover : X.powersetCard 4 ∪ R = E := by
      rw [← full]
      ext F
      simp only [mem_union, mem_filter, R]
      tauto
    have pattern := SevenPattern.add five disjoint_sdiff (classify (by omega))
    rwa [union_sdiff_of_subset inc, cover] at pattern

/-- Any subfamily of the four-cliques on a prescribed set admits
the same bound in terms of that set's order. -/
theorem seven_bound_on (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) :
    E.card ≤ rounded V.card 5 4 :=
  (seven_on degree sub onV).1

/-- Among subfamilies of host cliques, equality holds exactly for the
two possible remainders with disjoint complete five-sets added. -/
theorem seven_pattern_iff (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) :
    E.card = rounded V.card 5 4 ↔ SevenPattern V E :=
  ⟨(seven_on degree sub onV).2, fun shape => shape.data.2.2⟩

end Stars
