import StarEqualLightPattern
import StarEqualGroup
import StarEqualGlue
import StarEleven

/-!
# All extremal four-clique families at vertex degree eleven

After removing disjoint complete six-sets the remainder has order less
than six or exactly ten. In the latter case it consists of a matched
family on two intersecting five-sets or a family with two disjoint
centres and two partitions of the four middle points.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A}

namespace Eleven

/-- Three possible forms after the complete blocks have been removed. -/
def Remainder (V : Finset A) (E : Finset (Finset A)) : Prop :=
  (V.card < 6 ∧ E = powersetCard 4 V) ∨
    V.card = 10 ∧
      ((∃ L R M, Group (E.biUnion (powersetCard 3)) V L R ∧ Matched V L R M ∧
        E = groupFamily V L R M) ∨
      ∃ L R W M N P Q P' Q', Paired V L R W M N P Q P' Q' ∧
        E = sideFamily L W M P Q ∪ sideFamily R W N P' Q')

/-- The family is the union of the complete blocks and a remainder
on exactly the points outside them. -/
def Pattern (V : Finset A) (E : Finset (Finset A)) : Prop :=
  ∃ (B : Finset (Finset A)) (W : Finset A) (F : Finset (Finset A)),
    (∀ C ∈ B, C ⊆ V ∧ C.card = 6) ∧
    (B : Set (Finset A)).Pairwise Disjoint ∧
    W = V \ B.biUnion id ∧ E = B.biUnion (powersetCard 4) ∪ F ∧ Remainder W F

theorem Remainder.data (p : Remainder V E) :
    Uniform E 4 ∧ (∀ T ∈ E, T ⊆ V) ∧ E.card = rounded V.card 6 4 := by
  rcases p with ⟨small, rfl⟩ | ⟨ten, h⟩
  · refine ⟨fun _ ht => (mem_powersetCard.mp ht).2, fun _ ht => (mem_powersetCard.mp ht).1, ?_⟩
    simp only [card_powersetCard, rounded, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small,
      Nat.zero_mul, zero_add]
  rw [ten, show rounded 10 6 4 = 16 by decide]
  rcases h with ⟨L, R, M, g, m, rfl⟩ | ⟨L, R, W, M, N, P, Q, P', Q', a, rfl⟩
  · have d := groupFamily_data g ten m
    exact ⟨d.1, d.2, groupFamily_card g ten m⟩
  exact a.data

theorem Pattern.uniform (p : Pattern V E) : Uniform E 4 := by
  obtain ⟨_, _, _, _, _, _, rfl, rest⟩ := p
  intro T ht
  rcases mem_union.mp ht with h | h
  · obtain ⟨_, _, u⟩ := mem_biUnion.mp h
    exact (mem_powersetCard.mp u).2
  exact rest.data.1 T h

theorem Pattern.count (p : Pattern V E) : E.card = rounded V.card 6 4 := by
  obtain ⟨_, _, _, blocks, apart, left, rfl, rest⟩ := p
  obtain ⟨u, sub, eq⟩ := rest.data
  exact glue_count blocks apart left u sub eq

variable [Fintype A]

theorem remainder_of_equal (s : Setup E H V) (eq : E.card = rounded V.card 6 4)
    (no : ∀ C ⊆ V, C.card = 6 → ¬ powersetCard 3 C ⊆ H)
    (loss : ∀ C ⊆ V, C.card = 6 → 15 ≤ (E.filter fun T => ¬ Disjoint T C).card) :
    Remainder V E := by
  by_cases small : V.card < 6
  · exact Or.inl ⟨small, small_remainder s small eq⟩
  right
  by_cases light : ∀ x ∈ V, linkDegree E {x} ≤ 7
  · have high (x) (_hx : x ∈ V) (many : 7 ≤ linkDegree E {x}) :=
      (equal_classify s no loss many).1
    obtain ⟨ten, count, _⟩ := light_equality s (by omega) eq light high
    exact ⟨ten, Or.inr (light_pattern s ten count light high)⟩
  push Not at light
  obtain ⟨x, _, many⟩ := light
  have all (y) (big : 8 ≤ linkDegree E {y}) :=
    (equal_classify (x := y) s no loss (by omega)).2 big
  have cap (y) (_hy : y ∈ V) : linkDegree E {y} ≤ 8 := by
    by_cases big : 8 ≤ linkDegree E {y}
    · exact (all y big).1.le
    omega
  obtain ⟨_, L, R, g⟩ := all x many
  obtain ⟨ten, M, m, found⟩ := group_equality s g cap eq
  exact ⟨ten, Or.inl ⟨L, R, M, s.shadow ▸ g, m, found⟩⟩

/-- Equality is equivalent to the structural description, even if the
family was initially only a subfamily of the cliques of its shadow. -/
theorem Setup.equality (s : Setup E H V) :
    E.card = rounded V.card 6 4 ↔ Pattern V E := by
  refine ⟨fun eq => ?_, Pattern.count⟩
  obtain ⟨B, W, F, _, blocks, apart, left, cover, u, rest, no, loss⟩ := peel_equality s eq
  exact ⟨B, W, F, blocks, apart, left, cover, remainder_of_equal u rest no loss⟩

end Eleven

variable [Fintype A]

/-- All optimizers at vertex degree eleven, classified by their four-cliques. -/
theorem triple_eleven_equality (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = rounded (Fintype.card A) 6 4 ↔
      Eleven.Pattern univ (cliques H 2 4) := by
  simpa only [card_univ] using (Eleven.trim (V := univ) degree
    Subset.rfl (fun _ _ => subset_univ _)).equality

/-- It suffices that the host contain the triples of a prescribed pattern.
Additional triples are allowed whenever the degree bound is retained. -/
theorem triple_eleven_contains (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = rounded (Fintype.card A) 6 4 ↔
      ∃ F, Eleven.Pattern univ F ∧ F.biUnion (powersetCard 3) ⊆ H := by
  constructor
  · intro eq
    refine ⟨_, (triple_eleven_equality degree).mp eq, ?_⟩
    exact biUnion_subset_iff_forall_subset.mpr fun T ht => (mem_filter.mp ht).2
  rintro ⟨F, p, sub⟩
  have inc : F ⊆ cliques H 2 4 := by
    intro T ht
    have four := p.uniform T ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, four⟩,
      (subset_biUnion_of_mem (powersetCard 3) ht).trans sub⟩
  have le := card_le_card inc
  rw [p.count, card_univ] at le
  exact le_antisymm (triple_cap_eleven_bound degree) le

end Stars
