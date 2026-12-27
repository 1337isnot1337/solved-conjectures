import StarSevenBound
import StarFour
import StarBeyondVertex
import StarShadowTransfer

/-!
# The exact vertex degree range for four-cliques in triples

The rounded formula for blocks of size five persists at degree seven.
The degree conditions are necessary already on five and six vertices.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)} {D : ℕ}

/-- At vertex degree seven, a triple system on 5a+b vertices has
at most 5a + C(b,4) four-cliques when 0 ≤ b < 5. -/
theorem triple_four_seven_bound (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7) :
    (cliques H 2 4).card ≤ rounded (Fintype.card A) 5 4 := by
  simpa using seven_bound_on degree Subset.rfl (V := univ) (fun _ _ => subset_univ _)

/-- At equality the entire clique family is a disjoint union of
complete five-sets and one of the two allowed remainders. -/
theorem triple_four_seven_pattern_iff
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7) :
    (cliques H 2 4).card = rounded (Fintype.card A) 5 4 ↔
      SevenPattern univ (cliques H 2 4) := by
  simpa only [card_univ] using seven_pattern_iff degree Subset.rfl (V := univ)
    (fun _ _ => subset_univ _)

/-- An admissible host is optimal precisely when it contains the triples
of an allowed family. All further edges are subject to the same cap. -/
theorem triple_four_seven_iff (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7) :
    (cliques H 2 4).card = rounded (Fintype.card A) 5 4 ↔
      ∃ E, SevenPattern univ E ∧ E.biUnion (powersetCard 3) ⊆ H := by
  constructor
  · intro eq
    exact ⟨_, (triple_four_seven_pattern_iff degree).mp eq,
      (subset_cliques_iff_shadow (cliques_uniform H 2 4)).mp Subset.rfl⟩
  rintro ⟨E, pat, inside⟩
  obtain ⟨u, _, count⟩ := pat.data
  rw [card_univ] at count
  have sub : E ⊆ cliques H 2 4 := (subset_cliques_iff_shadow u).mpr inside
  exact le_antisymm (triple_four_seven_bound degree) (count.symm.trans_le (card_le_card sub))

/-- The degree-six construction still attains the upper bound at seven. -/
theorem triple_four_degree_isGreatest (A : Type*) [DecidableEq A] [Fintype A]
    (lo : 6 ≤ D) (hi : D ≤ 7) :
    IsGreatest (vertexCliqueCounts A 2 4 D) (rounded (Fintype.card A) 5 4) := by
  constructor
  · obtain ⟨H, u, degree, count⟩ := (triple_four_isGreatest A).1
    exact ⟨H, u, fun P hp => (degree P hp).trans lo, count⟩
  rintro m ⟨H, _, degree, rfl⟩
  exact triple_four_seven_bound (fun P hp => (degree P hp).trans hi)

/-- The rounded count holds for every order precisely at caps six and seven. -/
theorem triple_four_degree_range :
    (∀ n : ℕ, IsGreatest (vertexCliqueCounts (Fin n) 2 4 D) (rounded n 5 4)) ↔
      6 ≤ D ∧ D ≤ 7 := by
  constructor
  · intro all
    constructor
    · obtain ⟨H, _, degree, count⟩ := (all 5).1
      exact full_block_base (j := 2) (r := 4) (k := 5) (by decide) (by decide)
        (Fintype.card_fin 5) degree count
    by_contra! large
    obtain ⟨H, u, degree, more⟩ := extra_clique_witness (j := 2) (r := 4) (k := 5)
      (Fintype.card_fin 6) (by decide) (by decide) (by decide)
    have small : (cliques H 2 4).card ≤ rounded 6 5 4 :=
      (all 6).2 ⟨H, u, fun P hp => (degree P hp).trans large, rfl⟩
    exact more.not_ge small
  rintro ⟨lo, hi⟩ n
  simpa using triple_four_degree_isGreatest (Fin n) lo hi

end Stars
