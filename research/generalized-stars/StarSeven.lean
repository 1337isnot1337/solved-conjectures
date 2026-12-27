import StarSevenBound
import StarFour
import StarBeyondVertex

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
