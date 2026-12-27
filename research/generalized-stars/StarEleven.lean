import StarElevenBound
import StarBeyondVertex

/-!
# The exact degree range for four-cliques on blocks of size six

The degree-ten construction also attains the degree-eleven bound.
Conversely, testing orders six and seven forces these two caps, as in
the degree-range argument for five-vertex blocks in StarSeven.
-/

namespace Stars
open Finset

variable {D : ℕ}

/-- At either cap, the maximum on n = 6a + b vertices with 0 ≤ b < 6
is 15a + C(b,4). The degree-ten construction works on any finite type. -/
theorem triple_six_degree_isGreatest (A : Type*) [DecidableEq A] [Fintype A]
    (lo : 10 ≤ D) (hi : D ≤ 11) :
    IsGreatest (vertexCliqueCounts A 2 4 D) (rounded (Fintype.card A) 6 4) := by
  constructor
  · obtain ⟨H, u, degree, count⟩ := (triple_ten_isGreatest A).1
    exact ⟨H, u, fun P hp => (degree P hp).trans lo, count⟩
  rintro _ ⟨H, _, degree, rfl⟩
  exact triple_cap_eleven_bound (fun P hp => (degree P hp).trans hi)

/-- The six-vertex block formula holds at every order exactly at
maximum vertex degree caps ten and eleven. -/
theorem triple_six_degree_range :
    (∀ n : ℕ, IsGreatest (vertexCliqueCounts (Fin n) 2 4 D) (rounded n 6 4)) ↔
      10 ≤ D ∧ D ≤ 11 := by
  constructor
  · intro all
    constructor
    · obtain ⟨H, _, degree, count⟩ := (all 6).1
      exact full_block_base (j := 2) (r := 4) (k := 6) (by decide) (by decide)
        (Fintype.card_fin 6) degree count
    by_contra! large
    obtain ⟨H, u, degree, more⟩ := extra_clique_witness (j := 2) (r := 4) (k := 6)
      (Fintype.card_fin 7) (by decide) (by decide) (by decide)
    have bound : (cliques H 2 4).card ≤ rounded 7 6 4 :=
      (all 7).2 ⟨H, u, fun P hp => (degree P hp).trans large, rfl⟩
    exact more.not_ge bound
  rintro ⟨lo, hi⟩ n
  simpa using triple_six_degree_isGreatest (Fin n) lo hi

end Stars
