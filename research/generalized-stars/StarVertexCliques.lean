import StarVertexBlocks
import StarRoundedCliques

/-!
# Exact clique maxima under a vertex degree cap

Take the host shadow of a rounded partition to attain the bound on every
finite vertex set. For graphs this recovers the Gan–Loh–Sudakov bound.
Chase completed its proof. The upper bound here follows the later argument
of Chao and Dong (https://arxiv.org/pdf/2201.05181v2).
For higher uniformities we impose the support criterion of StarHostRank.
-/

namespace Stars
open Finset

variable (A : Type*) [DecidableEq A] [Fintype A] {j r t D : ℕ}

/-- For n = a(t+1)+b with b < t+1, the maximum is a C(t+1,r) + C(b,r).
The same construction works for every allowed cap at least C(t,j). -/
theorem vertex_cliques_isGreatest (low : 1 ≤ j) (high : j+1 ≤ r)
    (gap : 3 ≤ r) (fit : r ≤ t+1) (base : t.choose j ≤ D)
    (range : (j = 1 ∧ D = t) ∨ HostRankRoom (r-1) j t D) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H j r).card = m}
      (rounded (Fintype.card A) (t+1) r) := by
  constructor
  · obtain ⟨B, d⟩ := exists_vertex_blocks (univ : Finset A) gap fit
    have allowed : j = 1 ∨ HostRankGap (r-1) j t := by
      rcases range with h | h
      · exact Or.inl h.1
      right
      exact lt_of_le_of_lt (Nat.add_le_add_right base _) h
    obtain ⟨u, deg, count⟩ := d.attain_cliques (j := j) gap (by omega) (by omega) high
      (by simpa using allowed)
    refine ⟨B.biUnion (powersetCard (j+1)), u, ?_, by simpa using count⟩
    intro P hp
    exact (show linkDegree _ P ≤ t.choose j by simpa using deg P hp).trans base
  rintro m ⟨H, _, degree, rfl⟩
  rcases range with ⟨rfl, rfl⟩ | room
  · have bound := (cliques_short degree r).rounded_bound (i := 0) (cliques_uniform H 1 r) gap
    simpa using bound
  exact cliques_vertex_rounded_of_room degree low high gap fit room

/-- Triple systems with vertex degree cap 28 through 31 all have the
same maximum number of 8-cliques. Use blocks of size nine, with one
additional block of eight when the remainder is eight. -/
theorem triple_eight_isGreatest (lo : 28 ≤ D) (hi : D ≤ 31) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H 3 ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H 2 8).card = m}
      (rounded (Fintype.card A) 9 8) := by
  refine vertex_cliques_isGreatest A (j := 2) (t := 8) (r := 8)
    (by decide) (by decide) (by decide) (by decide) lo (Or.inr ?_)
  exact lt_of_le_of_lt (Nat.add_le_add_right hi _) (show HostRankRoom 7 2 8 31 by
    unfold HostRankRoom
    decide)

end Stars
