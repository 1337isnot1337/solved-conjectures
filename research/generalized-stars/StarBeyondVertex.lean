import StarBeyond
import StarBeyondUpper
import StarBeyondWidth

/-!
# Exact vertex degree intervals for the rounded maximum

The lower endpoint is forced on k vertices, where every r-set must be
a clique. A complete k-set and one more clique on k+1 vertices force
the strict upper endpoint. Between the two, the component bound gives
the maximum and forces the rounded block structure in every equality case.
-/

namespace Stars
open Finset

/-- Possible numbers of r-cliques in (j+1)-uniform hosts of maximum
vertex degree at most D. -/
def vertexCliqueCounts (A : Type*) [DecidableEq A] [Fintype A] (j r D : ℕ) : Set ℕ :=
  {m | ∃ H : Finset (Finset A), Uniform H (j+1) ∧
    (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧ (cliques H j r).card = m}

variable {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)} {j r k D : ℕ}

/-- For an admissible host, equality is equivalent to containing the
host edges of a rounded partition. Extra edges are allowed. -/
theorem beyond_vertex_iff (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k)
    (wide : 3*(k+1-r) < k+1) (room : (k+1-r+2)^2 < 4*r)
    (hit : (j+1)^2 * (k+1-r-1) < k)
    (rank : HostRankRoom (r-1) j k D) (cost : D < extraCliqueCost k r j)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) :
    (cliques H j r).card = rounded (Fintype.card A) k r ↔
      ∃ B, RoundedBlocks univ B 0 (k-1) r ∧ B.biUnion (powersetCard (j+1)) ⊆ H := by
  obtain ⟨bound, short⟩ := beyond_bound lo hi fit wide room hit rank cost degree
  have hk : 1 ≤ k := by omega
  have hfit : r ≤ 0+1+(k-1) := by omega
  constructor
  · intro eq
    exact (rounded_cliques_of_short_iff (i := 0) (short eq) (by omega) hfit
      (by omega) hi).mp (by simpa [Nat.sub_add_cancel hk] using eq)
  rintro ⟨B, d, inside⟩
  have count : (B.biUnion (powersetCard r)).card = rounded (Fintype.card A) k r := by
    simpa [Nat.sub_add_cancel hk] using (d.attain (by omega) hfit).2.2.2
  exact le_antisymm bound (count.symm.trans_le
    (card_le_card ((d.shadow_iff hfit (by omega) hi).mpr inside)))

/-- Every finite vertex set admits a maximizing host, obtained by taking
the (j+1)-shadow of the blocks. -/
theorem beyond_vertex_isGreatest (A : Type*) [DecidableEq A] [Fintype A]
    (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k)
    (wide : 3*(k+1-r) < k+1) (room : (k+1-r+2)^2 < 4*r)
    (hit : (j+1)^2 * (k+1-r-1) < k)
    (rank : HostRankRoom (r-1) j k D) (cost : D < extraCliqueCost k r j)
    (base : (k-1).choose j ≤ D) :
    IsGreatest (vertexCliqueCounts A j r D) (rounded (Fintype.card A) k r) := by
  constructor
  · obtain ⟨B, d⟩ := exists_vertex_blocks (univ : Finset A) (t := k-1) (r := r)
      (by omega) (by omega)
    let H := B.biUnion (powersetCard (j+1))
    have u : Uniform H (j+1) := by
      intro F hf
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hf
      exact (mem_powersetCard.mp h).2
    have cap := (d.host_iff (by omega) (by omega) (by omega) hi u Subset.rfl).mpr
      (fun _ hf out => (out hf).elim)
    have degree (P : Finset A) (hp : P.card = 1) : linkDegree H P ≤ D :=
      (cap P hp).trans base
    exact ⟨H, u, degree, (beyond_vertex_iff lo hi fit wide room hit rank cost degree).mpr
      ⟨B, d, Subset.rfl⟩⟩
  rintro m ⟨H, _, degree, rfl⟩
  exact (beyond_bound lo hi fit wide room hit rank cost degree).1

/-- Attaining all r-cliques at order k forces the complete vertex degree. -/
theorem full_block_base (hi : j+1 ≤ r) (fit : r < k)
    (size : Fintype.card A = k)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (count : (cliques H j r).card = k.choose r) :
    (k-1).choose j ≤ D := by
  have full : cliques H j r = powersetCard r (univ : Finset A) :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_powersetCard, card_univ, size, count])
  have sub : powersetCard (j+1) (univ : Finset A) ⊆ H := by
    intro X hx
    obtain ⟨xu, sx⟩ := mem_powersetCard.mp hx
    obtain ⟨F, xf, fu, sf⟩ := exists_subsuperset_card_eq xu (sx.trans_le hi)
      (by rw [card_univ, size]; omega)
    have hf : F ∈ cliques H j r := full.symm ▸ mem_powersetCard.mpr ⟨fu, sf⟩
    exact (mem_filter.mp hf).2 (mem_powersetCard.mpr ⟨xf, sx⟩)
  obtain ⟨P, pu, hp⟩ := exists_subset_card_eq
    (show 1 ≤ (univ : Finset A).card by rw [card_univ, size]; omega)
  have bound := (card_le_card (filter_subset_filter (P ⊆ ·) sub)).trans (degree P hp)
  rwa [card_filter_powersetCard_subset P univ (j+1) pu (by omega), card_univ, size,
    hp, Nat.add_sub_cancel] at bound

/-- Under the component and support hypotheses, the rounded formula holds
on every order precisely on this half-open interval of vertex degree caps. -/
theorem beyond_vertex_range (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k)
    (wide : 3*(k+1-r) < k+1) (room : (k+1-r+2)^2 < 4*r)
    (hit : (j+1)^2 * (k+1-r-1) < k)
    (rank : HostRankRoom (r-1) j k (extraCliqueCost k r j - 1)) :
    (∀ n : ℕ, IsGreatest (vertexCliqueCounts (Fin n) j r D) (rounded n k r)) ↔
      (k-1).choose j ≤ D ∧ D < extraCliqueCost k r j := by
  constructor
  · intro all
    constructor
    · obtain ⟨H, _, degree, count⟩ := (all k).1
      refine full_block_base hi fit (Fintype.card_fin k) degree ?_
      simpa [rounded, Nat.div_self (show 0 < k by omega),
        Nat.choose_eq_zero_of_lt (show 0 < r by omega)] using count
    by_contra! extra
    obtain ⟨H, u, cap, more⟩ := extra_clique_witness (Fintype.card_fin (k+1)) lo hi fit
    have bound : (cliques H j r).card ≤ rounded (k+1) k r :=
      (all (k+1)).2 ⟨H, u, fun P hp => (cap P hp).trans extra, rfl⟩
    have value : rounded (k+1) k r = k.choose r := by
      simpa [Nat.choose_eq_zero_of_lt (show 1 < r by omega)] using
        rounded_eval (a := 1) (r := r) (show 1 < k by omega)
    exact more.not_ge (bound.trans_eq value)
  rintro ⟨base, cost⟩ n
  have lower : HostRankRoom (r-1) j k D :=
    lt_of_le_of_lt (Nat.add_le_add_right (by omega : D ≤ extraCliqueCost k r j - 1) _) rank
  simpa using beyond_vertex_isGreatest (Fin n) lo hi fit wide room hit lower cost base

/-- For c = k-r, two numerical inequalities suffice for the exact range. -/
theorem beyond_vertex_range_of_width {c : ℕ} (width : r+c = k) (fit : r < k)
    (lo : 2 ≤ j) (hi : j+1 ≤ r) (large : (c*c+3*c+1)*(j-1) ≤ k-2)
    (hit : (j+1)^2 * c < k) :
    (∀ n : ℕ, IsGreatest (vertexCliqueCounts (Fin n) j r D) (rounded n k r)) ↔
      (k-1).choose j ≤ D ∧ D < extraCliqueCost k r j := by
  obtain ⟨wide, room⟩ := extra_clique_geometry width fit lo hi large
  have pos : 0 < extraCliqueCost k r j :=
    (Nat.choose_pos (by omega : j ≤ k-1)).trans_le (Nat.le_add_right _ _)
  exact beyond_vertex_range lo hi fit wide room (by rwa [show k+1-r-1 = c by omega])
    (extra_clique_room width fit lo hi large (by omega))

/-- For triple systems the maximum 11-clique count on blocks of size 12
persists through caps 62 and 63, beyond the previous support cutoff. -/
theorem triple_eleven_isGreatest (A : Type*) [DecidableEq A] [Fintype A]
    (lo : 55 ≤ D) (hi : D ≤ 63) :
    IsGreatest (vertexCliqueCounts A 2 11 D) (rounded (Fintype.card A) 12 11) := by
  refine beyond_vertex_isGreatest A (j := 2) (r := 11) (k := 12) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ lo
  · exact lt_of_le_of_lt (Nat.add_le_add_right hi _) (show HostRankRoom 10 2 12 63 by
      unfold HostRankRoom
      decide)
  exact lt_of_le_of_lt hi (show 63 < extraCliqueCost 12 11 2 by decide)

end Stars
