import StarRoundedEquality
import StarRoundedHost
import StarHostRank

/-!
# Equality for clique counts in all residue classes

For an admissible host it suffices that its edges contain the indicated
shadow. For a binomial cap we can describe exactly which extra edges
are admissible.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {H B : Finset (Finset A)} {i j t r D : ℕ}

/-- A short block smaller than r is a member of the leave, so cannot
contribute to the host shadow either. -/
theorem RoundedBlocks.shadow_iff (d : RoundedBlocks univ B i t r)
    (fit : r ≤ i+1+t) (lo : i+2 ≤ j+1) (hi : j+1 ≤ r) :
    B.biUnion (powersetCard r) ⊆ cliques H j r ↔ B.biUnion (powersetCard (j+1)) ⊆ H := by
  constructor
  · intro sub X hx
    obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hx
    obtain ⟨xy, size⟩ := mem_powersetCard.mp mem
    have ry : r ≤ Y.card := by
      have := card_le_card xy
      rcases d.shapes Y hy with f | f
      · omega
      unfold shortWidth at f
      split at f <;> omega
    obtain ⟨F, xf, fy, rf⟩ := exists_subsuperset_card_eq xy (size.trans_le hi) ry
    have h := sub (mem_biUnion.mpr ⟨Y, hy, mem_powersetCard.mpr ⟨fy, rf⟩⟩)
    exact (mem_filter.mp h).2 (mem_powersetCard.mpr ⟨xf, size⟩)
  intro sub F hf
  obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hf
  obtain ⟨fy, size⟩ := mem_powersetCard.mp mem
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size⟩, ?_⟩
  exact fun X hx => sub (mem_biUnion.mpr ⟨Y, hy, powersetCard_mono fy hx⟩)

theorem rounded_cliques_of_short_iff (cap : ShortLinks (cliques H j r) (i+1) t)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (lo : i+2 ≤ j+1) (hi : j+1 ≤ r) :
    (cliques H j r).card * r.choose i =
        (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) ↔
      ∃ B, RoundedBlocks univ B i t r ∧ B.biUnion (powersetCard (j+1)) ⊆ H := by
  constructor
  · intro eq
    obtain ⟨B,d,shadow⟩ := cap.blocks_of_rounded (cliques_uniform H j r) gap fit univ
      (fun _ _ => subset_univ _) (by simpa using eq)
    exact ⟨B, d, (d.shadow_iff fit lo hi).mp (subset_of_eq shadow.symm)⟩
  rintro ⟨B,d,inside⟩
  refine le_antisymm (cap.rounded_bound (cliques_uniform H j r) gap) ?_
  have bound := (d.attain gap fit).2.2.2
  rw [card_univ] at bound
  rw [← bound]
  exact Nat.mul_le_mul_right _ (card_le_card ((d.shadow_iff fit lo hi).mpr inside))

theorem rounded_cliques_of_room_iff
    (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ D)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (lo : i+2 ≤ j+1) (hi : j+1 ≤ r)
    (room : HostRankRoom (r-(i+1)) (j+1-(i+1)) t D) :
    (cliques H j r).card * r.choose i =
        (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) ↔
      ∃ B, RoundedBlocks univ B i t r ∧ B.biUnion (powersetCard (j+1)) ⊆ H :=
  rounded_cliques_of_short_iff (cliques_short_of_room degree lo hi fit room) gap fit lo hi

theorem rounded_cliques_iff (gap : i+3 ≤ r) (fit : r ≤ i+1+t)
    (lo : i+2 ≤ j+1) (hi : j+1 ≤ r)
    (range : j = i+1 ∨ HostRankGap (r-(i+1)) (j+1-(i+1)) t)
    (u : Uniform H (j+1)) :
    ((∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) ∧
      (cliques H j r).card * r.choose i =
        (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i)) ↔
      ∃ B, RoundedBlocks univ B i t r ∧ B.biUnion (powersetCard (j+1)) ⊆ H ∧
        ∀ X ∈ H, X ∉ B.biUnion (powersetCard (j+1)) → powersetCard (i+1) X ⊆ B := by
  have cap (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) :
      ShortLinks (cliques H j r) (i+1) t := by
    rcases range with h | h
    · subst j
      exact cliques_short (by simpa [show i+1+1-(i+1) = 1 by omega] using degree) _
    exact cliques_short_of_gap degree lo hi fit h
  constructor
  · rintro ⟨degree,eq⟩
    obtain ⟨B,d,inside⟩ := (rounded_cliques_of_short_iff (cap degree) gap fit lo hi).mp eq
    exact ⟨B,d,inside,(d.host_iff gap fit lo hi u inside).mp degree⟩
  rintro ⟨B,d,inside,extra⟩
  have degree := (d.host_iff gap fit lo hi u inside).mpr extra
  exact ⟨degree,(rounded_cliques_of_short_iff (cap degree) gap fit lo hi).mpr ⟨B,d,inside⟩⟩

theorem RoundedBlocks.attain_cliques (d : RoundedBlocks univ B i t r) (gap : i+3 ≤ r)
    (fit : r ≤ i+1+t) (lo : i+2 ≤ j+1) (hi : j+1 ≤ r)
    (range : j = i+1 ∨ HostRankGap (r-(i+1)) (j+1-(i+1)) t) :
    let H := B.biUnion (powersetCard (j+1))
    Uniform H (j+1) ∧ (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) ∧
      (cliques H j r).card * r.choose i =
        (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) := by
  intro H
  have u : Uniform H (j+1) := by
    intro X hx
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp h).2
  refine ⟨u,(rounded_cliques_iff gap fit lo hi range u).mpr ?_⟩
  exact ⟨B,d,Subset.rfl,fun X hx out => (out hx).elim⟩

end Stars
