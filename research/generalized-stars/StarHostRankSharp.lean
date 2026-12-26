import StarHostRank

/-!
# Sharpness of the local support criterion

Two complete subgraphs on overlapping blocks show exactly when the
codegree cap alone forces small link supports. These examples concern
the support reduction, not the extremal number of cliques.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {m u i j r s t D : ℕ}

/-- When the two residual blocks can be disjoint, their total is bounded
by moving all but one vertex from the first block to the second. -/
private theorem two_block_cost (lo : 2 ≤ u) (room : u ≤ m) (base : t.choose u ≤ D)
    (fail : ¬ HostRankRoom m u t D) :
    m.choose u + (max m (t+1-m)).choose u ≤
      D + (2*m - (t+1)).choose u := by
  by_cases tight : t+1-m ≤ m
  · rw [max_eq_left tight, ← two_mul]
    exact le_of_not_gt fail
  rw [max_eq_right (by omega : m ≤ t+1-m)]
  have move := choose_increment (r := u) (show 1 ≤ t+1-m by omega) (m-1)
  rw [show 1+(m-1) = m by omega, show t+1-m+(m-1) = t by omega,
    Nat.choose_eq_zero_of_lt (show 1 < u from lo)] at move
  omega

private theorem two_block_degree {X Y P : Finset A} (hp : P.card = i) (lo : i ≤ s)
    (x : X.card ≤ i+t) (y : Y.card ≤ i+t) (base : t.choose (s-i) ≤ D)
    (cost : (X.card-i).choose (s-i) + (Y.card-i).choose (s-i) ≤
      D + ((X ∩ Y).card-i).choose (s-i)) :
    linkDegree (powersetCard s X ∪ powersetCard s Y) P ≤ D := by
  have missing (Z : Finset A) (out : ¬ P ⊆ Z) :
      (powersetCard s Z).filter (P ⊆ ·) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hf pf => out (pf.trans (mem_powersetCard.mp hf).1)
  have bound (Z : Finset A) (small : Z.card ≤ i+t) :
      ((powersetCard s Z).filter (P ⊆ ·)).card ≤ t.choose (s-i) := by
    by_cases h : P ⊆ Z
    · rw [card_filter_powersetCard_subset P Z s h (by omega), hp]
      exact Nat.choose_le_choose _ (by omega)
    simp [missing Z h]
  rw [linkDegree, filter_union]
  by_cases px : P ⊆ X
  · by_cases py : P ⊆ Y
    · have count := card_union_add_card_inter ((powersetCard s X).filter (P ⊆ ·))
        ((powersetCard s Y).filter (P ⊆ ·))
      have meet : (powersetCard s X).filter (P ⊆ ·) ∩ (powersetCard s Y).filter (P ⊆ ·) =
          (powersetCard s (X ∩ Y)).filter (P ⊆ ·) := by
        ext F
        rw [powersetCard_inter, mem_inter, mem_filter, mem_filter, mem_filter, mem_inter]
        tauto
      rw [meet, card_filter_powersetCard_subset P X s px (by omega),
        card_filter_powersetCard_subset P Y s py (by omega),
        card_filter_powersetCard_subset P _ s (subset_inter px py) (by omega), hp] at count
      omega
    rw [missing Y py, union_empty]
    exact (bound X x).trans base
  rw [missing X px, empty_union]
  exact (bound Y y).trans base

variable [Fintype A]

private theorem complete_in_linkBlock {X P : Finset A} {H : Finset (Finset A)}
    (px : P ⊆ X) (small : P.card < r) (room : r ≤ X.card) (sub : powersetCard (j+1) X ⊆ H) :
    X ⊆ linkBlock (cliques H j r) P := by
  intro v hv
  obtain ⟨F, h, fx, sz⟩ := exists_subsuperset_card_eq (insert_subset hv px)
    ((card_insert_le v P).trans small) room
  have cl : F ∈ cliques H j r := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩, (powersetCard_mono fx).trans sub⟩
  exact subset_linkBlock_of_edge cl ((subset_insert _ _).trans h) (h (mem_insert_self _ _))

/-- If the numerical inequality fails, take X of size r and Y just large
enough to contain an r-clique and cover the rest of i+t+1 vertices. -/
theorem exists_large_clique_support (space : i+t+1 ≤ Fintype.card A)
    (low : i+2 ≤ j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (base : t.choose (j+1-i) ≤ D) (fail : ¬ HostRankRoom (r-i) (j+1-i) t D) :
    ∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i → linkDegree H P ≤ D) ∧
      ¬ ShortLinks (cliques H j r) i t := by
  obtain ⟨V, _, sv⟩ := exists_subset_card_eq
    (show i+t+1 ≤ (univ : Finset A).card by rwa [card_univ])
  obtain ⟨X, xv, sx⟩ := exists_subset_card_eq (show r ≤ V.card by omega)
  obtain ⟨Y, rest, yv, sy⟩ := exists_subsuperset_card_eq (sdiff_subset (s := V) (t := X))
    (show (V \ X).card ≤ i + max (r-i) (t+1-(r-i)) by rw [card_sdiff_of_subset xv]; omega)
    (by omega)
  have cover : X ∪ Y = V := by
    apply Subset.antisymm (union_subset xv yv)
    intro v hv
    by_cases h : v ∈ X
    · exact mem_union_left _ h
    exact mem_union_right _ (rest (mem_sdiff.mpr ⟨hv, h⟩))
  have count := card_union_add_card_inter X Y
  rw [cover] at count
  have common : (X ∩ Y).card = i + (2*(r-i) - (t+1)) := by omega
  obtain ⟨P, meet, hp⟩ := exists_subset_card_eq (show i ≤ (X ∩ Y).card by omega)
  let H := powersetCard (j+1) X ∪ powersetCard (j+1) Y
  refine ⟨H, ?_, ?_, ?_⟩
  · intro F hf
    rcases mem_union.mp hf with h | h <;> exact (mem_powersetCard.mp h).2
  · intro Q hq
    apply two_block_degree hq (by omega) (by omega) (by omega) base
    rw [sx, sy, common, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact two_block_cost (by omega) (by omega) base fail
  intro cap
  have x : X ⊆ linkBlock (cliques H j r) P :=
    complete_in_linkBlock (meet.trans inter_subset_left) (by omega) sx.ge subset_union_left
  have y : Y ⊆ linkBlock (cliques H j r) P :=
    complete_in_linkBlock (meet.trans inter_subset_right) (by omega) (by omega) subset_union_right
  have bad := (card_le_card (union_subset x y)).trans (cap.block_card_le hp)
  rw [cover] at bad
  omega

/-- The support implication is equivalent to the numerical criterion
once the ambient space contains i+t+1 vertices. -/
theorem hostRankRoom_iff (space : i+t+1 ≤ Fintype.card A)
    (low : i+2 ≤ j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (base : t.choose (j+1-i) ≤ D) :
    HostRankRoom (r-i) (j+1-i) t D ↔
    ∀ H : Finset (Finset A), Uniform H (j+1) →
      (∀ P : Finset A, P.card = i → linkDegree H P ≤ D) →
      ShortLinks (cliques H j r) i t := by
  refine ⟨fun gap _ _ deg => cliques_short_of_room deg (by omega) high fit gap, ?_⟩
  intro all
  by_contra fail
  obtain ⟨H, size, deg, bad⟩ := exists_large_clique_support space low high fit base fail
  exact bad (all H size deg)

theorem hostRankGap_iff (space : i+t+1 ≤ Fintype.card A)
    (low : i+2 ≤ j+1) (high : j+1 ≤ r) (fit : r ≤ i+t) :
    HostRankGap (r-i) (j+1-i) t ↔
    ∀ H : Finset (Finset A), Uniform H (j+1) →
      (∀ P : Finset A, P.card = i → linkDegree H P ≤ t.choose (j+1-i)) →
      ShortLinks (cliques H j r) i t :=
  hostRankRoom_iff space low high fit le_rfl

end Stars
