import StarWalk
import StarLocal

/-!
# Strict local LYM inequality

Count inclusions between an m-uniform family and its u-shadow for u < m.
For a nonempty proper family, a single exchange from a member to a
nonmember gives a shadow set with a missing extension.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {X : Finset A} {F : Finset (Finset A)} {u m : ℕ}

/-- If every shadow set had every possible extension, membership would
propagate along the exchange graph of all m-subsets of X. -/
private theorem omitted_extension (lt : u < m) (sub : F ⊆ X.powersetCard m)
    (ne : F.Nonempty) (proper : F ≠ X.powersetCard m) :
    ∃ Y ∈ F.biUnion (powersetCard u), ∃ S ∈ X.powersetCard m, Y ⊆ S ∧ S ∉ F := by
  by_contra closed
  obtain ⟨P, hp⟩ := ne
  obtain ⟨px, cp⟩ := mem_powersetCard.mp (sub hp)
  have nonempty : ∅ ≠ X := by
    have bound := card_le_card px
    intro h
    rw [← h, card_empty] at bound
    omega
  let D (R : Finset A) := if R ∈ F then X else ∅
  have key (R : Finset A) : D R = X ↔ R ∈ F := by
    by_cases h : R ∈ F <;> simp [D, h, nonempty]
  have step (R S : Finset A) (_ : R ⊆ X) (cr : R.card = m)
      (sx : S ⊆ X) (cs : S.card = m) (hr : R ∈ F) (_ : D R = X)
      (near : (R ∪ S).card ≤ m+1) : D S = X := by
    have count := card_union_add_card_inter R S
    obtain ⟨Y, subY, cy⟩ := exists_subset_card_eq (show u ≤ (R ∩ S).card by omega)
    obtain ⟨yr, ys⟩ := subset_inter_iff.mp subY
    apply (key S).mpr
    by_contra hs
    exact closed ⟨Y, mem_biUnion.mpr ⟨R, hr, mem_powersetCard.mpr ⟨yr, cy⟩⟩,
      S, mem_powersetCard.mpr ⟨sx, cs⟩, ys, hs⟩
  rcases exchange_walk (· ∈ F) D px cp ((key P).mpr hp) step with all | ⟨Q, _, _, out, val⟩
  · apply proper
    refine Subset.antisymm sub ?_
    intro Q hq
    obtain ⟨qx, cq⟩ := mem_powersetCard.mp hq
    exact (all Q qx cq).1
  exact out ((key Q).mp val)

/-- Strict local LYM for the u-shadow of a nonempty proper subfamily of
the m-th level on a finite ground set, including the case u = 0. -/
theorem strict_lym (lt : u < m) (sub : F ⊆ X.powersetCard m) (ne : F.Nonempty)
    (proper : F ≠ X.powersetCard m) :
    F.card * X.card.choose u < (F.biUnion (powersetCard u)).card * X.card.choose m := by
  let H := F.biUnion (powersetCard u)
  have lower (S : Finset A) (hs : S ∈ F) :
      (H.filter (· ⊆ S)).card = m.choose u := by
    have eq : H.filter (· ⊆ S) = S.powersetCard u := by
      ext Y
      constructor
      · intro h
        obtain ⟨hy, ys⟩ := mem_filter.mp h
        obtain ⟨_, _, hY⟩ := mem_biUnion.mp hy
        exact mem_powersetCard.mpr ⟨ys, (mem_powersetCard.mp hY).2⟩
      intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S, hs, h⟩, (mem_powersetCard.mp h).1⟩
    rw [eq, card_powersetCard, (mem_powersetCard.mp (sub hs)).2]
  have upper (Y : Finset A) (hy : Y ∈ H) :
      ((X.powersetCard m).filter (Y ⊆ ·)).card = (X.card - u).choose (m - u) := by
    obtain ⟨S, hs, hY⟩ := mem_biUnion.mp hy
    obtain ⟨ys, cy⟩ := mem_powersetCard.mp hY
    have yx := ys.trans (mem_powersetCard.mp (sub hs)).1
    rw [card_filter_powersetCard_subset Y X m yx (cy.trans_le lt.le), cy]
  have strict : F.card * m.choose u < H.card * (X.card - u).choose (m - u) := calc
    _ = ∑ S ∈ F, (H.filter (· ⊆ S)).card := (sum_const_nat lower).symm
    _ = ∑ Y ∈ H, (F.filter (Y ⊆ ·)).card := by
      simp only [card_filter]
      exact sum_comm
    _ < ∑ Y ∈ H, ((X.powersetCard m).filter (Y ⊆ ·)).card := by
      apply sum_lt_sum (fun Y _ => card_le_card (filter_subset_filter (Y ⊆ ·) sub))
      obtain ⟨Y, hy, S, hs, ys, out⟩ := omitted_extension lt sub ne proper
      refine ⟨Y, hy, card_lt_card ((ssubset_iff_of_subset (filter_subset_filter (Y ⊆ ·) sub)).mpr
        ⟨S, mem_filter.mpr ⟨hs, ys⟩, ?_⟩)⟩
      exact fun h => out (mem_filter.mp h).1
    _ = _ := sum_const_nat upper
  obtain ⟨P, hp⟩ := ne
  obtain ⟨px, cp⟩ := mem_powersetCard.mp (sub hp)
  have pos := Nat.choose_pos (lt.le.trans (cp.ge.trans (card_le_card px)))
  apply Nat.lt_of_mul_lt_mul_right (a := m.choose u)
  rw [Nat.mul_right_comm F.card, Nat.mul_assoc H.card, Nat.choose_mul lt.le,
    ← Nat.mul_assoc H.card, Nat.mul_right_comm H.card]
  exact Nat.mul_lt_mul_of_pos_right strict pos

end Stars
