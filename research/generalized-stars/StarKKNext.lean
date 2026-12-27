import StarKKEquality

/-!
# The first step past a binomial threshold

One extra member adds at least the lower shadow of its link in the
next colex layer. This gives an interval of budgets with the same
upper bound on the number of members.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {F : Finset (Finset A)} {m t u : ℕ}

/-- The next colex set adds all its u-subsets containing the new point. -/
theorem kk_next (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) (unif : Uniform F m)
    (large : t.choose m < F.card) :
    t.choose u + (m-1).choose (u-1) ≤ (F.biUnion (powersetCard u)).card := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [Nat.succ_sub_one, Nat.succ_sub_one]
  obtain ⟨n, _, C, hu, sizeC, shadow, _⟩ := KK.relabel unif (u+1)
  have big : t.choose (m+1) < C.card := large.trans_eq sizeC.symm
  have room : t < n := by
    by_contra! hn
    have sub : C ⊆ powersetCard (m+1) univ := fun Y hy =>
      mem_powersetCard.mpr ⟨subset_univ _, hu Y hy⟩
    have le := card_le_card sub
    rw [card_powersetCard, card_univ, Fintype.card_fin] at le
    exact big.not_ge (le.trans (Nat.choose_le_choose _ hn))
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq (show t.choose (m+1)+1 ≤ C.card from big)
  let z : Fin n := ⟨t, room⟩
  have high : D.card ≤ (t+1).choose (m+1) := by
    rw [size, Nat.choose_succ_succ]
    have : 0 < t.choose m := Nat.choose_pos (by omega)
    rw [Nat.add_comm (t.choose m)]
    exact Nat.add_le_add le_rfl this
  obtain ⟨W, subW, sizeW, cmp⟩ := KK.over_layer (E := D) (m := m) (u := u)
    (fun Y hy => hu Y (sub hy)) (by omega) z fit
    (by change t.choose (m+1) < D.card; omega) high
  change W.card + t.choose (m+1) = D.card at sizeW
  obtain ⟨Y, hy⟩ := card_pos.mp (show 0 < W.card by omega)
  have lower : m.choose u ≤ (W.biUnion (powersetCard u)).card := by
    have le := card_le_card (subset_biUnion_of_mem (powersetCard u) hy)
    rwa [card_powersetCard, (mem_powersetCard.mp (subW hy)).2] at le
  rw [← shadow]
  refine (Nat.add_le_add le_rfl lower).trans (cmp.trans (card_le_card ?_))
  intro P hp
  obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨Y, sub hy, mem⟩

/-- Every budget strictly below the next colex step has the same size bound. -/
theorem kk_bound_of_lt_next (pos : 1 ≤ u) (gap : u < m) (fit : m ≤ t) (unif : Uniform F m)
    (small : (F.biUnion (powersetCard u)).card < t.choose u + (m-1).choose (u-1)) :
    F.card ≤ t.choose m :=
  le_of_not_gt fun large => small.not_ge (kk_next pos gap fit unif large)

end Stars
