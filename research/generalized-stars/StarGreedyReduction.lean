import StarGreedySelection
import StarGreedyCommon
import StarGreedyForced
import StarGreedyPrice

/-!
# Greedy reduction for two splits above twice the second split

The two row hypotheses are purely intersection statements. The nested
one excludes a small maximum free set. For a larger free set, choose
the greedy steps before selecting the final union and its extensions.
-/

namespace Stars.Extras
open Finset Stars.Nested

variable {r n a b : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}

/-- Only the two intersection inputs remain as hypotheses in addition
to the degree, rank and obstruction assumptions. -/
theorem greedy_obstruction (rows : GreedyRows r) (nested : GreedyNested r)
    (rank : 2*b < r) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) : R.card ≤ target r n a b (d a) (d b) := by
  by_contra! large
  let D := d a * d b
  obtain ⟨_, br, split⟩ := (active b).mp (by simp)
  obtain ⟨I, free, maximal⟩ := largest_free R D
  have ib : I.card ≤ b := by
    by_contra! big
    obtain ⟨P, sub, count⟩ := exists_subset_card_eq (show b+1 ≤ I.card from big)
    have low : n^(r-P.card) * D^P.card < R.card := by
      rw [count, ← Nat.sub_sub]
      exact lt_of_le_of_lt (le_max_left _ _) large
    obtain ⟨T, tin, ne, good⟩ := Nested.safe_piece low
    exact free _ (tin.trans sub) ne good
  obtain ⟨F, rep⟩ := representatives univ I (safe R D) (subset_univ _) free
    (fun S _ => maximal S)
  have cover : ∀ x ∈ Iᶜ, x ∈ F x ∧ F x ⊆ insert x I ∧ safe R D (F x) := rep
  have empty : safe R D ∅ := by simp [safe]
  have ai : a < I.card := by
    by_contra! small
    obtain ⟨U, V, sub, low, high, liveU, liveV⟩ :=
      nested_members nested rank ab small empty Nested.safe_union cover
    exact nested_impossible pos ab active obs sub low high liveU liveV
  have gap : b-a ≤ a := by
    obtain ⟨U, count, good, Y, inside, _, _, grow⟩ :=
      covering_member rows rank (empty_subset I) (by simpa using ib)
        empty Nested.safe_union cover
    exact (forced_window pos ab active obs large free maximal count good inside grow).1
  obtain ⟨X, sub, bound, common⟩ := common_steps (a := a) (A := d a) free
  have few := cheap_limit ab br gap ai ib (card_le_card sub) (Nat.zero_lt_of_lt split)
    (large.trans_le bound)
  obtain ⟨U, count, good, Y, inside, apart, enough, grow⟩ :=
    covering_member rows rank sub few empty Nested.safe_union cover
  obtain ⟨_, many, short⟩ := forced_window pos ab active obs large free maximal
    count good inside grow
  have size : Uᶜ.card = b := by rw [card_compl, Fintype.card_fin, count]; omega
  have force := forced_costs pos ab active obs size good grow
  exact (common Uᶜ Y (b-a) (by omega) force inside apart short many).not_ge enough

/-- The upper bound does not require a restriction on the alphabet. -/
theorem greedy_upper (n : ℕ) (rows : GreedyRows r) (nested : GreedyNested r)
    (rank : 2*b < r) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    relationMaximum r n d ≤ target r n a b (d a) (d b) := by
  classical
  apply Finset.sup_le
  intro R hR
  exact greedy_obstruction rows nested rank pos ab active (mem_filter.mp hR).2

end Stars.Extras
