import StarFirstGreedy
import StarFirstClosure
import StarFirstCost
import StarFirstLower

/-!
# A maximal last degree after an arbitrary first degree

Either the greedy orders are controlled by an active suffix, or their
assigned coordinate sets force one of the marked terms. The marked
construction uses a split at the first level. When that degree is one,
the last suffix already dominates every marked term.
-/

namespace Stars
open Finset

variable {r n : ℕ} {d : ℕ → ℕ}

private theorem first_alphabet_bound (r n : ℕ) (d : ℕ → ℕ) :
    relationMaximum r n d ≤ n^r := by
  classical
  apply Finset.sup_le
  intro R _
  simpa using card_le_univ R

/-- At saturation the test from the first genuine split to the
last coordinate obstructs even the whole alphabet power. -/
theorem first_full_relation (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (full : n ≤ blockProduct d 1 r) :
    relationMaximum r n d = n^r := by
  let S := (Ico 1 r).filter fun i => 1 < d i
  have ne : S.Nonempty := by
    obtain ⟨i, hi, many⟩ := split
    exact ⟨i, mem_filter.mpr ⟨hi, many⟩⟩
  let a := S.min' ne
  obtain ⟨ha, many⟩ := mem_filter.mp (show a ∈ S from S.min'_mem ne)
  obtain ⟨lo, hi⟩ := mem_Ico.mp ha
  have initial : blockProduct d 1 a = 1 := by
    refine prod_eq_one fun k hk => ?_
    obtain ⟨low, ka⟩ := mem_Ico.mp hk
    have mem := mem_Ico.mpr ⟨low, ka.trans hi⟩
    have := pos k mem
    by_contra h
    exact ka.not_ge (S.min'_le k (mem_filter.mpr ⟨mem, by omega⟩))
  have join : blockProduct d 1 a * blockProduct d a r = blockProduct d 1 r :=
    prod_Ico_consecutive d lo hi.le
  rw [← join, initial, one_mul] at full
  have blocked : Obstructing (univ : Finset (Fin r → Fin n)) d := by
    intro l nd enum
    have len : l.length = r := by
      rw [← List.toFinset_card_of_nodup nd, enum, card_univ, Fintype.card_fin]
    refine ⟨a, r, lo, hi, (Fintype.card_fin r).ge, many, l[r-1]'(by omega),
      List.getElem?_eq_getElem (by omega), ?_⟩
    intro x _
    exact (card_le_univ _).trans ((Fintype.card_fin n).le.trans full)
  refine le_antisymm (first_alphabet_bound r n d) ?_
  exact (relationMaximum_isGreatest r n d split).2 ⟨univ, blocked, by simp⟩

/-- Every obstructing relation is bounded by the suffix and marked terms. -/
theorem first_relation_bound (hr : 3 ≤ r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1)) :
    relationMaximum r n d ≤ firstMaximum r n d := by
  unfold firstMaximum
  split_ifs with fit
  · classical
    apply Finset.sup_le
    intro R hR
    rcases le_or_gt R.card (suffixMaximum r n d) with small | large
    · exact small.trans (le_max_left _ _)
    have assign := first_assignments pos last (mem_filter.mp hR).2 large
    obtain ⟨K, j, g, lo, hi, kj, jr, pg, gap, count, bound⟩ := first_closure hr pos assign
    have cost := first_cost_bound pos last fit lo hi kj jr pg gap count
    exact (bound.trans cost).trans ((le_sup (f := markedTerm r n d)
      (mem_Ico.mpr ⟨lo, hi⟩)).trans (le_max_right _ _))
  exact first_alphabet_bound r n d

/-- The marked terms come from actual relations if the first degree
is active. Otherwise they are covered by a suffix term. -/
theorem first_construction_bound (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1)) :
    firstMaximum r n d ≤ max (suffixMaximum r n d) (relationMaximum r n d) := by
  unfold firstMaximum
  split_ifs with fit
  · refine max_le (le_max_left _ _) (Finset.sup_le ?_)
    intro k hk
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have positive := pos 1 (mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rcases (show d 1 = 1 ∨ 1 < d 1 by omega) with h | h
    · exact (first_marked_inactive lo hi pos last fit split h).trans (le_max_left _ _)
    exact ((relationMaximum_isGreatest r n d split).2
      (first_marked_lower lo hi h pos fit)).trans (le_max_right _ _)
  exact (first_full_relation pos split (by omega : n ≤ blockProduct d 1 r)).ge.trans
    (le_max_right _ _)

/-- Whenever a marked term beats all suffix terms, the resulting
bound on the maximum obstructing relation is exact. -/
theorem first_relation_exact (hr : 3 ≤ r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1))
    (strict : suffixMaximum r n d < firstMaximum r n d) :
    relationMaximum r n d = firstMaximum r n d := by
  refine le_antisymm (first_relation_bound hr pos last) ?_
  exact (le_max_iff.mp (first_construction_bound pos split last)).resolve_left strict.not_ge

/-- The extremal number and the maximum obstructing relation both
match the largest construction term up to factors depending only on r.
The first branching degree is unrestricted among positive integers. -/
theorem greedy_first_bounds (hr : 3 ≤ r) (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1)) :
    starMaximum r n d ≤ upperFactor r * relationMaximum r n d ∧
    relationMaximum r n d ≤ firstMaximum r n d ∧
    firstMaximum r n d ≤ max ((4*r)^r) (realizationFactor r) * starMaximum r n d := by
  obtain ⟨upper, lower⟩ := maxima_reduction r n d room pos split
  refine ⟨upper, first_relation_bound hr pos last,
    (first_construction_bound pos split last).trans ?_⟩
  exact max_le ((suffix_maximum_lower room pos).trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    (lower.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

end Stars
