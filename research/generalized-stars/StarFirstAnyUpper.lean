import StarFirstAny
import StarFirstAnyLower
import StarFirstAnyTwo
import StarFirstAnyLast
import StarGreedySharp

/-! # Splits at 1 and b in every rank -/

namespace Stars.FirstAny
open Finset

variable {r n b c : ℕ} {d : ℕ → ℕ}

private theorem early_formula (size : r = b+c) (ab : 1 < b) (early : b < c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    relationMaximum r n d ≤ formula r n b c (d 1) (d b) := by
  refine (Extras.all_gaps_upper n (by omega : 2*b < r) pos ab active).trans
    (le_trans ?_ (le_max_left _ _))
  have count : min (b+1) (r-1) = b+1 := by omega
  unfold Extras.target prefixValue markedPair
  dsimp only
  refine max_le_max ?_ ?_
  · rw [count,Nat.sub_sub]
  rw [Nat.sub_sub]
  by_cases eq : b = 2
  · subst b
    simp only [show min (1+1) (2-1) = 1 by decide, show 1+1-1 = 1 by decide,
      pow_one,ite_true]
    exact (mul_right_comm _ _ _).le
  have ge : min (1+1) (b-1) = 2 := by omega
  simp [ge, eq]

private theorem middle_formula (size : r = b+c) (low : 3 ≤ b) (two : 2 ≤ c) (cb : c ≤ b)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : d 1 * d b < n) :
    relationMaximum r n d ≤ formula r n b c (d 1) (d b) := by
  have sp := (active b).mp (by simp)
  obtain ⟨R,obs,eq⟩ := (relationMaximum_isGreatest r n d
    ⟨b,mem_Ico.mpr ⟨sp.1,sp.2.1⟩,sp.2.2⟩).1
  rw [← eq]
  simpa [formula, bound, prefixValue, markedPair, paired,
    show min (b+1) (r-1) = b+1 by omega, show b ≠ 2 by omega, Nat.sub_sub] using
      obstruction_bound size low two cb pos active small obs

/-- The uniform upper bound on the maximum obstructing relation. -/
theorem formula_upper (size : r = b+c) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    relationMaximum r n d ≤ formula r n b c (d 1) (d b) := by
  have br := ((active b).mp (by simp)).2.1
  rcases lt_or_ge b c with early | cb
  · exact early_formula size ab early pos active
  by_cases eq : b = 2
  · subst b
    have h := two_relation_bound size (by omega) cb pos active (n := n)
    unfold formula
    refine h.trans (max_le_max ?_ (le_max_left _ _))
    simp only [prefixValue, markedPair, ite_true, le_refl]
  by_cases last : c = 1
  · subst c
    have h := (last_bounds size (by omega) pos active fit).1
    refine h.trans (max_le_max ?_ (le_trans ?_ (le_max_left _ _)))
    · simp [prefixValue, markedPair, eq, show r-1 = b by omega]
    rw [pow_one]
  rcases fit.eq_or_lt with sat | small
  · obtain ⟨lo,hi,one⟩ := (active 1).mp (by simp)
    have prod := (FourTail.two_products pos ab active).1
    rw [first_full_relation pos ⟨1,mem_Ico.mpr ⟨lo,hi⟩,one⟩ (sat.ge.trans prod.ge)]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    unfold prefixValue
    dsimp only
    rw [sat, ← pow_add, Nat.sub_add_cancel (by omega)]
  exact middle_formula size (by omega) (by omega) cb pos active small

end Stars.FirstAny
