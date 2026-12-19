import Conjectures.MisereDominationGame.Path

/-! # The misère domination game on cycles

After the first move (all first moves are equivalent by rotation) the cycle on `Fin (m + 3)`
becomes the path state `{2, …, m + 1}` of the path on `Fin (m + 3)`, i.e. a single
bordered run of length `m`. -/

namespace MisereDominationGame

open SimpleGraph

theorem mem_closedNbhd_cycle (m : ℕ) (v w : Fin (m + 3)) :
    w ∈ closedNbhd (cycleGraph (m + 3)) v ↔
      (v.val ≤ w.val + 1 ∧ w.val ≤ v.val + 1) ∨ (v.val = 0 ∧ w.val = m + 2) ∨
        (v.val = m + 2 ∧ w.val = 0) := by
  rw [mem_closedNbhd, cycleGraph_adj', Fin.ext_iff]
  have hv := v.isLt
  have hw := w.isLt
  rcases lt_trichotomy w v with h | h | h
  · rw [Fin.coe_sub_iff_le.2 h.le, Fin.coe_sub_iff_lt.2 h]
    have : w.val < v.val := h
    omega
  · subst h
    simp
  · rw [Fin.coe_sub_iff_le.2 h.le, Fin.coe_sub_iff_lt.2 h]
    have : v.val < w.val := h
    omega

/-- Rotation `w ↦ w + v` is an automorphism of the cycle. -/
theorem cycle_rot (m : ℕ) (v w : Fin (m + 3)) :
    (closedNbhd (cycleGraph (m + 3)) w).map (Equiv.addRight v).toEmbedding =
      closedNbhd (cycleGraph (m + 3)) ((Equiv.addRight v) w) := by
  ext x
  rw [Finset.mem_map_equiv, mem_closedNbhd, mem_closedNbhd, cycleGraph_adj', cycleGraph_adj']
  simp only [Equiv.coe_addRight, Equiv.addRight_symm_apply, ← sub_eq_add_neg]
  have e1 : w - (x - v) = w + v - x := by abel
  have e2 : x - v - w = x - (w + v) := by abel
  rw [e1, e2]
  constructor
  · rintro (h | h)
    · left; rw [← h]; abel
    · exact Or.inr h
  · rintro (h | h)
    · left; rw [h]; abel
    · exact Or.inr h

/-- All first moves on the cycle lead to isomorphic positions. -/
theorem cycle_first_move (m : ℕ) (v : Fin (m + 3)) :
    MoverWins (cycleGraph (m + 3)) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) v) ↔
      MoverWins (cycleGraph (m + 3)) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) := by
  rw [moverWins_map (cycleGraph (m + 3)) (cycleGraph (m + 3)) (Equiv.addRight v)
    (cycle_rot m v) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0),
    Finset.map_sdiff, Finset.map_univ_equiv, cycle_rot]
  simp only [Equiv.coe_addRight, zero_add]

theorem mem_U0 (m : ℕ) (x : Fin (m + 3)) :
    x ∈ Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0 ↔ 2 ≤ x.val ∧ x.val ≤ m + 1 := by
  rw [Finset.mem_sdiff, mem_closedNbhd_cycle]
  have := x.isLt
  simp only [Finset.mem_univ, true_and, Fin.val_zero]
  omega

/-- Inside the post-move state, cycle and path neighbourhoods agree. -/
theorem cycle_path_agree (m : ℕ) (v : Fin (m + 3)) :
    closedNbhd (cycleGraph (m + 3)) v ∩ (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) =
      closedNbhd (pathGraph (m + 3)) v ∩ (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) := by
  ext x
  rw [Finset.mem_inter, Finset.mem_inter, mem_U0, mem_closedNbhd_cycle, mem_closedNbhd_path]
  omega

theorem toPad_U0_get (m : ℕ) (j : ℕ) :
    (toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0))[j]? =
      if j < m + 5 then some (decide (3 ≤ j ∧ j ≤ m + 2)) else none := by
  rw [toPad_get]
  split_ifs with h
  · simp only [Option.some.injEq, decide_eq_decide]
    constructor
    · rintro ⟨i, hi, hij⟩
      rw [mem_U0] at hi
      omega
    · intro hj
      exact ⟨⟨j - 1, by omega⟩, (mem_U0 m _).2 (by simp only; omega), by simp only; omega⟩
  · rfl

theorem toPad_U0 (m : ℕ) :
    toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) =
      false :: false :: false :: (List.replicate m true ++ [false, false]) := by
  apply List.ext_getElem?
  intro j
  rw [toPad_U0_get]
  rcases j with _ | _ | _ | j
  · simp
  · simp
  · simp
  · simp only [List.getElem?_cons_succ]
    by_cases hj : j < m
    · rw [List.getElem?_append_left (by simpa using hj)]
      simp only [show j + 1 + 1 + 1 < m + 5 by omega, ↓reduceIte, List.getElem?_replicate, hj,
        Option.some.injEq, decide_eq_true_eq]
      omega
    · rw [List.getElem?_append_right (by simpa using hj), List.length_replicate]
      by_cases hj' : j < m + 2
      · obtain ⟨k, rfl⟩ : ∃ k, j = m + k := ⟨j - m, by omega⟩
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl <;>
          simp [show m + 0 + 1 + 1 + 1 < m + 5 by omega, show m + 1 + 1 + 1 + 1 < m + 5 by omega]
      · simp only [show ¬ j + 1 + 1 + 1 < m + 5 by omega, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp; omega)]

theorem valid_U0 (m : ℕ) : Valid (toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0)) := by
  refine ⟨?_, ?_, ?_, 1, le_rfl, ?_, ?_⟩
  · intro i ⟨h1, h2, h3⟩
    rw [toPad_U0_get] at h1 h2 h3
    split_ifs at h1 h2 h3; simp at h1 h2 h3; omega
  · rw [List.head?_eq_getElem?, toPad_U0_get]; simp
  · rw [List.getLast?_eq_getElem?, toPad_length, toPad_U0_get]
    simp only [show m + 3 + 2 - 1 < m + 5 by omega, ↓reduceIte, Option.some.injEq,
      decide_eq_false_iff_not]
    omega
  · rw [toPad_length]; omega
  · rw [toPad_U0_get]; simp

theorem summ_U0 (m : ℕ) :
    summ (toPad (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0)) = sig m := by
  rw [toPad_U0, summ_false_cons, summ_false_cons, summ_false_cons, summ_rep_false,
    summ_false_cons, summ_nil, add_zero]

/-- **Cycles.** On the cycle $C_n$ ($n \ge 3$) the first player wins the misère domination game
exactly when $n = 4$, $n = 8$, or $n \ge 13$ with $n \equiv 1 \pmod 4$. -/
theorem cycle_firstPlayerWins_iff (n : ℕ) (hn : 3 ≤ n) :
    MoverWins (cycleGraph n) Finset.univ ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hc : MoverWins (cycleGraph (m + 3)) Finset.univ ↔
      ¬ MoverWins (cycleGraph (m + 3)) (Finset.univ \ closedNbhd (cycleGraph (m + 3)) 0) := by
    rw [moverWins_eq]
    constructor
    · rintro (h | ⟨v, -, hw⟩)
      · exact (h 0 (legal_self _ (Finset.mem_univ _))).elim
      · rwa [cycle_first_move] at hw
    · intro h
      exact Or.inr ⟨0, legal_self _ (Finset.mem_univ _), h⟩
  rw [hc, moverWins_congr _ (pathGraph (m + 3)) _ (cycle_path_agree m) _ subset_rfl,
    path_state _ (valid_U0 m), not_not, summ_U0, isP_single]
  omega

end MisereDominationGame
