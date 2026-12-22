import Conjectures.MisereDominationGame.Game
import Conjectures.MisereDominationGame.Runs
import Conjectures.MisereDominationGame.Arith

/-! # The misère domination game on paths -/

namespace MisereDominationGame

open SimpleGraph

/-- Padded Boolean encoding of an undominated set of the path on `Fin n`:
entry `j` is `true` iff vertex `j - 1` is undominated (entries `0` and `n + 1` are sentinels). -/
def toPad {n : ℕ} (U : Finset (Fin n)) : List Bool :=
  List.ofFn (fun j : Fin (n + 2) => decide (∃ i ∈ U, i.val + 1 = j.val))

theorem toPad_length {n : ℕ} (U : Finset (Fin n)) : (toPad U).length = n + 2 := by
  simp [toPad]

theorem toPad_get {n : ℕ} (U : Finset (Fin n)) (j : ℕ) :
    (toPad U)[j]? = if j < n + 2 then some (decide (∃ i ∈ U, i.val + 1 = j)) else none := by
  simp only [toPad, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem mem_closedNbhd_path {n : ℕ} (v w : Fin n) :
    w ∈ closedNbhd (pathGraph n) v ↔ v.val ≤ w.val + 1 ∧ w.val ≤ v.val + 1 := by
  rw [mem_closedNbhd, pathGraph_adj, Fin.ext_iff]; omega

theorem split3 {α : Type*} (l : List α) (v : ℕ) (h : v + 3 ≤ l.length) :
    ∃ A a b c B, l = A ++ [a, b, c] ++ B ∧ A.length = v := by
  induction v generalizing l with
  | zero =>
    match l, h with
    | a :: b :: c :: B, _ => exact ⟨[], a, b, c, B, rfl, rfl⟩
  | succ v ih =>
    match l, h with
    | x :: l, h =>
      obtain ⟨A, a, b, c, B, rfl, hA⟩ := ih l (by simp at h; omega)
      exact ⟨x :: A, a, b, c, B, rfl, by simp [hA]⟩

theorem entry_of_split {l A B : List Bool} {a b c : Bool} (hp : l = A ++ [a, b, c] ++ B) :
    l[A.length]? = some a ∧ l[A.length + 1]? = some b ∧ l[A.length + 2]? = some c := by
  subst hp; simp

/-- The effect of playing vertex `v` of the path on the padded encoding: it clears the
window of three entries starting at position `v`, and it is legal iff the window has an
undominated entry. -/
theorem key {n : ℕ} (U : Finset (Fin n)) (v : Fin n) (A B : List Bool) (a b c : Bool)
    (hp : toPad U = A ++ [a, b, c] ++ B) (hA : A.length = v.val) :
    toPad (U \ closedNbhd (pathGraph n) v) = A ++ [false, false, false] ++ B ∧
      ((closedNbhd (pathGraph n) v ∩ U).Nonempty ↔ (a = true ∨ b = true ∨ c = true)) := by
  have hlen := congrArg List.length hp
  simp only [toPad_length, List.length_append, List.length_cons, List.length_nil] at hlen
  constructor
  · apply List.ext_getElem?
    intro j
    rw [clear_get A B a b c j, ← hp, toPad_get, toPad_get]
    split_ifs with h1 h2 h2
    · simp only [Option.some.injEq, decide_eq_false_iff_not, not_exists, not_and]
      intro i hi hij
      rw [Finset.mem_sdiff, mem_closedNbhd_path] at hi
      exact hi.2 ⟨by omega, by omega⟩
    · simp only [Option.some.injEq, decide_eq_decide]
      constructor
      · rintro ⟨i, hi, hij⟩; exact ⟨i, (Finset.mem_sdiff.1 hi).1, hij⟩
      · rintro ⟨i, hi, hij⟩
        refine ⟨i, Finset.mem_sdiff.2 ⟨hi, ?_⟩, hij⟩
        rw [mem_closedNbhd_path]; omega
    · omega
    · rfl
  · obtain ⟨ea, eb, ec⟩ := entry_of_split hp
    rw [toPad_get] at ea eb ec
    simp only [show A.length < n + 2 by omega, show A.length + 1 < n + 2 by omega,
      show A.length + 2 < n + 2 by omega, ↓reduceIte, Option.some.injEq] at ea eb ec
    rw [← ea, ← eb, ← ec]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter, mem_closedNbhd_path] at hi
      have : i.val + 1 = A.length ∨ i.val + 1 = A.length + 1 ∨ i.val + 1 = A.length + 2 := by
        omega
      rcases this with h | h | h
      · exact Or.inl ⟨i, hi.2, h⟩
      · exact Or.inr (Or.inl ⟨i, hi.2, h⟩)
      · exact Or.inr (Or.inr ⟨i, hi.2, h⟩)
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;>
        exact ⟨i, Finset.mem_inter.2 ⟨(mem_closedNbhd_path v i).2 (by omega), hi⟩⟩

/-! ## Token counts -/

theorem lsum_S (L : List ℕ) : (lsum L).S = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, sig_S]

theorem runsAux_sum (l : List Bool) (k : ℕ) : (runsAux l k).sum = k + l.count true := by
  induction l generalizing k with
  | nil => simp [runsAux]
  | cons x l ih => cases x <;> simp [runsAux, ih]; omega

theorem summ_S (l : List Bool) : (summ l).S = l.count true := by
  simp [summ, lsum_S, runs, runsAux_sum]

theorem K_le_S (s : Multiset ℕ) : (msum s).K ≤ (msum s).S :=
  msum_induct (fun t => t.K ≤ t.S) (by simp) (fun a b ha hb => by simp; omega) s
    (fun x _ => by have := sig_SC x; simp only [SC, sig_S] at *; omega)

theorem summ_S_ne {l : List Bool} (h : isP (summ l)) : (summ l).S ≠ 0 := by
  have := K_le_S (runs l : Multiset ℕ)
  simp only [summ, lsum_eq_msum, isP, PN] at h ⊢
  omega

theorem toPad_true {n : ℕ} (U : Finset (Fin n)) : true ∈ toPad U ↔ U.Nonempty := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [toPad_get] at hj
    split_ifs at hj
    simp only [Option.some.injEq, decide_eq_true_eq] at hj
    obtain ⟨i, hi, -⟩ := hj
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i.val + 1, ?_⟩
    rw [toPad_get]
    simp only [show i.val + 1 < n + 2 by omega, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
    exact ⟨i, hi, rfl⟩

theorem summ_toPad_S {n : ℕ} (U : Finset (Fin n)) : (summ (toPad U)).S ≠ 0 ↔ U.Nonempty := by
  rw [summ_S, ← toPad_true, ← List.count_pos_iff]; omega

/-! ## Outcome of every reachable path position -/

/-- For every path state whose padded encoding is valid (a disjoint union of bordered runs
separated by gaps of length at least two), the player to move wins exactly when the
heap formula says the position is not a P-position. -/
theorem path_state {n : ℕ} (U : Finset (Fin n)) (hv : Valid (toPad U)) :
    MoverWins (pathGraph n) U ↔ ¬ isP (summ (toPad U)) := by
  refine bisim (pathGraph n) (fun U => Valid (toPad U)) (fun U => isP (summ (toPad U)))
    ?_ ?_ ?_ U hv
  · intro U hR hΦ v hv
    obtain ⟨A, a, b, c, B, hp, hA⟩ := split3 (toPad U) v.val (by rw [toPad_length]; omega)
    obtain ⟨hk, hleg⟩ := key U v A B a b c hp hA
    have hR' := hR
    rw [hp] at hR'
    simp only [hk]
    refine ⟨valid_clear hR', ?_⟩
    have hT : ¬ (a = true ∧ b = false ∧ c = true) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact noTFT_contra hR'.1
    obtain ⟨h, r, C, hr, hC, hS⟩ := move_heap A B a b c (hleg.1 hv) hT
    rw [hS]
    apply HA h r C _ hC
    rw [← hr, ← lsum_eq_msum, ← summ_eq_lsum, ← hp]
    exact hΦ
  · intro U _ hΦ
    obtain ⟨u, hu⟩ := (summ_toPad_S U).1 (summ_S_ne hΦ)
    exact ⟨u, legal_self _ hu⟩
  · rintro U hR hΦ ⟨v, hv⟩
    have hne : U.Nonempty := by
      obtain ⟨x, hx⟩ := hv; exact ⟨x, (Finset.mem_inter.1 hx).2⟩
    have hS := (summ_toPad_S U).2 hne
    rw [summ_eq_lsum, lsum_eq_msum] at hΦ hS
    obtain ⟨h, r, C, hr, hC, hP⟩ := HB _ hΦ hS
    obtain ⟨A, a, b, c, B, hp, hleg, hsum⟩ := realize (toPad U) hR h r C hr hC
    have hlen := congrArg List.length hp
    simp only [toPad_length, List.length_append, List.length_cons, List.length_nil] at hlen
    obtain ⟨hk, hleg'⟩ := key U ⟨A.length, by omega⟩ A B a b c hp rfl
    refine ⟨⟨A.length, by omega⟩, hleg'.2 hleg, ?_, ?_⟩
    · simp only [hk]; rw [hp] at hR; exact valid_clear hR
    · simp only [hk, hsum]; exact hP

/-! ## The untouched path -/

theorem toPad_univ (n : ℕ) :
    toPad (Finset.univ : Finset (Fin n)) = false :: (List.replicate n true ++ [false]) := by
  apply List.ext_getElem?
  intro j
  rw [toPad_get]
  rcases j with _ | j
  · simp
  · simp only [List.getElem?_cons_succ]
    by_cases hj : j < n
    · rw [List.getElem?_append_left (by simpa using hj)]
      simp only [show j + 1 < n + 2 by omega, ↓reduceIte, Finset.mem_univ, true_and,
        List.getElem?_replicate, hj, Option.some.injEq, decide_eq_true_eq]
      exact ⟨⟨j, hj⟩, rfl⟩
    · rw [List.getElem?_append_right (by simpa using hj)]
      by_cases hj' : j = n
      · subst hj'
        simp only [show j + 1 < j + 2 by omega, ↓reduceIte, Finset.mem_univ, true_and,
          List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          decide_eq_false_iff_not, not_exists]
        intro i hi; omega
      · simp only [show ¬ j + 1 < n + 2 by omega, ↓reduceIte, List.length_replicate]
        rw [List.getElem?_eq_none (by simp; omega)]

theorem pre_univ (n : ℕ) :
    NoTFT (toPad (Finset.univ : Finset (Fin n))) ∧
      (toPad (Finset.univ : Finset (Fin n))).head? = some false ∧
      (toPad (Finset.univ : Finset (Fin n))).getLast? = some false := by
  refine ⟨?_, by simp [toPad_univ], by rw [toPad_univ, ← List.cons_append, List.getLast?_concat]⟩
  intro i ⟨h1, h2, h3⟩
  rw [toPad_get] at h1 h2 h3
  split_ifs at h1 h2 h3 with c1 c2 c3; simp at h1 h2 h3
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h3
  have := h2 ⟨i, by omega⟩
  simp at this

theorem child_of {n : ℕ} (v : Fin n) (A B : List Bool) (a b c : Bool)
    (hp : toPad (Finset.univ : Finset (Fin n)) = A ++ [a, b, c] ++ B) (hA : A.length = v.val) :
    Valid (toPad (Finset.univ \ closedNbhd (pathGraph n) v)) ∧
      toPad (Finset.univ \ closedNbhd (pathGraph n) v) = A ++ [false, false, false] ++ B := by
  obtain ⟨hk, -⟩ := key Finset.univ v A B a b c hp hA
  obtain ⟨hT, hh, hl⟩ := pre_univ n
  rw [hp] at hT hh hl
  rw [hk]
  exact ⟨valid_clear' hT hh hl, rfl⟩

/-- Summary of the position after the first move at `v` on the untouched path. -/
theorem path_child (n : ℕ) (v : Fin n) :
    (Valid (toPad (Finset.univ \ closedNbhd (pathGraph n) v))) ∧
    summ (toPad (Finset.univ \ closedNbhd (pathGraph n) v)) =
      if v.val = 0 ∨ v.val + 1 = n then sig (n - 2) else sig (v.val - 1) + sig (n - 2 - v.val) := by
  have hv := v.isLt
  by_cases h0 : v.val = 0
  · simp only [show v.val = 0 ∨ v.val + 1 = n from Or.inl h0, ↓reduceIte]
    by_cases h1 : n = 1
    · subst h1
      obtain ⟨hval, heq⟩ := child_of v [] [] false true false (by rw [toPad_univ]; rfl)
        (by simp only [List.length_nil]; omega)
      refine ⟨hval, ?_⟩
      rw [heq]; simp [summ_false_cons, summ_nil, sig_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨hval, heq⟩ := child_of v [] (List.replicate m true ++ [false]) false true true
        (by rw [toPad_univ]; simp [List.replicate_succ]) (by simp only [List.length_nil]; omega)
      refine ⟨hval, ?_⟩
      rw [heq]
      simp only [List.nil_append, List.cons_append, summ_false_cons, Nat.add_sub_cancel]
      rw [summ_rep_false, summ_nil, add_zero]
  · by_cases hlast : v.val + 1 = n
    · simp only [show v.val = 0 ∨ v.val + 1 = n from Or.inr hlast, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, v.val = k + 1 := ⟨v.val - 1, by omega⟩
      obtain ⟨hval, heq⟩ := child_of v (false :: List.replicate k true) [] true true false
        (by rw [toPad_univ, ← hlast, hk]; simp [List.replicate_succ'])
        (by simp [hk])
      refine ⟨hval, ?_⟩
      rw [heq]
      have e : false :: List.replicate k true ++ [false, false, false] ++ [] =
          false :: (List.replicate k true ++ false :: [false, false]) := by simp
      rw [e, summ_false_cons, summ_rep_false, summ_false_cons, summ_false_cons, summ_nil,
        add_zero]
      congr 1; omega
    · simp only [show ¬ (v.val = 0 ∨ v.val + 1 = n) by omega, ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, v.val = a + 1 := ⟨v.val - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, n = a + 3 + b := ⟨n - a - 3, by omega⟩
      obtain ⟨hval, heq⟩ := child_of v (false :: List.replicate a true) (List.replicate b true ++ [false])
        true true true (by rw [toPad_univ, hb]; simp [List.replicate_add]) (by simp [ha])
      refine ⟨hval, ?_⟩
      rw [heq]
      have e : false :: List.replicate a true ++ [false, false, false] ++
          (List.replicate b true ++ [false]) =
          false :: (List.replicate a true ++ false :: (false :: false ::
            (List.replicate b true ++ false :: []))) := by simp
      rw [e, summ_false_cons, summ_rep_false, summ_false_cons, summ_false_cons, summ_rep_false,
        summ_nil, add_zero]
      congr 2 <;> omega

theorem child_lose {n : ℕ} (v : Fin n) :
    ¬ MoverWins (pathGraph n) (Finset.univ \ closedNbhd (pathGraph n) v) ↔
      isP (if v.val = 0 ∨ v.val + 1 = n then sig (n - 2)
        else sig (v.val - 1) + sig (n - 2 - v.val)) := by
  obtain ⟨hval, hs⟩ := path_child n v
  rw [path_state _ hval, hs, not_not]

/-- **Paths.** On the path $P_n$ ($n \ge 1$) the first player wins the misère domination game
exactly when $n \ne 1, 5$ and $n \not\equiv 2 \pmod 4$. -/
theorem path_firstPlayerWins_iff (n : ℕ) (hn : 1 ≤ n) :
    MoverWins (pathGraph n) Finset.univ ↔ ¬ (n = 1 ∨ n = 5 ∨ n % 4 = 2) := by
  rw [moverWins_eq]
  constructor
  · rintro (h | ⟨v, -, hw⟩) hbad
    · exact h ⟨0, by omega⟩ (legal_self _ (Finset.mem_univ _))
    · rw [child_lose] at hw
      have hv := v.isLt
      split_ifs at hw with hc
      · exact path_no_endpoint n hbad hw
      · exact path_no_split n (v.val - 1) (n - 2 - v.val) hbad (by omega) hw
  · intro hgood
    right
    rcases path_witness n hn hgood with h | ⟨a, b, hab, h⟩
    · refine ⟨⟨0, by omega⟩, legal_self _ (Finset.mem_univ _), ?_⟩
      rw [child_lose]
      simp only [true_or, ↓reduceIte]
      exact h
    · refine ⟨⟨a + 1, by omega⟩, legal_self _ (Finset.mem_univ _), ?_⟩
      rw [child_lose]
      simp only [show ¬ (a + 1 = 0 ∨ a + 1 + 1 = n) by omega, ↓reduceIte,
        show a + 1 - 1 = a by omega, show n - 2 - (a + 1) = b by omega]
      exact h

end MisereDominationGame
