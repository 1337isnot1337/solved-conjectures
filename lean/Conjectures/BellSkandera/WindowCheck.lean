import Conjectures.BellSkandera.Window
import Conjectures.BellSkandera.WindowData
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# Bell–Skandera: the shadow inequality in every ratio window

`window_large`: `minShadow (p + 1) n ≤ m` for a `Window` with `p ≥ 2` and ratio `q ≥ 839/1000`
(for `k = 1`: `q ≥ 1` and `p ≥ 10`). For `q ≥ 33/20` this is the discrete approximation
(`window_top`). Below, the cells of `brk` are treated by `cellChk` for `p ≥ colThr k` or
`k ≥ 25`, and, for the remaining pairs `(p, k)`, by the certificates of `WindowData.lean` or by
`cellChk` at the pair itself.

`window_terminal`: the remaining case `k = 1`, `3 ≤ p ≤ 9`, `q ≥ 1`, by a finite table.
-/

namespace BellSkandera

open Finset

/-- The loss used at rank `p`, in quarters. -/
def lossQ (p : ℕ) : ℕ := min (p + 1) 8

lemma approx_lossQ {p : ℕ} (hp : 2 ≤ p) : Approx p ((lossQ p : ℕ) / 4) := by
  unfold lossQ
  rcases le_total (p + 1) 8 with h | h
  · rw [min_eq_left h]; push_cast; exact approx_quarter p hp
  · rw [min_eq_right h]; norm_num; exact approx_const p (by omega)

/-! ### Large ratios -/

lemma top_prod {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    nProd false (lossQ p) k 1650 p ≤ dProd k 1650 p := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  by_cases h7 : p ≤ 7
  · rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
    interval_cases p <;> simp only [show lossQ 2 = 3 from rfl, show lossQ 3 = 4 from rfl,
      show lossQ 4 = 5 from rfl, show lossQ 5 = 6 from rfl, show lossQ 6 = 7 from rfl,
      show lossQ 7 = 8 from rfl, nProd, dProd, nm, dn, Bool.cond_false] <;> push_cast <;>
      ring_nf <;> positivity
  · have h8 : lossQ p = 8 := min_eq_right (by omega)
    rw [h8]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ p by omega)
    clear hp h7 h8
    induction e with
    | zero =>
      rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
      simp only [nProd, dProd, nm, dn, Bool.cond_false]
      push_cast; ring_nf; positivity
    | succ e ih =>
      refine Nat.mul_le_mul ih ?_
      simp only [Bool.cond_false, nm, dn, Nat.add_eq]
      omega

/-- Ratios at least `33/20`. -/
lemma window_top {p k m n : ℕ} {B q : ℝ} (w : Window p k m n B q) (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hq : 33 / 20 ≤ q) : minShadow (p + 1) n ≤ m := by
  have hl : (0 : ℝ) ≤ (lossQ p : ℕ) / 4 := by positivity
  refine w.approx (by omega) (approx_lossQ hp) hl (le_trans ?_ w.h1)
  refine mul_le_of_le_one_left (pow_nonneg w.hq.le _) ?_
  have hz : 0 < 1650 := by norm_num
  have h1 : ∏ i ∈ range p, fac k ((lossQ p : ℕ) / 4) q i ≤
      ∏ i ∈ range p, gfac false (lossQ p) k 1650 i := by
    refine prod_le_prod₀ (fun i _ => fac_nonneg hl w.hq) fun i _ => ?_
    exact fac_anti hl (by norm_num) (le_trans (by norm_num) hq)
  refine h1.trans ?_
  rw [prod_gfac _ _ _ _ hz, div_le_one (by exact_mod_cast dProd_pos hz p)]
  exact_mod_cast top_prod hp hk

/-! ### Cells -/

/-- Consecutive pairs of a list. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: pairs (b :: l)
  | _ => []

lemma exists_pair (l : List ℕ) : ∀ (a : ℕ) (x : ℝ), (a / 1000 : ℝ) ≤ x →
    x ≤ ((a :: l).getLast (by simp) : ℕ) / 1000 → l ≠ [] →
    ∃ c ∈ pairs (a :: l), (c.1 / 1000 : ℝ) ≤ x ∧ x ≤ c.2 / 1000 := by
  induction l with
  | nil => intro a x _ _ h; exact absurd rfl h
  | cons b l ih =>
    intro a x h1 h2 _
    by_cases h : x ≤ b / 1000
    · exact ⟨(a, b), by simp [pairs], h1, h⟩
    · push Not at h
      rcases l with _ | ⟨c, l⟩
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at h2; linarith
      · obtain ⟨c', hc', h3⟩ := ih b x h.le (by simpa using h2) (by simp)
        exact ⟨c', by rw [pairs]; exact List.mem_cons_of_mem _ hc', h3⟩

/-- Cells used for `k`: all cells, or those starting at `1` when `k = 1`. -/
def cellsOf (k : ℕ) : List (ℕ × ℕ) := pairs (bif k == 1 then brk.drop 10 else brk)

lemma exists_cell {k : ℕ} {q : ℝ} (h1 : 839 / 1000 ≤ q) (h1' : k = 1 → 1 ≤ q) (h2 : q ≤ 33 / 20) :
    ∃ c ∈ cellsOf k, (c.1 / 1000 : ℝ) ≤ q ∧ q ≤ c.2 / 1000 := by
  unfold cellsOf
  by_cases hk : k = 1
  · rw [show (k == 1) = true by simpa using hk]
    refine exists_pair _ 1000 q ?_ ?_ (by simp)
    · norm_num; exact h1' hk
    · simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num; linarith
  · rw [show (k == 1) = false by simpa using hk]
    refine exists_pair _ 839 q ?_ ?_ (by simp)
    · norm_num; linarith
    · simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num; linarith

/-! ### Kernel checks -/

/-- The checks for `k ≥ 25`. -/
theorem chk_k_ge : ((cellsOf 25).all fun c => cellChk true true 8 25 7 c &&
    (List.range 5).all fun i => cellChk true false (i + 3) 25 (i + 2) c) = true := by
  decide +kernel

/-- The checks for `k ≤ 24` and rank at least `colThr k`. -/
theorem chk_col : ((List.range 24).all fun i => (cellsOf (i + 1)).all fun c =>
    Nat.ble 7 (colThr.getD i 0) && cellChk false true 8 (i + 1) (colThr.getD i 0) c) = true := by
  decide +kernel

/-- The check of one entry of `linData`: each cell is covered by a certificate of the entry or by
`cellChk` at the pair itself. -/
def linEntry (k : ℕ) (e : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  Nat.beq (e.2.1 * k.factorial) ((e.1 + 1).ascFactorial k) &&
  (e.2.2.all fun t => Nat.ble 1 t.1 && Nat.ble 1 t.2.1 &&
    Nat.ble (psi t.1 t.2.1 (e.1 + 1) 0 0 1 0) t.2.2) &&
  (cellsOf k).all fun c => (e.2.2.any fun t => linChk e.1 k e.2.1 t.1 t.2.1 t.2.2 c) ||
    cellChk false false (lossQ e.1) k e.1 c

/-- The first rank with an entry in `linData`. -/
def firstRank (k : ℕ) : ℕ := bif k == 1 then 10 else 2

/-- The check of all entries of `linData` for `k = i + 1`. -/
def linOK (i : ℕ) : Bool := (linData.getD i []).all (linEntry (i + 1))

theorem chk_lin_one : linOK 0 = true := by decide +kernel
theorem chk_lin_two : linOK 1 = true := by decide +kernel
theorem chk_lin_three : linOK 2 = true := by decide +kernel
theorem chk_lin_four : linOK 3 = true := by decide +kernel
theorem chk_lin_mid : ((List.range' 4 8).all linOK) = true := by decide +kernel
theorem chk_lin_top : ((List.range' 12 12).all linOK) = true := by decide +kernel

/-- The checks for `k ≤ 24` and rank below `colThr k`. -/
theorem chk_lin {i : ℕ} (hi : i < 24) : linOK i = true := by
  by_cases h1 : i < 4
  · interval_cases i
    exacts [chk_lin_one, chk_lin_two, chk_lin_three, chk_lin_four]
  · by_cases h2 : i < 12
    · exact List.all_eq_true.1 chk_lin_mid i (List.mem_range'_1.2 (by omega))
    · exact List.all_eq_true.1 chk_lin_top i (List.mem_range'_1.2 (by omega))

/-- `linData` has an entry for every rank `p` with `firstRank k ≤ p < colThr k`. -/
theorem chk_cover : ((List.range 24).all fun i =>
    ((linData.getD i []).map Prod.fst ==
      List.range' (firstRank (i + 1)) (colThr.getD i 0 - firstRank (i + 1)))) = true := by
  decide +kernel

lemma window_cell_approx {pl ray : Bool} {L k0 p0 k p m n : ℕ} {B q : ℝ} {c : ℕ × ℕ}
    (w : Window p k m n B q) (hp2 : 2 ≤ p) (hL : L = lossQ p)
    (hc1 : (c.1 / 1000 : ℝ) ≤ q) (hc2 : q ≤ c.2 / 1000)
    (h : cellChk pl ray L k0 p0 c = true) (hp : p = p0 ∨ ray = true ∧ p0 ≤ p)
    (hk : k = k0 ∨ pl = true ∧ k0 ≤ k) : minShadow (p + 1) n ≤ m := by
  obtain ⟨h0, β, h1, h2⟩ := cellChk_sound h hp hk
  subst hL
  have : (0 : ℝ) < c.1 := by exact_mod_cast h0
  exact w.approx_cell (by omega) (approx_lossQ hp2) (by positivity) (by positivity) hc1 hc2 h1 h2

lemma linEntry_sound {k : ℕ} {e : ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : linEntry k e = true)
    {m n : ℕ} {B q : ℝ} (w : Window e.1 k m n B q) (hp : 2 ≤ e.1) {c : ℕ × ℕ}
    (hc : c ∈ cellsOf k) (hc0 : 0 < c.1) (hc1 : (c.1 / 1000 : ℝ) ≤ q) (hc2 : q ≤ c.2 / 1000) :
    minShadow (e.1 + 1) n ≤ m := by
  obtain ⟨p, U, ts⟩ := e
  simp only [linEntry, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hU, hts⟩, hcells⟩ := h
  have hU' : U = (p + k).choose p := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_comm] at hU
    rw [Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hU]
    exact (Nat.choose_symm_add).symm
  rcases hcells c hc with ⟨t, ht, h1⟩ | h1
  · obtain ⟨⟨ha, hb⟩, hP⟩ := hts t ht
    rw [hU'] at h1
    exact linChk_sound w (by omega) hb
      (fun n => (minShadow_psi (b := t.2.1) ha p n).trans (Nat.add_le_add_left hP _)) hc0 hc1 hc2 h1
  · exact window_cell_approx w hp rfl hc1 hc2 h1 (Or.inl rfl) (Or.inl rfl)

theorem cellsOf_pos : ((List.range 2).all fun i => (cellsOf (i + 1)).all fun c =>
    Nat.ble 1 c.1) = true := by decide +kernel

lemma cellsOf_eq {k : ℕ} (hk : k ≠ 1) : cellsOf k = cellsOf 2 := by
  unfold cellsOf; rw [show (k == 1) = false by simpa using hk]; rfl

/-- **The shadow inequality for all ratios `q ≥ 839/1000`** (for `k = 1`: `q ≥ 1`, `p ≥ 10`). -/
theorem window_large {p k m n : ℕ} {B q : ℝ} (w : Window p k m n B q) (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hq : 839 / 1000 ≤ q) (hk1 : k = 1 → 1 ≤ q ∧ 10 ≤ p) : minShadow (p + 1) n ≤ m := by
  rcases le_total (33 / 20) q with hq2 | hq2
  · exact window_top w hp hk hq2
  obtain ⟨c, hc, hc1, hc2⟩ := exists_cell (k := k) hq (fun h => (hk1 h).1) hq2
  by_cases h25 : 25 ≤ k
  · have h := chk_k_ge
    rw [List.all_eq_true] at h
    have h' := h c (by rwa [cellsOf_eq (by omega), ← cellsOf_eq (show k ≠ 1 by omega)])
    rw [Bool.and_eq_true, List.all_eq_true] at h'
    by_cases h7 : 7 ≤ p
    · exact window_cell_approx w hp (min_eq_right (by omega)).symm hc1 hc2 h'.1
        (Or.inr ⟨rfl, h7⟩) (Or.inr ⟨rfl, h25⟩)
    · have h2 := h'.2 (p - 2) (List.mem_range.2 (by omega))
      rw [show p - 2 + 3 = p + 1 by omega, show p - 2 + 2 = p by omega] at h2
      exact window_cell_approx w hp (min_eq_left (by omega)).symm hc1 hc2 h2 (Or.inl rfl)
        (Or.inr ⟨rfl, h25⟩)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i ∈ List.range 24 := List.mem_range.2 (by omega)
    have hcol := List.all_eq_true.1 (List.all_eq_true.1 chk_col i hi) c hc
    rw [Bool.and_eq_true, Nat.ble_eq] at hcol
    by_cases ht : colThr.getD i 0 ≤ p
    · exact window_cell_approx w hp (min_eq_right (by omega)).symm hc1 hc2 hcol.2
        (Or.inr ⟨rfl, ht⟩) (Or.inl rfl)
    · have hfr : firstRank (i + 1) ≤ p := by
        unfold firstRank
        by_cases h1 : i + 1 = 1
        · rw [show (i + 1 == 1) = true by simpa using h1]; exact (hk1 h1).2
        · rw [show (i + 1 == 1) = false by simpa using h1]; exact hp
      have hcov := List.all_eq_true.1 chk_cover i hi
      rw [beq_iff_eq] at hcov
      have hmem : p ∈ (linData.getD i []).map Prod.fst := by
        rw [hcov, List.mem_range'_1]; omega
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
      have hent := List.all_eq_true.1 (chk_lin (show i < 24 by omega)) e he
      have hc0 : 0 < c.1 := by
        have hpos := cellsOf_pos
        rw [List.all_eq_true] at hpos
        by_cases h1 : i = 0
        · subst h1
          exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (hpos 0 (by decide)) c hc)
        · refine Nat.le_of_ble_eq_true (List.all_eq_true.1 (hpos 1 (by decide)) c ?_)
          rwa [cellsOf_eq (by omega)] at hc
      exact linEntry_sound hent w hp hc hc0 hc1 hc2

/-! ### The terminal rank in degrees four to ten -/

/-- An upper bound for the shadow, following the cone construction. -/
def shTab : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | N + 1, h + 1, n =>
      bif Nat.ble n (N.choose (h + 1)) then shTab N (h + 1) n
      else N.choose h + shTab N h (n - N.choose (h + 1))

lemma minShadowOn_le_shTab : ∀ N h n, n ≤ N.choose h → minShadowOn N h n ≤ shTab N h n := by
  intro N
  induction N with
  | zero =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; exact Nat.zero_le _
    · have : n = 0 := by simpa using hn
      subst this; rw [minShadowOn_zero]; exact Nat.zero_le _
  | succ N ih =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; exact Nat.zero_le _
    rw [shTab]
    by_cases hs : n ≤ N.choose (h + 1)
    · rw [Nat.ble_eq_true_of_le hs]
      exact (minShadowOn_le_of_le (Nat.le_succ N) hs).trans (ih _ _ hs)
    · rw [show Nat.ble n (N.choose (h + 1)) = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact hs]
      push Not at hs
      obtain ⟨u, rfl⟩ : ∃ u, n = N.choose (h + 1) + u := ⟨n - N.choose (h + 1), by omega⟩
      have hu : u ≤ N.choose h := by have := Nat.choose_succ_succ' N h; omega
      rw [Nat.add_sub_cancel_left]
      exact (minShadowOn_cone hu).trans (Nat.add_le_add_left (ih _ _ hu) _)

/-- Number of values of `n` in the table for `p = i + 3`. -/
def termBound : List ℕ := [6, 10, 17, 29, 48, 62, 79]

/-- For each `n` in the table, `m = shTab - 1` violates one of the three coefficient bounds. -/
theorem chk_term : ((List.range 7).all fun i => (List.range (termBound.getD i 0 + 1)).all fun n =>
    Nat.ble n ((i + 7).choose (i + 4)) &&
    (Nat.beq n 0 || (fun p m =>
      Nat.blt (m ^ (p + 1)) ((p + 1) ^ (p + 1) * n ^ p) ||
      Nat.blt (50 * m ^ p) (87 * (p + 1) ^ p * n ^ (p - 1)) ||
      Nat.blt (500 ^ (p + 1) * (m + (p + 1) * n) ^ (p + 1)) ((1159 * (p + 1)) ^ (p + 1) * n ^ p))
      (i + 3) (shTab (i + 7) (i + 4) n - 1))) = true := by
  decide +kernel

/-- The case `k = 1`, `3 ≤ p ≤ 9`. -/
theorem window_terminal {p m n : ℕ} {B q : ℝ} (w : Window p 1 m n B q) (hp : 3 ≤ p) (hp9 : p ≤ 9)
    (hq : 1 ≤ q) : minShadow (p + 1) n ≤ m := by
  rcases le_total (33 / 20) q with hq2 | hq2
  · exact window_top w (by omega) le_rfl hq2
  have hl : (0 : ℝ) ≤ (lossQ p : ℕ) / 4 := by positivity
  by_cases hB : (∏ i ∈ range p, fac 1 ((lossQ p : ℕ) / 4) q i) * q ^ p ≤ B
  · exact w.approx (by omega) (approx_lossQ (by omega)) hl hB
  push Not at hB
  have hq0 := w.hq
  have hB0 := w.hB
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hmB : (m : ℝ) = B * (p + 1) := by
    have := w.hm; rw [Nat.choose_succ_self_right] at this; push_cast at this; exact this
  have hnB : (n : ℝ) = q * B := by
    have := w.hn; rw [hmB] at this; push_cast at this
    refine mul_left_cancel₀ hp1.ne' ?_
    linarith
  -- the range of `n`
  have hprod : (∏ i ∈ range p, fac 1 ((lossQ p : ℕ) / 4) q i) * q ^ p ≤
      ∏ i ∈ range p, ((33 / 20 : ℝ) + (lossQ p : ℕ) / 4 + (i + 1)) / (1 + (i + 1)) := by
    rw [show q ^ p = ∏ i ∈ range p, q by simp, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (fac_nonneg hl hq0) hq0.le) fun i _ => ?_
    have : fac 1 ((lossQ p : ℕ) / 4) q i * q = (q + (lossQ p : ℕ) / 4 + (i + 1)) / (1 + (i + 1)) := by
      unfold fac; push_cast; field_simp
    rw [this]; gcongr
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 3 := ⟨p - 3, by omega⟩
  have hi : i < 7 := by omega
  have hnN : n ≤ termBound.getD i 0 := by
    have h1 : (n : ℝ) < 33 / 20 *
        ∏ j ∈ range (i + 3), ((33 / 20 : ℝ) + (lossQ (i + 3) : ℕ) / 4 + (j + 1)) / (1 + (j + 1)) := by
      rw [hnB]
      calc q * B < q * _ := mul_lt_mul_of_pos_left (hB.trans_le hprod) hq0
        _ ≤ _ := mul_le_mul_of_nonneg_right hq2 (prod_nonneg fun j _ => by positivity)
    have h2 : (n : ℝ) < (termBound.getD i 0 : ℕ) + 1 := by
      refine h1.trans_le ?_
      clear * - hi
      interval_cases i <;> simp [lossQ, termBound, prod_range_succ] <;> norm_num
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : 0 < q * B := by positivity
    rw [← hnB] at this; simp at this
  have hchk := List.all_eq_true.1 (List.all_eq_true.1 chk_term i (List.mem_range.2 hi)) n
    (List.mem_range.2 (Nat.lt_succ_of_le hnN))
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq, hn0, false_or,
    Nat.blt_eq] at hchk
  obtain ⟨hsz, hchk⟩ := hchk
  have hS := (minShadow_le_minShadowOn hsz).trans (minShadowOn_le_shTab _ _ _ hsz)
  by_contra hcon
  push Not at hcon
  have hmS : m ≤ shTab (i + 7) (i + 4) n - 1 := by
    have : m < shTab (i + 7) (i + 4) n := lt_of_lt_of_le hcon hS
    omega
  set M := shTab (i + 7) (i + 4) n - 1
  -- the three coefficient bounds in integers
  have b1 : (i + 3 + 1) ^ (i + 3 + 1) * n ^ (i + 3) ≤ m ^ (i + 3 + 1) := by
    have h : (((i + 3 + 1) ^ (i + 3 + 1) * n ^ (i + 3) : ℕ) : ℝ) ≤ ((m ^ (i + 3 + 1) : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right w.h1 (pow_nonneg hB0.le (i + 3))
      have h2 : ((n : ℝ)) ^ (i + 3) ≤ B ^ (i + 3 + 1) := by
        rw [hnB, mul_pow, pow_succ' B (i + 3)]; exact h1
      push_cast at hmB ⊢
      rw [hmB, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact_mod_cast h
  have b2 : 87 * (i + 3 + 1) ^ (i + 3) * n ^ (i + 3 - 1) ≤ 50 * m ^ (i + 3) := by
    have h : ((87 * (i + 3 + 1) ^ (i + 3) * n ^ (i + 2) : ℕ) : ℝ) ≤ ((50 * m ^ (i + 3) : ℕ) : ℝ) := by
      have h0 : 87 / 50 * q ^ (i + 2) ≤ B := by
        refine le_of_mul_le_mul_right ?_ hq0
        have := w.h2
        rw [pow_succ] at this; linarith
      have h1 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hB0.le (i + 2))
      have h2 : 87 * (n : ℝ) ^ (i + 2) ≤ 50 * B ^ (i + 3) := by
        rw [hnB, mul_pow, show i + 3 = i + 2 + 1 by omega, pow_succ B (i + 2)]; linarith
      push_cast at hmB ⊢
      rw [hmB, mul_pow]
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ ((i : ℝ) + 3 + 1) ^ (i + 3) by positivity)
      linarith
    exact_mod_cast h
  have b3 : (1159 * (i + 3 + 1)) ^ (i + 3 + 1) * n ^ (i + 3) ≤
      500 ^ (i + 3 + 1) * (m + (i + 3 + 1) * n) ^ (i + 3 + 1) := by
    have h : (((1159 * (i + 3 + 1)) ^ (i + 3 + 1) * n ^ (i + 3) : ℕ) : ℝ) ≤
        ((500 ^ (i + 3 + 1) * (m + (i + 3 + 1) * n) ^ (i + 3 + 1) : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right w.h3 (pow_nonneg hB0.le (i + 3))
      have h2 : (1159 / 500 : ℝ) ^ (i + 3 + 1) * (n : ℝ) ^ (i + 3) ≤ (B + n) ^ (i + 3 + 1) := by
        have e : B + n = B * (1 + q) := by rw [hnB]; ring
        rw [e, mul_pow, hnB, mul_pow, pow_succ' B (i + 3)]; linarith
      push_cast at hmB ⊢
      have e2 : B * ((i : ℝ) + 3 + 1) + (i + 3 + 1) * n = (i + 3 + 1) * (B + n) := by ring
      rw [hmB, e2, mul_pow, mul_pow]
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_right h2
        (show (0 : ℝ) ≤ ((i : ℝ) + 3 + 1) ^ (i + 3 + 1) by positivity)
      linarith
    exact_mod_cast h
  rcases hchk with (h | h) | h
  · exact absurd (b1.trans (Nat.pow_le_pow_left hmS _)) (not_le.2 h)
  · exact absurd (b2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmS _))) (not_le.2 h)
  · exact absurd (b3.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hmS _) _))) (not_le.2 h)

end BellSkandera
