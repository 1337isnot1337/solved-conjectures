import Conjectures.LatinSquareSymbolCoverage.Rectangle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prescribed number of rows, and square submatrices

`ASPECT.md` (`b_n(a)`), the two bounds on `s(n)` of `RECTANGLES.md` and `ASPECT.md`, and the
examples in `MISSING.md`.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter
open scoped Topology

variable {n : ℕ}

lemma missed_antitone {L : Square n} {X X' Y Y' : Finset (Fin n)} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    missed L X' Y' ≤ missed L X Y :=
  card_le_card (sdiff_subset_sdiff subset_rfl (symbols_mono hX hY))

lemma symbols_univ {L : Square n} (hL : IsLatin L) :
    symbols L univ univ = univ := by
  refine eq_univ_iff_forall.2 fun z => ?_
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (hL.row z) z
  exact mem_symbols.2 ⟨z, mem_univ _, j, mem_univ _, hj⟩

/-- `b_n(a) ≤ b` once every square has `a × b` covers. -/
lemma colNumber_le {a b : ℕ} (h : ∀ L : Square n, IsLatin L →
    ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ symbols L X Y = univ) :
    colNumber n a ≤ b :=
  Nat.sInf_le h

/-- If some square has no `a × b` cover, then `b < b_n(a)`. -/
lemma lt_colNumber {a b : ℕ} (hb : b ≤ n) {L : Square n} (hL : IsLatin L)
    (hmiss : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → symbols L X Y ≠ univ)
    {b' : ℕ} (hex : ∀ L : Square n, IsLatin L →
      ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b' ∧ symbols L X Y = univ) :
    b < colNumber n a := by
  by_contra h
  push Not at h
  have hmem := Nat.sInf_mem (s := {b | ∀ L : Square n, IsLatin L →
    ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ symbols L X Y = univ}) ⟨b', hex⟩
  obtain ⟨X, Y, hX, hY, hc⟩ := hmem L hL
  change Y.card = colNumber n a at hY
  obtain ⟨Y', h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ Y) (hY.le.trans h)
    (by simpa using hb)
  exact hmiss X Y' hX h2 (univ_subset_iff.1 (hc ▸ symbols_mono subset_rfl h1))

/-! ## The aspect corollary -/

/-- `b_n(a) ≤ q log a + q + 1` for `q = n/a`, when few rows are prescribed. -/
lemma exists_cover_few_rows {a : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
    (hfit : (n : ℝ) / a * Real.log a + n / a + 1 ≤ n) :
    ∃ b : ℕ, (b : ℝ) ≤ (n : ℝ) / a * Real.log a + n / a + 1 ∧
      ∀ L : Square n, IsLatin L →
        ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ symbols L X Y = univ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set q : ℝ := (n : ℝ) / a with hq
  have hq0 : 0 < q := div_pos hn' ha'
  have hloga : 0 ≤ Real.log a := Real.log_natCast_nonneg _
  set b0 : ℕ := ⌈q * Real.log a⌉₊ with hb0
  set m : ℕ := ⌊q⌋₊ with hm
  have h1 : (b0 : ℝ) < q * Real.log a + 1 := Nat.ceil_lt_add_one (mul_nonneg hq0.le hloga)
  have h2 : (m : ℝ) ≤ q := Nat.floor_le hq0.le
  have hsum : ((b0 + m : ℕ) : ℝ) ≤ q * Real.log a + q + 1 := by push_cast; linarith
  have hbn : b0 + m ≤ n := by exact_mod_cast hsum.trans hfit
  refine ⟨b0 + m, hsum, fun L hL => ?_⟩
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a)
    (by simpa using han)
  obtain ⟨Y, hY, hmiss⟩ := exists_columns_missed_le hL X (b := b0) (by omega)
  rw [hX] at hmiss
  have hmq : missed L X Y ≤ m := by
    refine Nat.le_floor (hmiss.trans ?_)
    have h3 : Real.exp (-((a : ℝ) * b0 / n)) ≤ 1 / a := by
      have h4 : Real.log a ≤ (a : ℝ) * b0 / n := by
        rw [le_div_iff₀ hn']
        have h5 := mul_le_mul_of_nonneg_left (Nat.le_ceil (q * Real.log a)) ha'.le
        rw [← hb0] at h5
        have e : (a : ℝ) * (q * Real.log a) = Real.log a * n := by rw [hq]; field_simp
        linarith
      refine (Real.exp_le_exp.2 (neg_le_neg h4)).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log ha', one_div]
    refine (mul_le_mul_of_nonneg_left h3 hn'.le).trans_eq ?_
    rw [hq, mul_one_div]
  obtain ⟨Y', -, hcard, hcov⟩ := exists_columns_cover hL (card_pos.1 (hX ▸ ha)) Y
  exact exists_card_eq_cover hcov hX.le han (hcard.trans (by omega)) hbn

/-- `b_n(a) ≤ (n/a₀) log (q log q) + 1` when many rows are prescribed, `a₀` of them used first. -/
lemma exists_cover_many_rows {a m : ℕ} (hm : m < a) (han : a ≤ n) {q : ℝ} (hq : q = (n : ℝ) / a)
    (hlq : 1 ≤ Real.log q) (hmq : (a : ℝ) / Real.log q ≤ m)
    (hfit : (n : ℝ) / (a - m : ℕ) * Real.log (q * Real.log q) + 1 ≤ n) :
    ∃ b : ℕ, (b : ℝ) ≤ (n : ℝ) / (a - m : ℕ) * Real.log (q * Real.log q) + 1 ∧
      ∀ L : Square n, IsLatin L →
        ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ symbols L X Y = univ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq0 : 0 < q := hq ▸ div_pos hn' ha'
  have hq1 : 1 < q := (Real.log_pos_iff hq0.le).1 (by linarith)
  have hqlq : 1 < q * Real.log q := one_lt_mul_of_lt_of_le hq1 hlq
  have hlog : 0 < Real.log (q * Real.log q) := Real.log_pos hqlq
  set a0 : ℕ := a - m with ha0
  have ha00 : (0 : ℝ) < a0 := by exact_mod_cast (show 0 < a0 by omega)
  set b0 : ℕ := ⌈(n : ℝ) / a0 * Real.log (q * Real.log q)⌉₊ with hb0
  have h1 : (b0 : ℝ) < (n : ℝ) / a0 * Real.log (q * Real.log q) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog.le)
  have hbn : b0 ≤ n := by exact_mod_cast h1.le.trans hfit
  have hb1 : 0 < b0 := Nat.ceil_pos.2 (mul_pos (div_pos hn' ha00) hlog)
  refine ⟨b0, h1.le, fun L hL => ?_⟩
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a0)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨Y, hY, hmiss⟩ := exists_columns_missed_le hL X (b := b0) hbn
  rw [hX] at hmiss
  have hmm : missed L X Y ≤ m := by
    have h2 : (missed L X Y : ℝ) ≤ (a : ℝ) / Real.log q := by
      refine hmiss.trans ?_
      have h3 : Real.exp (-((a0 : ℝ) * b0 / n)) ≤ 1 / (q * Real.log q) := by
        have h4 : Real.log (q * Real.log q) ≤ (a0 : ℝ) * b0 / n := by
          rw [le_div_iff₀ hn']
          have h5 := mul_le_mul_of_nonneg_left
            (Nat.le_ceil ((n : ℝ) / a0 * Real.log (q * Real.log q))) ha00.le
          rw [← hb0] at h5
          have e : (a0 : ℝ) * ((n : ℝ) / a0 * Real.log (q * Real.log q))
              = Real.log (q * Real.log q) * n := by field_simp
          linarith
        refine (Real.exp_le_exp.2 (neg_le_neg h4)).trans_eq ?_
        rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
      refine (mul_le_mul_of_nonneg_left h3 hn'.le).trans_eq ?_
      have : (n : ℝ) = q * a := by rw [hq, div_mul_cancel₀ _ ha'.ne']
      rw [this]
      field_simp
    exact_mod_cast h2.trans hmq
  have hYne : Y.Nonempty := card_pos.1 (by omega)
  obtain ⟨X', -, hcard, hcov⟩ := exists_rows_cover hL X hYne
  exact exists_card_eq_cover hcov (hcard.trans (by omega)) han hY.le hbn

/-- **The prescribed-rows corollary, uniform form** (`ASPECT.md`): with `q = n/a` and
`h = min a q`, `log h - 3 log log h < a b_n(a) / n ≤ log h + log log h + 9` once `a` and `q`
are both large. -/
theorem colNumber_bounds : ∃ H0 : ℝ, ∀ n a : ℕ, H0 ≤ (a : ℝ) → H0 ≤ (n : ℝ) / a →
    let h := min (a : ℝ) ((n : ℝ) / a)
    Real.log h - 3 * Real.log (Real.log h) < (a : ℝ) * colNumber n a / n ∧
      (a : ℝ) * colNumber n a / n ≤ Real.log h + Real.log (Real.log h) + 9 := by
  obtain ⟨c, hc, hev⟩ := M_lower (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- all the largeness conditions on `x = a` or `x = n/a`
  have large : ∀ᶠ x : ℝ in atTop, max 16 (N : ℝ) ≤ x ∧ 1 / c ≤ x ∧ 8 ≤ Real.log x ∧
      12 / c ≤ Real.log x ∧ Real.log x ≤ c * x ∧ 8 * Real.log x ≤ x ∧
      3 * Real.log (Real.log x) + 1 ≤ Real.log x := by
    have hlo := Real.isLittleO_log_id_atTop
    have h1 := hlo.bound (show (0 : ℝ) < min c (1 / 8) from lt_min hc (by norm_num))
    have h2 := (hlo.comp_tendsto Real.tendsto_log_atTop).bound (show (0 : ℝ) < 1 / 6 by norm_num)
    filter_upwards [eventually_ge_atTop (max 16 (N : ℝ)), eventually_ge_atTop (1 / c),
      Real.tendsto_log_atTop.eventually_ge_atTop 8,
      Real.tendsto_log_atTop.eventually_ge_atTop (12 / c), h1, h2] with x a1 a2 a3 a4 a5 a6
    have hx : 0 ≤ x := le_trans (le_trans (by norm_num) (le_max_left _ _)) a1
    have hlx : 0 ≤ Real.log x := by linarith
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hlx] at a5
    simp only [Function.comp_apply, id, Real.norm_eq_abs, abs_of_nonneg hlx] at a6
    have hllx : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hllx] at a6
    have b1 := mul_le_mul_of_nonneg_right (min_le_left c (1 / 8)) hx
    have b2 := mul_le_mul_of_nonneg_right (min_le_right c (1 / 8)) hx
    refine ⟨a1, a2, a3, a4, a5.trans b1, by linarith, by linarith⟩
  obtain ⟨H0, hH0⟩ := eventually_atTop.1 large
  refine ⟨H0, fun n a ha hq => ?_⟩
  intro h
  obtain ⟨a16, a1c, a8, a12, alc, a8l, all⟩ := hH0 (a : ℝ) ha
  set q : ℝ := (n : ℝ) / a with hqdef
  obtain ⟨q16, q1c, q8, q12, -, q8l, qll⟩ := hH0 q hq
  have ha16 : (16 : ℝ) ≤ a := (le_max_left _ _).trans a16
  have hq16 : (16 : ℝ) ≤ q := (le_max_left _ _).trans q16
  have ha' : (0 : ℝ) < a := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have ha1 : 1 ≤ a := by exact_mod_cast ha'
  have hnq : (n : ℝ) = q * a := by rw [hqdef, div_mul_cancel₀ _ ha'.ne']
  have hn' : (0 : ℝ) < n := by rw [hnq]; positivity
  have haan : (a : ℝ) * 16 ≤ n := by
    rw [hnq, mul_comm q]; exact mul_le_mul_of_nonneg_left hq16 ha'.le
  have han : a ≤ n := by exact_mod_cast (le_trans (by linarith : (a : ℝ) ≤ a * 16) haan)
  have hNn : N ≤ n := by
    have h1 : (N : ℝ) ≤ a := (le_max_right _ _).trans a16
    exact le_trans (by exact_mod_cast h1) han
  have hH0h : H0 ≤ h := le_min ha hq
  obtain ⟨h16, -, h8, h12, -, -, hll⟩ := hH0 h hH0h
  have hh16 : (16 : ℝ) ≤ h := (le_max_left _ _).trans h16
  have hh0 : (0 : ℝ) < h := by linarith
  have hha : h ≤ a := min_le_left _ _
  have hhq : h ≤ q := min_le_right _ _
  set lh : ℝ := Real.log h with hlh
  set llh : ℝ := Real.log lh with hllh
  have hllh0 : 0 ≤ llh := Real.log_nonneg (by linarith)
  have hlha : lh ≤ Real.log a := Real.log_le_log hh0 hha
  have hlhq : lh ≤ Real.log q := Real.log_le_log hh0 hhq
  -- upper bound
  have upper : ∃ b : ℕ, (a : ℝ) * b / n ≤ lh + llh + 9 ∧ ∀ L : Square n, IsLatin L →
      ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ symbols L X Y = univ := by
    rcases le_or_gt (a : ℝ) q with haq | haq
    · have hha' : h = a := min_eq_left haq
      have hfit : (n : ℝ) / a * Real.log a + n / a + 1 ≤ n := by
        rw [← hqdef, hnq]
        have h1 : q * Real.log a ≤ q * (a / 8) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
        have h2 : q * 16 ≤ q * a := mul_le_mul_of_nonneg_left ha16 hq0.le
        linarith
      obtain ⟨b, hb, hcov⟩ := exists_cover_few_rows ha1 han hfit
      refine ⟨b, ?_, hcov⟩
      rw [← hqdef] at hb
      have e : (a : ℝ) * b / n = b / q := by rw [hnq]; field_simp
      rw [e, div_le_iff₀ hq0]
      have h1 : lh = Real.log a := by rw [hlh, hha']
      have h2 : q * Real.log a + q + 1 ≤ (lh + llh + 9) * q := by
        rw [h1]
        have h3 := mul_nonneg hllh0 hq0.le
        linarith
      exact hb.trans h2
    · have hha' : h = q := min_eq_right haq.le
      have hlq : lh = Real.log q := by rw [hlh, hha']
      set lq : ℝ := Real.log q with hlqd
      set m : ℕ := ⌈(a : ℝ) / lq⌉₊ with hm
      have hlq8 : 8 ≤ lq := q8
      have hlq0 : 0 < lq := by linarith
      have hm1 : (a : ℝ) / lq ≤ m := Nat.le_ceil _
      have hm2 : (m : ℝ) < a / lq + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv : (a : ℝ) / lq ≤ a / 8 := div_le_div_of_nonneg_left ha'.le (by norm_num) hlq8
      have hm4 : (m : ℝ) ≤ a / 4 := by linarith
      have hma : m < a := by exact_mod_cast (show (m : ℝ) < a by linarith)
      have hcast : ((a - m : ℕ) : ℝ) = a - m := by rw [Nat.cast_sub hma.le]
      have ha0 : (a : ℝ) / 2 ≤ ((a - m : ℕ) : ℝ) := by rw [hcast]; linarith
      have ha00 : (0 : ℝ) < ((a - m : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) ha0
      have hprod : Real.log (q * lq) = lq + llh := by
        rw [Real.log_mul hq0.ne' hlq0.ne', hllh, hlq]
      have hllq : llh ≤ lq := by
        have := Real.log_le_sub_one_of_pos (show 0 < lh by linarith)
        rw [← hllh] at this
        linarith
      have hratio : (n : ℝ) / ((a - m : ℕ) : ℝ) ≤ 2 * q := by
        rw [div_le_iff₀ ha00, hnq]
        have := mul_le_mul_of_nonneg_left ha0 (by positivity : (0 : ℝ) ≤ 2 * q)
        linarith
      have hfit : (n : ℝ) / ((a - m : ℕ) : ℝ) * Real.log (q * lq) + 1 ≤ n := by
        rw [hprod]
        have h1 : (n : ℝ) / ((a - m : ℕ) : ℝ) * (lq + llh) ≤ 2 * q * (2 * lq) :=
          mul_le_mul hratio (by linarith) (by linarith) (by positivity)
        have h2 : q * (8 * lq) ≤ q * q := mul_le_mul_of_nonneg_left q8l hq0.le
        have h3 : q * q ≤ q * a := mul_le_mul_of_nonneg_left haq.le hq0.le
        have h4 : (1 : ℝ) ≤ q * lq := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
        rw [hnq] at h1 ⊢
        linarith
      obtain ⟨b, hb, hcov⟩ := exists_cover_many_rows hma han hqdef (by linarith) hm1 hfit
      refine ⟨b, ?_, hcov⟩
      rw [hprod] at hb
      have e : (a : ℝ) * b / n = b / q := by rw [hnq]; field_simp
      rw [e, div_le_iff₀ hq0, hlq]
      -- `a / a₀ ≤ 1 + 4 / log q`
      have hr : (n : ℝ) / ((a - m : ℕ) : ℝ) ≤ q * (1 + 4 / lq) := by
        rw [div_le_iff₀ ha00, hnq, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        rw [hcast]
        have h1 : (m : ℝ) ≤ 2 * (a / lq) := by
          have h2 : 1 ≤ (a : ℝ) / lq := by
            rw [one_le_div hlq0]
            have := Real.log_le_sub_one_of_pos hq0
            rw [← hlqd] at this
            linarith
          linarith
        have h3 : (1 + 4 / lq) * ((a : ℝ) - m)
            = a - m + 4 * (a / lq) - 4 * (m / lq) := by ring
        have h4 : (m : ℝ) / lq ≤ a / 4 / lq := div_le_div_of_nonneg_right hm4 hlq0.le
        have h5 : (a : ℝ) / 4 / lq = (a / lq) / 4 := by ring
        rw [h3]
        have h6 : 0 ≤ (a : ℝ) / lq := by positivity
        linarith
      have h7 := mul_le_mul_of_nonneg_right hr (show 0 ≤ lq + llh by linarith)
      have h8 : q * (1 + 4 / lq) * (lq + llh) ≤ q * (lq + llh + 8) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        have h9 : (1 + 4 / lq) * (lq + llh) = lq + llh + 4 + 4 * (llh / lq) := by
          field_simp
          ring
        have h10 : llh / lq ≤ 1 := (div_le_one hlq0).2 hllq
        rw [h9]; linarith
      linarith
  obtain ⟨b1, hb1, hcov⟩ := upper
  have hcol : colNumber n a ≤ b1 := colNumber_le hcov
  refine ⟨?_, le_trans (by gcongr) hb1⟩
  -- lower bound
  set t : ℝ := lh - 3 * llh with ht
  have ht1 : 1 ≤ t := by linarith
  have htlh : t ≤ lh := by linarith
  set b : ℕ := ⌊q * t⌋₊ with hb
  have hbt : (b : ℝ) ≤ q * t := Nat.floor_le (mul_nonneg hq0.le (by linarith))
  have hb1' : 1 ≤ b := by
    refine Nat.le_floor ?_
    have := mul_le_mul_of_nonneg_left ht1 hq0.le
    push_cast; linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb1'
  have hac : (a : ℝ) ≤ c * n := by
    have h1 : 1 ≤ c * q := by
      rw [div_le_iff₀ hc] at q1c; linarith
    have := mul_le_mul_of_nonneg_right h1 ha'.le
    rw [hnq]; linarith
  have hqlh : q * lh ≤ c * n := by
    have h1 : lh ≤ c * a := hlha.trans alc
    have := mul_le_mul_of_nonneg_left h1 hq0.le
    rw [hnq]; linarith
  have hbc : (b : ℝ) ≤ c * n :=
    hbt.trans ((mul_le_mul_of_nonneg_left htlh hq0.le).trans hqlh)
  have hbn : b ≤ n := by
    have h1 : lh ≤ a := by
      have := Real.log_le_sub_one_of_pos ha'
      linarith
    have h2 : q * t ≤ q * a := mul_le_mul_of_nonneg_left (htlh.trans h1) hq0.le
    exact_mod_cast hbt.trans (h2.trans hnq.ge)
  have hlam : lam n a b ≤ t := by
    rw [lam, div_le_iff₀ hn', hnq]
    have := mul_le_mul_of_nonneg_left hbt ha'.le
    linarith
  have hexp : lh ^ 3 / h ≤ Real.exp (-lam n a b) := by
    have h1 : Real.exp (-t) = lh ^ 3 / h := by
      have e : -t = -lh + (3 : ℕ) * llh := by rw [ht]; push_cast; ring
      have e1 : Real.exp lh = h := Real.exp_log hh0
      have e2 : Real.exp llh = lh := Real.exp_log (by linarith)
      rw [e, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, e1, e2, inv_mul_eq_div]
    rw [← h1]
    exact Real.exp_le_exp.2 (neg_le_neg hlam)
  have hent : entropy n a b ≤ c * n * Real.exp (-lam n a b) := by
    have h1 : Real.log (n.choose a) ≤ a * (1 + Real.log q) := log_choose_le ha1 han
    have h2 : Real.log (n.choose b) ≤ q * lh * (1 + Real.log a) := by
      refine (log_choose_le hb1' hbn).trans ?_
      have h3 : q * lh ≤ n := by
        have : lh ≤ a := by
          have := Real.log_le_sub_one_of_pos ha'
          linarith
        rw [hnq]; exact mul_le_mul_of_nonneg_left this hq0.le
      refine (mul_one_add_log_mono hb' (hbt.trans (mul_le_mul_of_nonneg_left htlh hq0.le))
        h3).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq0.le (by linarith)))
      have e : (n : ℝ) / (q * lh) = a / lh := by rw [hnq]; field_simp
      rw [e]
      have h4 : (a : ℝ) / lh ≤ a := div_le_self ha'.le (by linarith)
      have h5 := Real.log_le_log (div_pos ha' (by linarith)) h4
      linarith
    -- `log (e x) / x` decreases
    have dec : ∀ x : ℝ, h ≤ x → (1 + Real.log x) / x ≤ (1 + lh) / h := by
      intro x hx
      have hx0 : 0 < x := hh0.trans_le hx
      have := mul_one_add_log_mono (m := 1) (x := 1 / x) (y := 1 / h) (one_div_pos.2 hx0)
        (one_div_le_one_div_of_le hh0 hx) (by rw [div_le_one hh0]; linarith)
      rw [one_div_one_div, one_div_one_div, ← hlh] at this
      rwa [one_div_mul_eq_div, one_div_mul_eq_div] at this
    have h6 := dec q hhq
    have h7 := dec a hha
    have h8 : entropy n a b ≤ n * ((1 + lh) / h * (1 + lh)) := by
      have e1 : (a : ℝ) * (1 + Real.log q) = n * ((1 + Real.log q) / q) := by
        rw [hnq]; field_simp
      have e2 : q * lh * (1 + Real.log a) = n * ((1 + Real.log a) / a * lh) := by
        rw [hnq]; field_simp
      have h9 : (1 + Real.log a) / a * lh ≤ (1 + lh) / h * lh :=
        mul_le_mul_of_nonneg_right h7 (by linarith)
      have h10 := mul_le_mul_of_nonneg_left (add_le_add h6 h9) hn'.le
      have h11 : (1 + lh) / h + (1 + lh) / h * lh = (1 + lh) / h * (1 + lh) := by ring
      rw [h11, mul_add] at h10
      unfold entropy
      linarith
    refine h8.trans ?_
    have h12 : (1 + lh) / h * (1 + lh) ≤ c * (lh ^ 3 / h) := by
      have h13 : (1 + lh) ^ 2 ≤ c * lh ^ 3 := by
        have h14 : 12 ≤ c * lh := by rw [div_le_iff₀ hc] at h12; linarith
        have h15 : (1 + lh) ^ 2 ≤ (2 * lh) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h16 := mul_le_mul_of_nonneg_right h14 (sq_nonneg lh)
        have e : c * lh ^ 3 = c * lh * lh ^ 2 := by ring
        rw [mul_pow] at h15
        linarith [sq_nonneg lh]
      have e1 : (1 + lh) / h * (1 + lh) = (1 + lh) ^ 2 / h := by ring
      have e2 : c * (lh ^ 3 / h) = c * lh ^ 3 / h := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h13 hh0.le
    have h17 := mul_le_mul_of_nonneg_left (h12.trans (mul_le_mul_of_nonneg_left hexp hc.le))
      hn'.le
    linarith
  have hM := hN n hNn a b ha1 hb1' hac hbc hent
  have hMpos : 0 < M n a b := by
    have : (0 : ℝ) < (1 - 1 / 2) * (n * Real.exp (-lam n a b)) := by
      have := mul_pos hn' (Real.exp_pos (-lam n a b))
      linarith
    exact_mod_cast this.trans_le hM
  obtain ⟨L, hL, hLm⟩ := Finset.lt_sup_iff.1 hMpos
  have hlt : b < colNumber n a := by
    refine lt_colNumber hbn (mem_latinSquares.1 hL) (fun X Y hX hY hcovXY => ?_) hcov
    have := minMissed_le (L := L) hX hY
    rw [symbols_eq_univ_iff_missed.1 hcovXY] at this
    omega
  have h1 : q * t < (colNumber n a : ℝ) := by
    have h2 := Nat.lt_floor_add_one (q * t)
    rw [← hb] at h2
    exact h2.trans_le (by exact_mod_cast hlt)
  have e : (a : ℝ) * colNumber n a / n = colNumber n a / q := by rw [hnq]; field_simp
  rw [e, lt_div_iff₀ hq0, mul_comm]
  exact h1

/-- `b_n(a) ~ (n/a) log (min a (n/a))` when `a → ∞` and `a = o(n)`. -/
theorem tendsto_colNumber (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (ha0 : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => (colNumber n (a n) : ℝ)
      / ((n : ℝ) / a n * Real.log (min (a n : ℝ) ((n : ℝ) / a n)))) atTop (𝓝 1) := by
  obtain ⟨H0, hH⟩ := colNumber_bounds
  have haR : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp ha
  have hqR : Tendsto (fun n : ℕ => (n : ℝ) / a n) atTop atTop := by
    have h1 : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ha0, ?_⟩
      filter_upwards [ha.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2
      change 0 < (a n : ℝ) / n
      exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine h1.inv_tendsto_nhdsGT_zero.congr fun n => ?_
    simp [inv_div]
  have hmin : Tendsto (fun n => min (a n : ℝ) ((n : ℝ) / a n)) atTop atTop :=
    tendsto_atTop.2 fun x => by
      filter_upwards [haR.eventually_ge_atTop x, hqR.eventually_ge_atTop x] with n h1 h2
      exact le_min h1 h2
  have hlog := Real.tendsto_log_atTop.comp hmin
  refine tendsto_div_one ?_ fun ε hε => ?_
  · filter_upwards [haR.eventually_gt_atTop 0, hqR.eventually_gt_atTop 0,
      hlog.eventually_gt_atTop 0] with n h1 h2 h3
    exact mul_pos h2 h3
  have hll : ∀ᶠ x : ℝ in atTop, 3 * Real.log x + 9 ≤ ε * x := by
    have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < ε / 6 by positivity)
    filter_upwards [h1, eventually_ge_atTop (18 / ε), eventually_ge_atTop 1] with x h1 h2 h3
    have hx : 0 ≤ x := by linarith
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (Real.log_nonneg h3)] at h1
    rw [div_le_iff₀ hε] at h2
    linarith
  filter_upwards [haR.eventually_ge_atTop H0, hqR.eventually_ge_atTop H0,
    haR.eventually_gt_atTop 0, hqR.eventually_gt_atTop 0, hlog.eventually hll,
    hlog.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨b1, b2⟩ := hH n (a n) h1 h2
  simp only [Function.comp_apply] at h5 h6
  set l : ℝ := Real.log (min (a n : ℝ) ((n : ℝ) / a n))
  have hl : 0 ≤ Real.log l := Real.log_nonneg h6
  have e : (a n : ℝ) * colNumber n (a n) / n = colNumber n (a n) / ((n : ℝ) / a n) := by
    field_simp
  rw [e, lt_div_iff₀ h4] at b1
  rw [e, div_le_iff₀ h4] at b2
  constructor
  · refine le_trans (le_of_eq (by ring : (1 - ε) * ((n : ℝ) / a n * l)
      = (l - ε * l) * ((n : ℝ) / a n))) (le_trans ?_ b1.le)
    exact mul_le_mul_of_nonneg_right (by linarith) h4.le
  · refine b2.trans (le_trans ?_ (le_of_eq (by ring : (l + ε * l) * ((n : ℝ) / a n)
      = (1 + ε) * ((n : ℝ) / a n * l))))
    exact mul_le_mul_of_nonneg_right (by linarith) h4.le

/-- For `a = ⌊n^α⌋`: `b_n(a) ~ min α (1-α) n^{1-α} log n`. -/
theorem tendsto_colNumber_rpow (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => (colNumber n ⌊(n : ℝ) ^ α⌋₊ : ℝ)
      / (min α (1 - α) * (n : ℝ) ^ (1 - α) * Real.log n)) atTop (𝓝 1) := by
  set a : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ α⌋₊ with hadef
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atTop := tendsto_nat_floor_atTop.comp hpow
  -- `a / n^α → 1`
  have h1 : Tendsto (fun n => (a n : ℝ) / (n : ℝ) ^ α) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp hpow
  have ha0 : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have h3 := h1.mul h2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ) ^ (-(1 - α)) = (n : ℝ) ^ α / n := by
      rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hn', Real.rpow_one]
    rw [e]
    have : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
    field_simp
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloga : Tendsto (fun n => Real.log (a n) / Real.log n) atTop (𝓝 α) := by
    have h2 := (h1.log one_ne_zero).div_atTop hlogn
    have h3 := h2.add (tendsto_const_nhds (x := α))
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0, eventually_gt_atTop 1] with n h4 h5
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ha' : (0 : ℝ) < a n := by exact_mod_cast h4
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h5)
    rw [Real.log_div ha'.ne' (Real.rpow_pos_of_pos hn' _).ne', Real.log_rpow hn']
    field_simp
    ring
  have hlogq : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / a n) / Real.log n) atTop (𝓝 (1 - α)) := by
    refine (hloga.const_sub 1).congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0, eventually_gt_atTop 1] with n h4 h5
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ha' : (0 : ℝ) < a n := by exact_mod_cast h4
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h5)
    rw [Real.log_div hn'.ne' ha'.ne']
    field_simp
  have hmin : Tendsto (fun n => Real.log (min (a n : ℝ) ((n : ℝ) / a n)) / Real.log n) atTop
      (𝓝 (min α (1 - α))) := by
    refine (hloga.min hlogq).congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0, eventually_gt_atTop 1] with n h4 h5
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ha' : (0 : ℝ) < a n := by exact_mod_cast h4
    have hq : (0 : ℝ) < (n : ℝ) / a n := div_pos hn' ha'
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h5)
    rcases le_total (a n : ℝ) ((n : ℝ) / a n) with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (Real.log_le_log ha' h) hl.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (Real.log_le_log hq h) hl.le)]
  have hm : 0 < min α (1 - α) := lt_min hα (by linarith)
  have h3 := ((tendsto_colNumber a ha ha0).mul (hmin.div_const (min α (1 - α)))).mul
    (h1.inv₀ one_ne_zero)
  rw [div_self hm.ne', inv_one, mul_one, mul_one] at h3
  refine h3.congr' ?_
  have hsmall : ∀ᶠ n in atTop, (a n : ℝ) / n < 1 := ha0.eventually (gt_mem_nhds one_pos)
  filter_upwards [ha.eventually_gt_atTop 1, eventually_gt_atTop 1, hsmall] with n h4 h5 h6
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha' : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h5)
  have hq1 : 1 < (n : ℝ) / a n := by
    rw [one_lt_div ha']; rwa [div_lt_one hn'] at h6
  have hlm : 0 < Real.log (min (a n : ℝ) ((n : ℝ) / a n)) :=
    Real.log_pos (lt_min (by exact_mod_cast h4) hq1)
  have e : (n : ℝ) ^ (1 - α) = n / (n : ℝ) ^ α := by rw [Real.rpow_sub hn', Real.rpow_one]
  have hp : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have := hlm.ne'
  rw [e]
  change _ = (colNumber n (a n) : ℝ) / _
  field_simp

/-! ## Square submatrices -/

lemma coverSide_le {L : Square n} {m : ℕ}
    (h : ∃ X Y : Finset (Fin n), X.card = m ∧ Y.card = m ∧ symbols L X Y = univ) :
    coverSide L ≤ m :=
  Nat.sInf_le h

lemma lt_coverSide {L : Square n} (hL : IsLatin L) {a : ℕ} (ha : a ≤ n)
    (hmiss : ∀ X Y : Finset (Fin n), X.card = a → Y.card = a → symbols L X Y ≠ univ) :
    a < coverSide L := by
  by_contra h
  push Not at h
  have hmem := Nat.sInf_mem (s := {s | ∃ X Y : Finset (Fin n), X.card = s ∧ Y.card = s ∧
    symbols L X Y = univ}) ⟨n, univ, univ, by simp, by simp, symbols_univ hL⟩
  obtain ⟨X, Y, hX, hY, hc⟩ := hmem
  change X.card = coverSide L at hX
  change Y.card = coverSide L at hY
  obtain ⟨X', Y', h1, h2, h3⟩ := exists_card_eq_cover hc (hX.le.trans h) ha (hY.le.trans h) ha
  exact hmiss X' Y' h1 h2 h3

/-- **Upper bound for squares:** `s(n)² / n ≤ ½ log n + ½ log log n + 5`. -/
theorem s_sq_le : ∀ᶠ n : ℕ in atTop,
    (s n : ℝ) ^ 2 / n ≤ Real.log n / 2 + Real.log (Real.log n) / 2 + 5 := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 4,
    eventually_one_add_log_pow_le 1 (c := 1 / 8) (by norm_num), eventually_ge_atTop 64]
    with n hl4 hsmall hn64
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn64
  have hn0 : (0 : ℝ) < n := by linarith
  set l : ℝ := Real.log n with hl
  set ll : ℝ := Real.log l with hll
  have hll0 : 0 ≤ ll := Real.log_nonneg (by linarith)
  have hlll : ll ≤ l := by
    have := Real.log_le_sub_one_of_pos (show 0 < l by linarith)
    rw [← hll] at this; linarith
  rw [pow_one] at hsmall
  set r : ℝ := Real.sqrt (n * (l + ll) / 2) with hr
  set w : ℝ := Real.sqrt (n / l) with hw
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = n * (l + ll) / 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hn0.le (by linarith)) zero_le_two)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = n / l := Real.sq_sqrt (div_nonneg hn0.le (by linarith))
  have hln : l ≤ n / 8 := by linarith
  have hw1 : 1 ≤ w := by
    rw [hw, Real.one_le_sqrt, one_le_div (by linarith)]; linarith
  set a : ℕ := ⌈r⌉₊ with ha
  have har : r ≤ a := Nat.le_ceil _
  have har1 : (a : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  have hrn : r ≤ n / 2 := by
    have h1 : n * (l + ll) / 2 ≤ (n / 2) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (show l + ll ≤ n / 4 by linarith) hn0.le
      have e : ((n : ℝ) / 2) ^ 2 = n * (n / 4) := by ring
      have h3 : 0 ≤ (n : ℝ) * (n / 4) := by positivity
      rw [e]; linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hw8 : w ≤ n / 4 := by
    have h1 : (n : ℝ) / l ≤ (n / 4) ^ 2 := by
      have h2 : (n : ℝ) / l ≤ n / 4 := div_le_div_of_nonneg_left hn0.le (by norm_num) hl4
      have h3 : (n : ℝ) * 16 ≤ n * n := mul_le_mul_of_nonneg_left (by linarith) hn0.le
      have e : ((n : ℝ) / 4) ^ 2 = n * n / 16 := by ring
      rw [e]; linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  set m : ℕ := a + ⌊w⌋₊ with hm
  have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le hw0
  have hmr : (m : ℝ) ≤ r + 1 + w := by rw [hm]; push_cast; linarith
  have han : a ≤ n := by exact_mod_cast (show (a : ℝ) ≤ n by linarith)
  have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by linarith)
  have hcover : s n ≤ m := by
    rw [s, Finset.sup_le_iff]
    intro L hL
    rw [mem_latinSquares] at hL
    obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a)
      (by simpa using han)
    obtain ⟨Y, hY, hmiss⟩ := exists_columns_missed_le hL X (b := a) han
    rw [hX] at hmiss
    have hmw : missed L X Y ≤ ⌊w⌋₊ := by
      refine Nat.le_floor (hmiss.trans ?_)
      have h1 : Real.exp (-((a : ℝ) * a / n)) ≤ Real.exp (-((l + ll) / 2)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [le_div_iff₀ hn0]
        have h2 := pow_le_pow_left₀ hr0 har 2
        rw [hr2, sq (a : ℝ)] at h2
        linarith
      have h3 : (n : ℝ) * Real.exp (-((l + ll) / 2)) = w := by
        have h4 : (n * Real.exp (-((l + ll) / 2))) ^ 2 = n / l := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have e : ((2 : ℕ) : ℝ) * -((l + ll) / 2) = -l + -ll := by push_cast; ring
          rw [e, Real.exp_add, Real.exp_neg, Real.exp_neg, hl, hll,
            Real.exp_log hn0, Real.exp_log (show (0 : ℝ) < Real.log n by rw [← hl]; linarith),
            ← hl]
          field_simp
        rw [hw, ← h4, Real.sqrt_sq (mul_nonneg hn0.le (Real.exp_nonneg _))]
      exact (mul_le_mul_of_nonneg_left h1 hn0.le).trans_eq h3
    have hane : X.Nonempty := by
      rw [← card_pos, hX, ha, Nat.ceil_pos, hr, Real.sqrt_pos]
      exact div_pos (mul_pos hn0 (by linarith)) two_pos
    obtain ⟨Y', -, hcard, hcov⟩ := exists_columns_cover hL hane Y
    exact coverSide_le (exists_card_eq_cover hcov (hX.le.trans (by omega)) hmn
      (hcard.trans (by omega)) hmn)
  rw [div_le_iff₀ hn0]
  have h1 : (s n : ℝ) ≤ r + 1 + w := le_trans (by exact_mod_cast hcover) hmr
  have h2 : (s n : ℝ) ^ 2 ≤ (r + 1 + w) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  -- `r w ≤ n` and `w² ≤ n / 4`
  have hrw : r * w ≤ n := by
    have h3 : (r * w) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, hr2, hw2]
      have h4 : n * (l + ll) / 2 * (n / l) = n ^ 2 * ((l + ll) / (2 * l)) := by
        field_simp
      rw [h4]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      rw [div_le_one (by linarith)]; linarith
    exact abs_le_of_sq_le_sq' h3 hn0.le |>.2
  have hwn : w ^ 2 ≤ n / 4 := by
    rw [hw2]; exact div_le_div_of_nonneg_left hn0.le (by norm_num) hl4
  have h5 : r * (1 + w) ≤ 2 * n := by
    have h6 : r * 1 ≤ r * w := mul_le_mul_of_nonneg_left hw1 hr0
    linarith
  have h7 : (1 + w) ^ 2 ≤ n := by
    have h8 : (1 + w) ^ 2 ≤ (2 * w) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [mul_pow] at h8
    linarith
  have e : (r + 1 + w) ^ 2 = r ^ 2 + 2 * (r * (1 + w)) + (1 + w) ^ 2 := by ring
  linarith

/-- For fixed `ε > 0`, `a = ⌊√(n (½ log n - (3/2 + ε) log log n))⌋` rows and columns are not
enough in some Latin square of order `n`. -/
theorem lt_s_sq (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    Real.log n / 2 - (3 / 2 + ε) * Real.log (Real.log n) < (s n : ℝ) ^ 2 / n := by
  wlog hε1 : ε ≤ 1
  · filter_upwards [this 1 one_pos le_rfl,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
      with n h1 h2
    refine lt_of_le_of_lt ?_ h1
    have : 0 ≤ Real.log (Real.log n) := Real.log_nonneg h2
    have := mul_le_mul_of_nonneg_right (show (3 / 2 + 1 : ℝ) ≤ 3 / 2 + ε by linarith) this
    linarith
  obtain ⟨c, hc, hev⟩ := M_lower (1 / 2) (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : ∀ᶠ x : ℝ in atTop, 8 * Real.log x ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 8 by norm_num),
      eventually_ge_atTop 1] with x h1 h2
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (Real.log_nonneg h2)] at h1
    linarith
  have hpow : ∀ᶠ x : ℝ in atTop, 2 / c ≤ x ^ ε := (tendsto_rpow_atTop hε).eventually_ge_atTop _
  filter_upwards [hev, hlog.eventually_ge_atTop 16, hlog.eventually hloglog, hlog.eventually hpow,
    eventually_one_add_log_pow_le 2 (c := min (c ^ 2) 1) (lt_min (by positivity) one_pos),
    eventually_ge_atTop 16] with n hn hl16 hll8 hlp hsmall hn16
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  set l : ℝ := Real.log n with hl
  set ll : ℝ := Real.log l with hll
  have hl0 : 0 < l := by linarith
  have hll0 : 0 ≤ ll := Real.log_nonneg (by linarith)
  set T : ℝ := l / 2 - (3 / 2 + ε) * ll with hT
  have hTl : T ≤ l / 2 := by
    have : 0 ≤ (3 / 2 + ε) * ll := mul_nonneg (by linarith) hll0
    linarith
  have hT1 : 1 ≤ T := by
    have := mul_le_mul_of_nonneg_right (show 3 / 2 + ε ≤ 5 / 2 by linarith) hll0
    linarith
  have hsm1 : l ^ 2 ≤ n := by
    have h1 : l ^ 2 ≤ (1 + l) ^ 2 := pow_le_pow_left₀ hl0.le (by linarith) 2
    exact h1.trans (hsmall.trans (mul_le_of_le_one_left hn0.le (min_le_right _ _)))
  have hsm2 : l ^ 2 ≤ c ^ 2 * n := by
    have h1 : l ^ 2 ≤ (1 + l) ^ 2 := pow_le_pow_left₀ hl0.le (by linarith) 2
    exact h1.trans (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le))
  set a : ℕ := ⌊Real.sqrt (n * T)⌋₊ with ha
  have har : (a : ℝ) ≤ Real.sqrt (n * T) := Nat.floor_le (Real.sqrt_nonneg _)
  have har1 : Real.sqrt (n * T) < a + 1 := Nat.lt_floor_add_one _
  have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg hn0.le (by linarith)
  have ha1 : 1 ≤ a := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, Real.one_le_sqrt]
    have := mul_le_mul_of_nonneg_left hT1 hn0.le
    linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha1
  set y : ℝ := Real.sqrt (n * l) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 (mul_pos hn0 hl0)
  have hay : (a : ℝ) ≤ y :=
    har.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hn0.le))
  have hyc : y ≤ c * n := by
    have h1 : (n : ℝ) * l ≤ (c * n) ^ 2 := by
      have h2 : l ≤ l ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ l by linarith) hl0.le
        rw [sq]; linarith
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hsm2) hn0.le
      have e : (c * (n : ℝ)) ^ 2 = n * (c ^ 2 * n) := by ring
      rw [e]; exact h3
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hyn : y ≤ n := by
    have h1 : (n : ℝ) * l ≤ (n : ℝ) ^ 2 := by
      rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ hn0.le
      have := Real.log_le_sub_one_of_pos hn0
      rw [← hl] at this; linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hn0.le)
  have han : a ≤ n := by exact_mod_cast hay.trans hyn
  have hac : (a : ℝ) ≤ c * n := hay.trans hyc
  have hlam : lam n a a ≤ T := by
    rw [lam, div_le_iff₀ hn0]
    have h1 := pow_le_pow_left₀ ha'.le har 2
    rw [Real.sq_sqrt hnT, sq] at h1
    linarith
  have hEn : Real.sqrt n * (l * Real.sqrt l) * l ^ ε ≤ n * Real.exp (-T) := by
    have h1 : Real.exp (-T) = (Real.sqrt n)⁻¹ * (l * Real.sqrt l * l ^ ε) := by
      have e : -T = -(l / 2) + (ll + ll / 2 + ll * ε) := by rw [hT]; ring
      have e1 : Real.exp (l / 2) = Real.sqrt n := by
        rw [Real.exp_half, hl, Real.exp_log hn0]
      have e2 : Real.exp (ll / 2) = Real.sqrt l := by
        rw [Real.exp_half, hll, Real.exp_log hl0]
      have e3 : Real.exp ll = l := Real.exp_log hl0
      rw [e, Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_add, e1, e2, e3,
        Real.rpow_def_of_pos hl0, ← hll]
    rw [h1]
    refine le_of_eq ?_
    have h2 : (n : ℝ) * (Real.sqrt n)⁻¹ = Real.sqrt n := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    rw [← mul_assoc (n : ℝ), h2]
    ring
  have hent : entropy n a a ≤ c * n * Real.exp (-lam n a a) := by
    have h1 : Real.log (n.choose a) ≤ y * l := by
      refine (log_choose_le ha1 han).trans ((mul_one_add_log_mono ha' hay hyn).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hy0.le
      have h2 : (n : ℝ) / y ≤ Real.sqrt n := by
        have h3 : Real.sqrt n ≤ y := by
          refine Real.sqrt_le_sqrt ?_
          have := mul_le_mul_of_nonneg_left (show 1 ≤ l by linarith) hn0.le
          linarith
        refine (div_le_div_of_nonneg_left hn0.le (Real.sqrt_pos.2 hn0) h3).trans_eq ?_
        exact Real.div_sqrt
      have h4 := Real.log_le_log (div_pos hn0 hy0) h2
      rw [Real.log_sqrt hn0.le, ← hl] at h4
      linarith
    have h5 : y * l = Real.sqrt n * (l * Real.sqrt l) := by
      rw [hy, Real.sqrt_mul hn0.le]; ring
    have h6 : 2 ≤ c * l ^ ε := by rw [div_le_iff₀ hc] at hlp; linarith
    have h7 : entropy n a a ≤ c * (n * Real.exp (-T)) := by
      have h8 : 0 ≤ Real.sqrt n * (l * Real.sqrt l) := by positivity
      have h9 := mul_le_mul_of_nonneg_left h6 h8
      have h10 := mul_le_mul_of_nonneg_left hEn hc.le
      unfold entropy
      linarith
    refine h7.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hlam)) hn0.le) hc.le
  have hM := hn a a ha1 ha1 hac hac hent
  have hMpos : 0 < M n a a := by
    have : (0 : ℝ) < (1 - 1 / 2) * (n * Real.exp (-lam n a a)) := by
      have := mul_pos hn0 (Real.exp_pos (-lam n a a))
      linarith
    exact_mod_cast this.trans_le hM
  obtain ⟨L, hL, hLm⟩ := Finset.lt_sup_iff.1 hMpos
  have hlt : a < coverSide L := by
    refine lt_coverSide (mem_latinSquares.1 hL) han fun X Y hX hY hc' => ?_
    have := minMissed_le (L := L) hX hY
    rw [symbols_eq_univ_iff_missed.1 hc'] at this
    omega
  have hs : a + 1 ≤ s n := hlt.trans_le (Finset.le_sup (f := fun L => coverSide L) hL)
  have h1 : Real.sqrt (n * T) < (s n : ℝ) := har1.trans_le (by exact_mod_cast hs)
  have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hnT] at h2
  rw [lt_div_iff₀ hn0, mul_comm]
  exact h2

/-- **The square case** (`RECTANGLES.md`): for all large `n`,
`½ log n - 3 log log n < s(n)² / n ≤ ½ log n + ½ log log n + 5`. -/
theorem s_bounds : ∀ᶠ n : ℕ in atTop,
    Real.log n / 2 - 3 * Real.log (Real.log n) < (s n : ℝ) ^ 2 / n ∧
      (s n : ℝ) ^ 2 / n ≤ Real.log n / 2 + Real.log (Real.log n) / 2 + 5 := by
  filter_upwards [lt_s_sq (3 / 2) (by norm_num), s_sq_le] with n h1 h2
  refine ⟨?_, h2⟩
  norm_num at h1
  exact h1

/-- `s(n) ~ √(n log n / 2)`. -/
theorem tendsto_s :
    Tendsto (fun n : ℕ => (s n : ℝ) / Real.sqrt (n * Real.log n / 2)) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n : ℕ => (s n : ℝ) ^ 2 / n / (Real.log n / 2)) atTop (𝓝 1) := by
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_div_one ?_ fun ε hε => ?_
    · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
      exact half_pos hn
    have hll : ∀ᶠ x : ℝ in atTop, 6 * Real.log x + 10 ≤ ε * x := by
      have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < ε / 12 by positivity)
      filter_upwards [h1, eventually_ge_atTop (20 / ε), eventually_ge_atTop 1] with x h1 h2 h3
      have hx : 0 ≤ x := by linarith
      simp only [id, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (Real.log_nonneg h3)] at h1
      rw [div_le_iff₀ hε] at h2
      linarith
    filter_upwards [s_bounds, hlog.eventually hll, hlog.eventually_ge_atTop 1] with n h1 h3 h4
    have := Real.log_nonneg h4
    constructor <;> linarith [h1.1, h1.2]
  have h3 := h2.sqrt
  rw [Real.sqrt_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have e : (s n : ℝ) ^ 2 / n / (Real.log n / 2) = (s n : ℝ) ^ 2 / (n * Real.log n / 2) := by
    field_simp
  rw [e, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-! ## The examples -/

/-- At `a = b = ⌊√(c n log n)⌋` with `0 < c < 1/2`, `M_n(a,a) ~ n^{1-c}`. -/
theorem tendsto_M_example (c : ℝ) (hc : 0 < c) (hc2 : c < 1 / 2) :
    Tendsto (fun n : ℕ => (M n ⌊Real.sqrt (c * n * Real.log n)⌋₊
      ⌊Real.sqrt (c * n * Real.log n)⌋₊ : ℝ) / (n : ℝ) ^ (1 - c)) atTop (𝓝 1) := by
  set a : ℕ → ℕ := fun n => ⌊Real.sqrt (c * n * Real.log n)⌋₊ with hadef
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- basic bounds
  have hbase : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 / c ≤ Real.log n ∧ Real.log n ≤ n ∧
      Real.sqrt (c * n * Real.log n) - 1 < a n ∧ (a n : ℝ) ≤ Real.sqrt (c * n * Real.log n) ∧
      1 ≤ a n := by
    filter_upwards [hlog.eventually_ge_atTop (2 / c), hlog.eventually_ge_atTop (1 / c),
      eventually_gt_atTop 0, eventually_ge_atTop 1] with n h1 h2 h3 h4
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast h4
    have h5 : Real.log n ≤ n := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith); linarith
    have h6 : 1 ≤ c * n * Real.log n := by
      rw [div_le_iff₀ hc] at h2
      have := mul_le_mul_of_nonneg_left hn' (show 0 ≤ Real.log n * c by linarith)
      linarith
    refine ⟨h3, h1, h5, by linarith [Nat.lt_floor_add_one (Real.sqrt (c * n * Real.log n))],
      Nat.floor_le (Real.sqrt_nonneg _), Nat.le_floor ?_⟩
    rw [Nat.cast_one, Real.one_le_sqrt]; exact h6
  have ha0 : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (Real.log n / n)) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have h3 := h2.sqrt
      rw [Real.sqrt_zero] at h3
      refine h3.congr fun n => ?_
      simp
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
    filter_upwards [hbase] with n h
    obtain ⟨h1, -, -, -, h2, -⟩ := h
    have hn' : (0 : ℝ) < n := by exact_mod_cast h1
    have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    rw [div_le_iff₀ hn']
    refine h2.trans ?_
    have e : Real.sqrt (Real.log n / n) * n = Real.sqrt (n * Real.log n) := by
      have e2 : (n : ℝ) * Real.log n = Real.log n / n * n ^ 2 := by field_simp
      rw [e2, Real.sqrt_mul (div_nonneg hl hn'.le), Real.sqrt_sq hn'.le]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn'.le (by linarith)) hl
  -- `λ - c log n → 0`
  have hdiff : Tendsto (fun n : ℕ => c * Real.log n - lam n (a n) (a n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * Real.sqrt (c * Real.log n / n)) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have h3 := ((h2.const_mul c).sqrt).const_mul 2
      rw [mul_zero, Real.sqrt_zero, mul_zero] at h3
      refine h3.congr fun n => ?_
      simp [mul_div_assoc]
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hbase] with n h
      obtain ⟨h1, -, -, -, h2, -⟩ := h
      have hn' : (0 : ℝ) < n := by exact_mod_cast h1
      have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
      rw [sub_nonneg, lam, div_le_iff₀ hn']
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      rw [Real.sq_sqrt (by positivity), sq] at h3
      linarith
    · filter_upwards [hbase] with n h
      obtain ⟨h1, -, -, h2, h3, h4⟩ := h
      have hn' : (0 : ℝ) < n := by exact_mod_cast h1
      have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
      set r := Real.sqrt (c * n * Real.log n) with hr
      have hr2 : r ^ 2 = c * n * Real.log n := Real.sq_sqrt (by positivity)
      have e : Real.sqrt (c * Real.log n / n) = r / n := by
        have e2 : c * Real.log n / n = (r / n) ^ 2 := by rw [div_pow, hr2]; field_simp
        rw [e2, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hn'.le)]
      rw [e, sub_le_iff_le_add, lam, mul_div_assoc', ← add_div, le_div_iff₀ hn']
      have h5 : r * r ≤ 2 * r + a n * a n := by
        have h6 : (r - 1) * (r - 1) ≤ a n * a n := by
          have h7 : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast h4) h3
          exact mul_le_mul h2.le h2.le (by linarith) (Nat.cast_nonneg _)
        linarith
      rw [← sq, hr2] at h5
      linarith
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-lam n (a n) (a n))
      / (n : ℝ) ^ (1 - c)) atTop (𝓝 1) := by
    have h1 := hdiff.rexp
    rw [Real.exp_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ) ^ (1 - c) = n * Real.exp (-(c * Real.log n)) := by
      rw [Real.rpow_sub hn', Real.rpow_one, Real.rpow_def_of_pos hn', Real.exp_neg,
        div_eq_mul_inv, mul_comm (Real.log n)]
    rw [e, mul_div_mul_left _ _ hn'.ne', ← Real.exp_sub]
    congr 1; ring
  have hH : Tendsto (fun n => entropy n (a n) (a n)
      / (n * Real.exp (-lam n (a n) (a n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 8 * ((1 + Real.log n) ^ 2 / (n : ℝ) ^ (1 / 2 - c))) atTop
        (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ ((1 / 2 - c) / 2)) atTop (𝓝 0) := by
        have h3 : (0 : ℝ) < (1 / 2 - c) / 2 := by linarith
        have h4 := (isLittleO_log_rpow_atTop h3).tendsto_div_nhds_zero
        have h5 := (tendsto_rpow_neg_atTop h3).add h4
        rw [add_zero] at h5
        refine h5.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [Real.rpow_neg hx.le, add_div, one_div, one_div (x ^ _)]
      have h6 := ((h2.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2).const_mul 8
      rw [zero_pow two_ne_zero, mul_zero] at h6
      refine h6.congr fun n => ?_
      rw [Function.comp_apply, div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 3
      push_cast; ring
    have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) * Real.exp (-lam n (a n) (a n))
        / (n : ℝ) ^ (1 - c) := hratio.eventually_const_le (by norm_num)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [] with n
      exact div_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
        (by positivity)
    filter_upwards [hbase, hhalf, eventually_le_of_tendsto_div ha0 one_pos,
      hlog.eventually_ge_atTop 1] with n h h5 h6 hl1
    obtain ⟨h1, -, h2, -, h3, h4⟩ := h
    have hn' : (0 : ℝ) < n := by exact_mod_cast h1
    have han : a n ≤ n := by rw [one_mul] at h6; exact_mod_cast h6
    have ha' : (0 : ℝ) < a n := by exact_mod_cast h4
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    set l := Real.log n with hl
    have hent : entropy n (a n) (a n) ≤ 2 * (Real.sqrt (n * l) * (1 + l)) := by
      have h7 : Real.log (n.choose (a n)) ≤ Real.sqrt (n * l) * (1 + l) := by
        have h8 : (a n : ℝ) ≤ Real.sqrt (n * l) := by
          refine h3.trans (Real.sqrt_le_sqrt ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn'.le (by linarith))
            (by linarith)
        have h9 : Real.sqrt (n * l) ≤ n := by
          have : (n : ℝ) * l ≤ (n : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_left h2 hn'.le
          exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hn'.le)
        refine (log_choose_le h4 han).trans ((mul_one_add_log_mono ha' h8 h9).trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have h10 : (1 : ℝ) ≤ Real.sqrt (n * l) := le_trans (by exact_mod_cast h4) h8
        have h11 := Real.log_le_log (div_pos hn' (by linarith))
          (div_le_self hn'.le h10)
        rw [← hl] at h11
        linarith
      unfold entropy; linarith
    have hsl : Real.sqrt (n * l) ≤ Real.sqrt n * (1 + l) := by
      rw [Real.sqrt_mul hn'.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h12 : l ≤ (1 + l) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + l by linarith) (show 0 ≤ 1 + l by linarith)
        rw [sq]; linarith
      exact (Real.sqrt_le_sqrt h12).trans_eq (Real.sqrt_sq (by linarith))
    have hE : (n : ℝ) ^ (1 - c) / 2 ≤ n * Real.exp (-lam n (a n) (a n)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hn' _)] at h5
      linarith
    have hsplit : (n : ℝ) ^ (1 - c) = Real.sqrt n * (n : ℝ) ^ (1 / 2 - c) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']; congr 1; ring
    have hP : 0 < (n : ℝ) ^ (1 / 2 - c) := Real.rpow_pos_of_pos hn' _
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    rw [div_le_iff₀ (mul_pos hn' (Real.exp_pos _))]
    have h13 := mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 8 * ((1 + l) ^ 2 / (n : ℝ) ^ (1 / 2 - c)) by positivity)
    refine le_trans ?_ h13
    have e : 8 * ((1 + l) ^ 2 / (n : ℝ) ^ (1 / 2 - c)) * ((n : ℝ) ^ (1 - c) / 2)
        = 4 * (Real.sqrt n * (1 + l) ^ 2) := by
      rw [hsplit]; field_simp; ring
    rw [e]
    have h14 := mul_le_mul_of_nonneg_right hsl (show 0 ≤ 1 + l by linarith)
    have h15 : 0 ≤ Real.sqrt n * (1 + l) ^ 2 := by positivity
    linarith
  have h1 := (tendsto_M a a (hbase.mono fun n h => h.2.2.2.2.2)
    (hbase.mono fun n h => h.2.2.2.2.2) ha0 ha0 hH).mul hratio
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) * Real.exp (-lam n (a n) (a n)) ≠ 0 := (mul_pos hn' (Real.exp_pos _)).ne'
  exact div_mul_div_cancel₀ this

/-- At `a = b = ⌊√n⌋` the guaranteed proportion of distinct symbols tends to `1 - 1/e`. -/
theorem tendsto_G_sqrt :
    Tendsto (fun n : ℕ => (G n (Nat.sqrt n) (Nat.sqrt n) : ℝ) / n) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  have hsqrt : ∀ n : ℕ, 0 < n → (Nat.sqrt n : ℝ) ≤ Real.sqrt n ∧
      Real.sqrt n - 1 < Nat.sqrt n := by
    intro n _
    refine ⟨Real.nat_sqrt_le_real_sqrt, ?_⟩
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := n)
    linarith
  have h0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h1 : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
    have h2 := h0.const_sub 1
    rw [sub_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [le_div_iff₀ hs, sub_mul, inv_mul_cancel₀ hs.ne', one_mul]
      exact (hsqrt n hn).2.le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [div_le_one hs]; exact (hsqrt n hn).1
  have ha0 : Tendsto (fun n => (Nat.sqrt n : ℝ) / n) atTop (𝓝 0) := by
    have h2 := h1.mul h0
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hn'.le]
  have hlam : Tendsto (fun n => lam n (Nat.sqrt n) (Nat.sqrt n)) atTop (𝓝 1) := by
    have h2 := h1.mul h1
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lam, div_mul_div_comm, Real.mul_self_sqrt hn'.le]
  have hlim := hlam.neg.rexp.const_sub 1
  have hpos : ∀ᶠ n in atTop, 1 ≤ Nat.sqrt n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Nat.le_sqrt.2 (by omega)
  have h3 := (tendsto_G _ _ hpos hpos ha0 ha0).mul hlim
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hlam.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with n h4 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 1 - Real.exp (-lam n (Nat.sqrt n) (Nat.sqrt n)) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos h4))).ne'
  field_simp

/-- Below the critical size some Latin square leaves many symbols missing in every choice: for
`0 < ε < 1` and at most `(1-ε) √(n log n / 2)` rows and columns, at least
`½ n^{1-(1-ε)²/2}` symbols are missed. -/
theorem exists_square_many_missed (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ n : ℕ in atTop,
    ∃ L : Square n, IsLatin L ∧ ∀ X Y : Finset (Fin n),
      (X.card : ℝ) ≤ (1 - ε) * Real.sqrt (n * Real.log n / 2) →
      (Y.card : ℝ) ≤ (1 - ε) * Real.sqrt (n * Real.log n / 2) →
      (n : ℝ) ^ (1 - (1 - ε) ^ 2 / 2) / 2 ≤ missed L X Y := by
  set c : ℝ := (1 - ε) ^ 2 / 2 with hc
  have hc0 : 0 < c := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hc2 : c < 1 / 2 := by
    have : (1 - ε) ^ 2 < 1 := pow_lt_one₀ (by linarith) (by linarith) two_ne_zero
    rw [hc]; linarith
  have h := (tendsto_M_example c hc0 hc2).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_gt_atTop 0, eventually_one_add_log_pow_le 1 one_pos,
    hlog.eventually_ge_atTop 0] with n h hn hln hl0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℕ := ⌊Real.sqrt (c * n * Real.log n)⌋₊ with ha
  have hP : 0 < (n : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hn' _
  rw [lt_div_iff₀ hP] at h
  have han : a ≤ n := by
    have h1 : c * n * Real.log n ≤ (n : ℝ) ^ 2 := by
      rw [pow_one, one_mul] at hln
      have h2 := mul_le_mul_of_nonneg_left (show Real.log n ≤ n by linarith) hn'.le
      have h3 : c * (n * Real.log n) ≤ 1 * (n * Real.log n) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hn'.le hl0)
      rw [sq]; linarith
    have h4 : (a : ℝ) ≤ n := (Nat.floor_le (Real.sqrt_nonneg _)).trans
      ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hn'.le))
    exact_mod_cast h4
  have hMpos : 0 < M n a a := by
    exact_mod_cast lt_trans (mul_pos (by norm_num) hP) h
  obtain ⟨L, hL, hLm⟩ := Finset.exists_mem_eq_sup (latinSquares n)
    (by
      obtain ⟨L, hL⟩ := exists_isLatin n
      exact ⟨L, mem_latinSquares.2 hL⟩) (fun L => minMissed L a a)
  refine ⟨L, mem_latinSquares.1 hL, fun X Y hX hY => ?_⟩
  have hside : ∀ Z : Finset (Fin n), (Z.card : ℝ) ≤ (1 - ε) * Real.sqrt (n * Real.log n / 2) →
      Z.card ≤ a := by
    intro Z hZ
    refine Nat.le_floor (hZ.trans_eq ?_)
    have e : c * n * Real.log n = (1 - ε) ^ 2 * (n * Real.log n / 2) := by rw [hc]; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  obtain ⟨X', h1, -, h2⟩ := exists_subsuperset_card_eq (subset_univ X) (hside X hX)
    (by simpa using han)
  obtain ⟨Y', h3, -, h4⟩ := exists_subsuperset_card_eq (subset_univ Y) (hside Y hY)
    (by simpa using han)
  have h5 : M n a a ≤ missed L X Y := by
    rw [M, hLm]
    exact (minMissed_le h2 h4).trans (missed_antitone h1 h3)
  have h6 : (M n a a : ℝ) ≤ missed L X Y := by exact_mod_cast h5
  linarith

end LatinSquareSymbolCoverage
