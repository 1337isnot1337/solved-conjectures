import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact
import Conjectures.VolterraValues.Defs

/-!
# Compact sets of capacity zero and small polynomials

A compact plane set has capacity zero if and only if for every `ε > 0` there is a monic polynomial
of some degree `N ≥ 1` with values of modulus at most `ε ^ N` on the set. Consequences: there
are arbitrarily small circles around every point that avoid the set, a closed polar set stays polar
under `w ↦ 1 / (w - a)` when the point `0` is added, and there is an uncountable compact polar set.
-/

open Set Metric Real Filter Topology MeasureTheory

namespace VolterraValues

open DiscriminantsAndCapacity

/-- For every `ε > 0` a monic polynomial of positive degree `N`, given by its zeros, is at most
`ε ^ N` on `Q`. -/
def SmallPoly (Q : Set ℂ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∃ x : Fin N → ℂ, ∀ z ∈ Q, ∏ i, ‖z - x i‖ ≤ ε ^ N

/-- For a nonempty compact set of capacity zero the zeros can be taken in the set. -/
theorem exists_small_zeros {Q : Set ℂ} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (hcap : logCapacity Q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ x : Fin N → ℂ, (∀ i, x i ∈ Q) ∧ ∀ z ∈ Q, ∏ i, ‖z - x i‖ ≤ ε ^ N := by
  by_cases hfin : Q.Finite
  · have : Fintype Q := hfin.fintype
    have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.2 hne.to_subtype
    let e := Fintype.equivFin Q
    refine ⟨Fintype.card Q, hcard, fun i => (e.symm i : ℂ), fun i => (e.symm i).2, fun z hz => ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ (e ⟨z, hz⟩)) (by simp)]
    positivity
  · rw [logCapacity_eq hQ] at hcap
    obtain ⟨n, hn, hlt⟩ := exists_diameter_lt Q (R := ε) (by rw [hcap]; exact hε)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpos : 0 < discriminant Q (m + 1) := by
      obtain ⟨t, ht, htc⟩ := (show Q.Infinite from hfin).exists_subset_card_eq (m + 1)
      let e := t.equivFinOfCardEq htc
      refine lt_of_lt_of_le ?_ (pairProduct_le hQ (fun i => (e.symm i : ℂ))
        fun i => ht (e.symm i).2)
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      exact (Finset.ne_of_mem_erase hj) (e.symm.injective (Subtype.ext h)).symm
    obtain ⟨x, hx, hsmall⟩ := exists_zeros hQ m (by omega) hpos hne
    exact ⟨m, by omega, x, hx, fun z hz => (hsmall z hz).trans
      (pow_le_pow_left₀ (diameter_nonneg _ _) hlt.le _)⟩

theorem logCapacity_eq_zero_of_small {Q : Set ℂ} (hQ : IsCompact Q) (h : SmallPoly Q) :
    logCapacity Q = 0 := by
  rw [logCapacity_eq hQ]
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · have h1 := capacity_pow_le (∅ : Set ℂ) (n := 2) le_rfl
    have h2 : discriminant (∅ : Set ℂ) 2 ≤ 0 :=
      discriminant_le le_rfl fun w hw => absurd (hw 0) (by simp)
    by_contra h0
    have hpos : 0 < capacity ∅ := lt_of_le_of_ne (capacity_nonneg ∅) (Ne.symm h0)
    exact absurd (h1.trans h2) (not_le.2 (by positivity))
  by_contra h0
  have hpos : 0 < capacity Q := lt_of_le_of_ne (capacity_nonneg Q) (Ne.symm h0)
  obtain ⟨N, hN, x, hx⟩ := h (capacity Q / 2) (by positivity)
  have h1 : capacity Q ^ N ≤ (capacity Q / 2) ^ N := by
    have hmon : (∏ i, (Polynomial.X - Polynomial.C (x i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hdeg : (∏ i, (Polynomial.X - Polynomial.C (x i))).natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
      simp
    have := capacity_pow_le_of_monic hQ hmon (M := (capacity Q / 2) ^ N) (by positivity)
      (fun z hz => by
        rw [Polynomial.eval_prod, norm_prod]
        simpa using hx z hz) hne
    rwa [hdeg] at this
  exact absurd h1 (not_le.2 (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)))

/-! ### Circles that avoid the set -/

lemma integral_log_sub_ge {r₀ t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r₀) :
    r₀ * Real.log (r₀ / 2) - r₀ ≤ ∫ r in (0 : ℝ)..r₀, Real.log (r - t) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => Real.log x) t, integral_log]
  have h := (Real.convexOn_mul_log).2 (show r₀ - t ∈ Ici (0 : ℝ) by simpa using htr)
    (show t ∈ Ici (0 : ℝ) by simpa using ht)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * (r₀ - t) + 1 / 2 * t = r₀ / 2 := by ring
  rw [e] at h
  rw [zero_sub, Real.log_neg_eq_log]
  linarith

/-- Arbitrarily small circles around any point avoid a set with small polynomials. -/
theorem exists_radius {Q : Set ℂ} (hQ : SmallPoly Q) (q : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r, 0 < r ∧ r < r₀ ∧ Disjoint (sphere q r) Q := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ r ∈ Ioo 0 r₀, ∃ z ∈ Q, ‖z - q‖ = r := fun r hr => by
    obtain ⟨z, hz, hzQ⟩ := Set.not_disjoint_iff.1 (hcon r hr.1 hr.2)
    exact ⟨z, hzQ, by rw [← dist_eq_norm]; exact hz⟩
  set l := Real.log (r₀ / 2) - 2 with hl
  obtain ⟨N, hN, x, hx⟩ := hQ (Real.exp l) (Real.exp_pos l)
  set t : Fin N → ℝ := fun i => max 0 (min ‖x i - q‖ r₀) with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => le_max_left _ _
  have htr : ∀ i, t i ≤ r₀ := fun i => max_le hr₀.le (min_le_right _ _)
  have hint : ∀ i, IntervalIntegrable (fun r => Real.log (r - t i)) volume 0 r₀ := fun i => by
    have := (intervalIntegral.intervalIntegrable_log' (a := 0 - t i) (b := r₀ - t i)).comp_sub_right
      (t i)
    simpa using this
  have hpt : ∀ r ∈ Ioo 0 r₀, (∀ i, r ≠ t i) → ∑ i, Real.log (r - t i) ≤ N * l := by
    intro r hr hne
    obtain ⟨z, hz, hzr⟩ := hall r hr
    have h1 : ∏ i, |r - t i| ≤ Real.exp l ^ N := by
      refine le_trans (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_) (hx z hz)
      have h2 : |r - ‖x i - q‖| ≤ ‖z - x i‖ := by
        rw [← hzr]
        refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
        congr 1; ring
      refine le_trans ?_ h2
      simp only [ht]
      rcases le_total ‖x i - q‖ r₀ with h | h
      · rw [min_eq_left h, max_eq_right (norm_nonneg _)]
      · rw [min_eq_right h, max_eq_right hr₀.le, abs_sub_comm r r₀, abs_sub_comm r,
          abs_of_nonneg (by linarith [hr.2]), abs_of_nonneg (by linarith [hr.2])]
        linarith
    have h2 := Real.log_le_log (Finset.prod_pos fun i _ => abs_pos.2 (sub_ne_zero.2 (hne i))) h1
    rw [Real.log_prod fun i _ => (abs_pos.2 (sub_ne_zero.2 (hne i))).ne', Real.log_pow,
      Real.log_exp] at h2
    simpa [Real.log_abs] using h2
  have h1 : ∫ r in (0 : ℝ)..r₀, ∑ i, Real.log (r - t i) ≤ ∫ _r in (0 : ℝ)..r₀, (N * l : ℝ) := by
    have hsum : IntervalIntegrable (fun r => ∑ i, Real.log (r - t i)) volume 0 r₀ := by
      have := IntervalIntegrable.sum Finset.univ fun i _ => hint i
      rwa [Finset.sum_fn] at this
    refine intervalIntegral.integral_mono_ae_restrict hr₀.le
      hsum intervalIntegrable_const ?_
    have hfin : (insert 0 (insert r₀ (range t))).Countable :=
      ((countable_range t).insert _).insert _
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hfin.ae_notMem volume)] with r hr hr'
    simp only [mem_insert_iff, mem_range, not_or, not_exists] at hr'
    exact hpt r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr'.1), lt_of_le_of_ne hr.2 hr'.2.1⟩
      fun i h => hr'.2.2 i h.symm
  rw [intervalIntegral.integral_finsetSum fun i _ => hint i, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at h1
  have h2 : ∑ _i : Fin N, (r₀ * Real.log (r₀ / 2) - r₀) ≤
      ∑ i, ∫ r in (0 : ℝ)..r₀, Real.log (r - t i) :=
    Finset.sum_le_sum fun i _ => integral_log_sub_ge (ht0 i) (htr i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 := h2.trans h1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (N : ℝ) * r₀ > 0 := by positivity
  rw [hl] at h3
  nlinarith

/-! ### Inversion -/

/-- If `Q` is a closed polar set and `a ∉ Q`, then `{0} ∪ {1 / (w - a) : w ∈ Q}` is polar. -/
theorem isPolar_inversion {Q : Set ℂ} (hQ : IsPolar Q) (hQc : IsClosed Q) {a : ℂ} (ha : a ∉ Q) :
    IsPolar ({0} ∪ (fun w => 1 / (w - a)) '' Q) := by
  intro P hPsub hP
  refine logCapacity_eq_zero_of_small hP fun ε hε => ?_
  obtain ⟨C, hC⟩ := hP.isBounded.exists_norm_le
  set B := max C 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBP : ∀ z ∈ P, ‖z‖ ≤ B := fun z hz => (hC z hz).trans (le_max_left _ _)
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hQc.isOpen_compl a ha
  have hdQ : ∀ w ∈ Q, d ≤ ‖w - a‖ := fun w hw => by
    by_contra h
    exact hball (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h) hw
  -- the part of `P` away from `0` comes from a compact part of `Q`
  set G := B + 1 / d + 1 with hG
  have hG1 : 1 ≤ G := by have : 0 < 1 / d := by positivity
                         linarith
  set η := min (ε ^ 2 / G) 1 with hη
  have hηpos : 0 < η := by positivity
  set Q' := Q ∩ closedBall a (1 / η) with hQ'
  have hQ'c : IsCompact Q' := (isCompact_closedBall a (1 / η)).inter_left hQc
  have hcov : ∀ z ∈ P, η ≤ ‖z‖ → ∃ w ∈ Q', z = 1 / (w - a) := by
    intro z hz hηz
    rcases hPsub hz with h | ⟨w, hw, rfl⟩
    · rw [mem_singleton_iff.1 h, norm_zero] at hηz; linarith
    · refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      have h1 : 0 < ‖w - a‖ := hd.trans_le (hdQ w hw)
      simp only [norm_div, norm_one] at hηz
      rw [le_div_iff₀ hηpos]
      rw [le_div_iff₀ h1] at hηz
      linarith
  have hd1 : ∀ w ∈ Q, ‖1 / (w - a)‖ ≤ 1 / d := fun w hw => by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hd (hdQ w hw)
  rcases Q'.eq_empty_or_nonempty with h0 | hne
  · refine ⟨2, by norm_num, fun _ => 0, fun z hz => ?_⟩
    have h1 : ‖z‖ < η := by
      by_contra h
      obtain ⟨w, hw, -⟩ := hcov z hz (not_lt.1 h)
      rw [h0] at hw; exact hw
    have h2 : η ≤ ε ^ 2 := (min_le_left _ _).trans (div_le_self (by positivity) hG1)
    have h3 : η ≤ 1 := min_le_right _ _
    simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    nlinarith [norm_nonneg z]
  obtain ⟨N, hN, x, hxQ, hx⟩ := exists_small_zeros hQ'c hne (hQ Q' inter_subset_left hQ'c)
    (ε := ε ^ 2 * d ^ 2 / B) (by positivity)
  refine ⟨N + N, by omega, Fin.append (fun _ => 0) fun i => 1 / (x i - a), fun z hz => ?_⟩
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have e : ε ^ (N + N) = (ε ^ 2) ^ N := by rw [← pow_mul]; congr 1; ring
  rw [e]
  rcases lt_or_ge ‖z‖ η with h | h
  · have h1 : ∏ i, ‖z - 1 / (x i - a)‖ ≤ G ^ N := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
        (norm_sub_le _ _).trans (add_le_add (hBP z hz) (hd1 _ (hxQ i).1))).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc ‖z‖ ^ N * ∏ i, ‖z - 1 / (x i - a)‖ ≤ (ε ^ 2 / G) ^ N * G ^ N :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.le.trans (min_le_left _ _)) _) h1
            (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      _ = (ε ^ 2) ^ N := by
          rw [← mul_pow, div_mul_cancel₀ _ (by positivity : G ≠ 0)]
  · obtain ⟨w, hw, rfl⟩ := hcov z hz h
    have hne' : ∀ u ∈ Q, u - a ≠ 0 := fun u hu h0 => ha (sub_eq_zero.1 h0 ▸ hu)
    have h1 : ∏ i, ‖1 / (w - a) - 1 / (x i - a)‖ ≤ (ε ^ 2 * d ^ 2 / B) ^ N * (1 / d ^ 2) ^ N := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hx w hw) (by positivity))
      have : ((1 / d ^ 2 : ℝ)) ^ N = ∏ _i : Fin N, (1 / d ^ 2 : ℝ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      have h2 := hne' w hw.1
      have h3 := hne' _ (hxQ i).1
      have h4 : 1 / (w - a) - 1 / (x i - a) = -((w - x i) * (1 / ((w - a) * (x i - a)))) := by
        field_simp; ring
      rw [h4, norm_neg, norm_mul, norm_div, norm_one, norm_mul]
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
        (norm_nonneg _)
      rw [pow_two]
      exact mul_le_mul (hdQ _ hw.1) (hdQ _ (hxQ i).1) hd.le (norm_nonneg _)
    calc ‖1 / (w - a)‖ ^ N * ∏ i, ‖1 / (w - a) - 1 / (x i - a)‖
        ≤ B ^ N * ((ε ^ 2 * d ^ 2 / B) ^ N * (1 / d ^ 2) ^ N) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBP _ hz) _) h1
            (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      _ = (ε ^ 2) ^ N := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp

/-! ### An uncountable compact polar set -/

/-- The lengths in the construction of the Cantor set. -/
noncomputable def len (n : ℕ) : ℝ := (1 / 4) ^ 3 ^ n

lemma len_pos (n : ℕ) : 0 < len n := by unfold len; positivity

lemma len_add_le (n i : ℕ) : len (n + i) ≤ len n * (1 / 2) ^ i := by
  unfold len
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) i) (by positivity))
  rw [← pow_add]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have h1 : i < 3 ^ i := Nat.lt_pow_self (by norm_num)
  have h2 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_add]
  nlinarith

lemma summable_len (n : ℕ) : Summable fun i => len (n + i) :=
  Summable.of_nonneg_of_le (fun i => (len_pos _).le) (len_add_le n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

lemma tsum_len_le (n : ℕ) : ∑' i, len (n + i) ≤ 2 * len n := by
  refine ((summable_len n).tsum_le_tsum (len_add_le n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_two]
  linarith

/-- The term of the series for the digit `b i`. -/
noncomputable def digit (b : ℕ → Bool) (i : ℕ) : ℂ := if b i then (len i : ℂ) else 0

lemma norm_digit_le (b : ℕ → Bool) (i : ℕ) : ‖digit b i‖ ≤ len i := by
  unfold digit
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (len_pos i).le]
  · simpa using (len_pos i).le

lemma summable_digit (b : ℕ → Bool) : Summable (digit b) :=
  Summable.of_norm_bounded (by simpa using summable_len 0) (norm_digit_le b)

/-- The points of the Cantor set. -/
noncomputable def cantorPoint (b : ℕ → Bool) : ℂ := ∑' i, digit b i

lemma norm_tail_le (b : ℕ → Bool) (n : ℕ) :
    ‖cantorPoint b - ∑ i ∈ Finset.range n, digit b i‖ ≤ 2 * len n := by
  have h := (summable_digit b).sum_add_tsum_nat_add n
  rw [cantorPoint, ← h, add_sub_cancel_left]
  refine (tsum_of_norm_bounded (summable_len n).hasSum fun i => ?_).trans (tsum_len_le n)
  rw [add_comm n i]; exact norm_digit_le b _

lemma cantorPoint_injective : Function.Injective cantorPoint := by
  intro b b' h
  by_contra hne
  have hex : ∃ n, b n ≠ b' n := Function.ne_iff.1 hne
  classical
  set n := Nat.find hex with hn
  have h1 : b n ≠ b' n := Nat.find_spec hex
  have h2 : ∀ i < n, b i = b' i := fun i hi => not_not.1 (Nat.find_min hex hi)
  have h3 := norm_tail_le b (n + 1)
  have h4 := norm_tail_le b' (n + 1)
  rw [Finset.sum_range_succ] at h3 h4
  have h5 : ∑ i ∈ Finset.range n, digit b i = ∑ i ∈ Finset.range n, digit b' i :=
    Finset.sum_congr rfl fun i hi => by
      unfold digit; rw [h2 i (Finset.mem_range.1 hi)]
  have h6 : ‖digit b n - digit b' n‖ = len n := by
    unfold digit
    cases hb : b n <;> cases hb' : b' n
    · exact absurd (hb.trans hb'.symm) h1
    · simp [abs_of_pos (len_pos n)]
    · simp [abs_of_pos (len_pos n)]
    · exact absurd (hb.trans hb'.symm) h1
  have h7 : ‖digit b n - digit b' n‖ ≤ 2 * len (n + 1) + 2 * len (n + 1) := by
    rw [h, h5] at h3
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h4 h3))
    congr 1; ring
  have h8 : len (n + 1) = len n ^ 3 := by unfold len; rw [← pow_mul, pow_succ]
  have h9 : len n ≤ 1 / 4 := by
    unfold len
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.one_le_pow n 3 (by norm_num))).trans (by norm_num)
  rw [h6, h8] at h7
  have h10 := len_pos n
  have h11 : len n ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith

lemma continuous_cantorPoint : Continuous cantorPoint := by
  refine continuous_tsum (fun i => ?_) (by simpa using summable_len 0) fun i b => norm_digit_le b i
  unfold digit
  exact (continuous_of_discreteTopology (f := fun c : Bool => if c then (len i : ℂ) else 0)).comp
    (continuous_apply i)

lemma norm_cantorPoint_le (b : ℕ → Bool) : ‖cantorPoint b‖ ≤ 1 := by
  have := norm_tail_le b 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at this
  refine this.trans ?_
  norm_num [len]

/-- There is an uncountable compact polar set. -/
theorem exists_uncountable_polar : ∃ Q : Set ℂ, IsCompact Q ∧ IsPolar Q ∧ ¬ Q.Countable := by
  have hc : IsCompact (range cantorPoint) := isCompact_range continuous_cantorPoint
  refine ⟨range cantorPoint, hc, fun Q hQ hQc => logCapacity_eq_zero_of_small hQc fun ε hε => ?_,
    fun h => ?_⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
      |>.eventually_ge_atTop ((k : ℝ) + 2)).exists
    have hexp : 1 + 2 ^ n + k * 2 ^ n ≤ 3 ^ n := by
      have h1 : (0 : ℝ) < 2 ^ n := by positivity
      have h2 : (3 / 2 : ℝ) ^ n * 2 ^ n = 3 ^ n := by rw [← mul_pow]; norm_num
      have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) + 2 ^ n + k * 2 ^ n ≤ 3 ^ n := by rw [← h2]; nlinarith
      exact_mod_cast h4
    let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
    let ext' : (Fin n → Bool) → ℕ → Bool := fun c i => if h : i < n then c ⟨i, h⟩ else false
    let y : (Fin n → Bool) → ℂ := fun c => cantorPoint (ext' c)
    refine ⟨2 ^ n, Nat.one_le_two_pow, fun j => y (e.symm j), fun z hz => ?_⟩
    obtain ⟨b, rfl⟩ := hQ hz
    rw [Equiv.prod_comp e.symm fun c => ‖cantorPoint b - y c‖]
    let c₀ : Fin n → Bool := fun i => b i
    have h0 : ‖cantorPoint b - y c₀‖ ≤ 2 * len n := by
      have h1 : y c₀ = ∑ i ∈ Finset.range n, digit b i := by
        simp only [y, cantorPoint]
        rw [tsum_eq_sum (s := Finset.range n)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [digit, ext', c₀, Finset.mem_range.1 hi]
        · intro i hi
          simp [digit, ext', Finset.mem_range.not.1 hi]
      rw [h1]; exact norm_tail_le b n
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
    have h2 : ∏ c ∈ Finset.univ.erase c₀, ‖cantorPoint b - y c‖ ≤ 2 ^ (2 ^ n - 1) := by
      refine (Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) (g := fun _ => 2) fun c _ => ?_).trans ?_
      · exact (norm_sub_le _ _).trans (by
          linarith [norm_cantorPoint_le b, norm_cantorPoint_le (ext' c)])
      · simp [Finset.card_erase_of_mem]
    calc _ ≤ 2 * len n * 2 ^ (2 ^ n - 1) :=
          mul_le_mul h0 h2 (Finset.prod_nonneg fun c _ => norm_nonneg _)
            (by have := len_pos n; positivity)
      _ = len n * 2 ^ 2 ^ n := by
          have : (2 : ℝ) ^ 2 ^ n = 2 ^ (2 ^ n - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
          rw [this]; ring
      _ ≤ (1 / 2) ^ (2 ^ n + k * 2 ^ n) * 2 ^ 2 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      _ = ((1 / 2) ^ k) ^ 2 ^ n := by
          rw [pow_add, mul_right_comm, ← mul_pow, ← pow_mul]; norm_num
      _ ≤ ε ^ 2 ^ n := pow_le_pow_left₀ (by positivity) hk.le _
  · have h1 : Countable (range cantorPoint) := h.to_subtype
    have h2 : Countable (ℕ → Bool) := Function.Injective.countable
      (f := fun b => (⟨cantorPoint b, b, rfl⟩ : range cantorPoint))
      fun b b' hb => cantorPoint_injective (congrArg Subtype.val hb)
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf fun n => !(f n n)
    have := congrFun hn n
    simp at this

end VolterraValues
