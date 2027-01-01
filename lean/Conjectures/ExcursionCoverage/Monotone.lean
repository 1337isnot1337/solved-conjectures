import Conjectures.ExcursionCoverage.Blocks

/-! # Eventually nondecreasing counts -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ExcursionCoverage

lemma log_step_le {n : ℕ} (hn : 1 ≤ n) : Real.log (n + 1 : ℕ) - Real.log n ≤ 1 / n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  push_cast; field_simp; ring

lemma le_log_step {n : ℕ} (hn : 1 ≤ n) : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n + 1 : ℕ) - Real.log n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1 : ℕ) by positivity)
  rw [Real.log_div hp.ne' (by positivity)] at h
  have e : (n : ℝ) / (n + 1 : ℕ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
  linarith

lemma log_le_sum {p q : ℕ} (hp : 1 ≤ p) (h : p ≤ q) :
    Real.log q - Real.log p ≤ ∑ n ∈ Finset.Ico p q, 1 / (n : ℝ) := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q hq ih => rw [Finset.sum_Ico_succ_top hq]; linarith [log_step_le (hp.trans hq)]

lemma sum_le_log {p q : ℕ} (hp : 1 ≤ p) (h : p ≤ q) :
    ∑ n ∈ Finset.Icc p q, 1 / (n : ℝ) ≤ 1 / p + (Real.log q - Real.log p) := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q hq ih => rw [Finset.sum_Icc_succ_top (by omega)]; linarith [le_log_step (hp.trans hq)]

/-- The weight `k/n` summed over one cell of rank `k`, at times `n ≥ k`. -/
lemma cell_sum {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (F : Finset ℕ)
    (hF : ∀ n ∈ F, k ≤ n ∧ ⌊(k : ℝ) * Real.log n⌋₊ = i) : ∑ n ∈ F, (k : ℝ) / n ≤ 2 := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  set p := F.min' hne
  set q := F.max' hne
  have hp := hF p (F.min'_mem hne)
  have hq := hF q (F.max'_mem hne)
  have hpp : (0 : ℝ) < p := hkp.trans_le (by exact_mod_cast hp.1)
  have h1 : ∑ n ∈ F, 1 / (n : ℝ) ≤ 1 / p + (Real.log q - Real.log p) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.2
      ⟨F.min'_le n hn, F.le_max' n hn⟩) fun _ _ _ => by positivity).trans
      (sum_le_log (hk.trans hp.1) (F.min'_le _ (F.max'_mem hne)))
  have a1 := Nat.floor_le (show 0 ≤ (k : ℝ) * Real.log p from
    mul_nonneg hkp.le (Real.log_natCast_nonneg p))
  have a2 := Nat.lt_floor_add_one ((k : ℝ) * Real.log q)
  rw [hp.2] at a1; rw [hq.2] at a2
  have a3 : (k : ℝ) / p ≤ 1 := (div_le_one hpp).2 (by exact_mod_cast hp.1)
  calc ∑ n ∈ F, (k : ℝ) / n = k * ∑ n ∈ F, 1 / (n : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ k * (1 / p + (Real.log q - Real.log p)) := by gcongr
    _ = k / p + (k * Real.log q - k * Real.log p) := by ring
    _ ≤ 2 := by linarith

/-- The summand of the series over times. -/
noncomputable def tt (f : ℕ → ℕ) (x : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((f n : ℝ) / n) * ENNReal.ofReal (w x (f n))

lemma tt_eq (f : ℕ → ℕ) (x : ℝ) (n : ℕ) :
    tt f x n = ENNReal.ofReal (√(f n : ℝ) / n * Real.exp (-(rate x * f n))) := by
  rw [tt, ← ENNReal.ofReal_mul (by positivity), w]
  congr 1
  have : (f n : ℝ) * (√(f n : ℝ))⁻¹ = √(f n : ℝ) := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  calc _ = ((f n : ℝ) * (√(f n : ℝ))⁻¹) / n * Real.exp (-(f n * rate x)) := by ring
    _ = _ := by rw [this, mul_comm (rate x)]

lemma w_summable {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∑' k, ENNReal.ofReal (w x k) < ⊤ := by
  have hI := rate_pos h0 h1
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_)
    (lt_top_iff_ne_top.2 (poly_exp_summable hI 0 0).tsum_ofReal_ne_top)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simpa using w_le_exp (x := x) (show 1 ≤ k from hk)

open Classical in
/-- Convergence over cells implies convergence over times, for every count. -/
lemma times_of_ser {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (f : ℕ → ℕ) (h : ser f x < ⊤) :
    ∑' n, tt f x n < ⊤ := by
  have hI := rate_pos h0 h1
  -- times at which the count exceeds the time
  have hsm : Summable fun k : ℕ => (k : ℝ) * Real.exp (-(k * rate x)) := by
    refine (Real.summable_pow_mul_exp_neg_nat_mul 1 hI).congr fun k => ?_
    rw [pow_one, show -(rate x) * (k : ℝ) = -(k * rate x) by ring]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ k : ℕ, (k : ℝ) ^ 1 * Real.exp (-(k * (rate x / 2))) ≤ D := by
    have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 1 (half_pos hI)).tendsto_atTop_zero.bddAbove_range
    obtain ⟨D, hD⟩ := h2
    refine ⟨D, fun k => ?_⟩
    have := hD ⟨k, rfl⟩
    rwa [show -((k : ℝ) * (rate x / 2)) = -(rate x / 2) * k by ring]
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  have hsplit : ∀ n, tt f x n ≤ (if 1 ≤ f n ∧ f n ≤ n then tt f x n else 0) +
      ENNReal.ofReal (D * Real.exp (-(rate x / 2) * n)) := by
    intro n
    by_cases hc : 1 ≤ f n ∧ f n ≤ n
    · rw [ite_eq_left hc]; exact le_self_add
    · rw [ite_eq_right hc, zero_add]
      rcases Nat.eq_zero_or_pos (f n) with hz | hz
      · simp [tt, hz]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [tt]
      have hnf : n < f n := by
        by_contra hh; exact hc ⟨hz, not_lt.1 hh⟩
      rw [tt, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnf' : (n : ℝ) ≤ f n := by exact_mod_cast hnf.le
      have h3 : (f n : ℝ) / n ≤ f n := div_le_self (Nat.cast_nonneg _) hn1
      have h4 := hD (f n)
      rw [pow_one] at h4
      have h5 := w_pos x (show 1 ≤ f n from hz)
      calc _ ≤ (f n : ℝ) * Real.exp (-(f n * rate x)) := by gcongr; exact w_le_exp hz
        _ = ((f n : ℝ) * Real.exp (-(f n * (rate x / 2)))) * Real.exp (-(rate x / 2) * f n) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ D * Real.exp (-(rate x / 2) * n) := by
            refine mul_le_mul h4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hD0
            have : rate x / 2 * n ≤ rate x / 2 * f n := by gcongr
            linarith
  have hg : Summable fun n : ℕ => D * Real.exp (-(rate x / 2) * n) := by
    refine Summable.mul_left D ((Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hI)).congr fun n => ?_)
    rw [pow_zero, one_mul]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hsplit) ?_
  rw [ENNReal.tsum_add]
  refine ENNReal.add_lt_top.2 ⟨?_, lt_top_iff_ne_top.2 hg.tsum_ofReal_ne_top⟩
  refine lt_of_le_of_lt (b := 2 * ser f x) ?_ (ENNReal.mul_lt_top (by simp) h)
  have e1 : ∀ n, (if 1 ≤ f n ∧ f n ≤ n then tt f x n else 0) =
      ∑' p : ℕ × ℕ, if p = (f n, ⌊(f n : ℝ) * Real.log n⌋₊) then
        (if 1 ≤ f n ∧ f n ≤ n then tt f x n else 0) else 0 := fun n => by rw [tsum_ite_eq]
  rw [tsum_congr e1, ENNReal.tsum_comm, ser_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  obtain ⟨k, i⟩ := p
  set T := {n : ℕ | (k, i) = (f n, ⌊(f n : ℝ) * Real.log n⌋₊) ∧ 1 ≤ f n ∧ f n ≤ n} with hT
  have hTk : ∀ n ∈ T, f n = k ∧ 1 ≤ k ∧ k ≤ n ∧ ⌊(k : ℝ) * Real.log n⌋₊ = i := by
    rintro n ⟨h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := Prod.mk.injEq _ _ _ _ ▸ h2
    subst h5; exact ⟨rfl, h3, h4, h6.symm⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have e2 : ∑ n ∈ F, (if (k, i) = (f n, ⌊(f n : ℝ) * Real.log n⌋₊) then
      (if 1 ≤ f n ∧ f n ≤ n then tt f x n else 0) else 0) =
      ∑ n ∈ F.filter (· ∈ T), ENNReal.ofReal ((k : ℝ) / n) * ENNReal.ofReal (w x k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ite_and]
    by_cases hn : n ∈ T
    · rw [ite_eq_left hn, ite_eq_left (show _ ∧ _ from hn), tt, (hTk n hn).1]
    · rw [ite_eq_right hn, ite_eq_right (show ¬(_ ∧ _) from hn)]
  rw [e2, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  rcases (F.filter (· ∈ T)).eq_empty_or_nonempty with he | ⟨n, hn⟩
  · rw [he]; simp
  have hnT := hTk n (Finset.mem_filter.1 hn).2
  have hO : (k, i) ∈ Occ f := ⟨hnT.2.1, n, hnT.2.1.trans hnT.2.2.1, hnT.1, hnT.2.2.2⟩
  rw [ite_eq_left hO]
  gcongr
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (cell_sum hnT.2.1 i _ fun n hn =>
    (hTk n (Finset.mem_filter.1 hn).2).2.2)

open Classical in
/-- The number of cells met by a plateau. -/
lemma plateau {f : ℕ → ℕ} {M : ℕ} (hM : 1 ≤ M) (hf : ∀ m n, M ≤ m → m ≤ n → f m ≤ f n) (k : ℕ) :
    (N f k : ℝ≥0∞) ≤ (∑ n ∈ Finset.range M, if f n = k then 1 else 0) + 2 +
      ∑' n, if f n = k then ENNReal.ofReal ((k : ℝ) / n) else 0 := by
  set c : ℕ → ℕ := fun n => ⌊(k : ℝ) * Real.log n⌋₊ with hc
  rw [N, ← ENNReal.tsum_set_one, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hF : ∀ i : cells f k, ∃ n : ℕ, 1 ≤ n ∧ f n = k ∧ c n = i := fun i => i.2
  choose g hg1 hg2 hg3 using hF
  have hginj : Function.Injective g := fun i j hij => Subtype.ext (by rw [← hg3 i, ← hg3 j, hij])
  set G := F.image g with hG
  have hcard : F.card = G.card := (Finset.card_image_of_injective F hginj).symm
  have hcG : Set.InjOn c (G : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    rw [hg3, hg3] at hab; rw [Subtype.ext hab]
  have hGk : ∀ n ∈ G, 1 ≤ n ∧ f n = k := fun n hn => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn; exact ⟨hg1 i, hg2 i⟩
  rw [hcard, ← Finset.card_filter_add_card_filter_not (s := G) (fun n => n < M), Nat.cast_add, add_assoc]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_boole]
    refine Nat.cast_le.2 (Finset.card_le_card fun n hn => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, (hGk n h1).2⟩
  set G' := G.filter fun n => ¬ n < M with hG'
  rcases G'.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  set p := G'.min' hne
  set q := G'.max' hne
  have hp := Finset.mem_filter.1 (G'.min'_mem hne)
  have hq := Finset.mem_filter.1 (G'.max'_mem hne)
  have hpM : M ≤ p := not_lt.1 hp.2
  have hpq : p ≤ q := G'.min'_le _ (G'.max'_mem hne)
  have hpl : ∀ n, p ≤ n → n ≤ q → f n = k := fun n h1 h2 => le_antisymm
    ((hf n q (hpM.trans h1) h2).trans (hGk q hq.1).2.le) ((hGk p hp.1).2.ge.trans (hf p n hpM h1))
  have hcm : ∀ a b : ℕ, 1 ≤ a → a ≤ b → c a ≤ c b := fun a b h1 h2 => by
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (Nat.cast_nonneg _))
    · exact_mod_cast h1
    · exact_mod_cast h2
  have h3 : G'.card ≤ c q + 1 - c p := by
    rw [← Nat.card_Icc]
    refine Finset.card_le_card_of_injOn c (fun n hn => ?_) (hcG.mono (Finset.filter_subset _ _))
    have h4 := G'.min'_le n hn; have h5 := G'.le_max' n hn
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hcm _ _ (hM.trans hpM) h4, hcm _ _ (hM.trans (hpM.trans h4)) h5⟩)
  have h6 : (G'.card : ℝ) ≤ 2 + ∑ n ∈ Finset.Ico p q, (k : ℝ) / n := by
    have h7 : (G'.card : ℝ) ≤ c q + 1 - c p := by
      have := hcm p q (hM.trans hpM) hpq
      have h8 : G'.card + c p ≤ c q + 1 := by omega
      have : (G'.card : ℝ) + c p ≤ c q + 1 := by exact_mod_cast h8
      linarith
    have a1 := Nat.floor_le (show 0 ≤ (k : ℝ) * Real.log q from
      mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg q))
    have a2 := Nat.lt_floor_add_one ((k : ℝ) * Real.log p)
    have a3 := mul_le_mul_of_nonneg_left (log_le_sum (hM.trans hpM) hpq) (Nat.cast_nonneg (α := ℝ) k)
    have a4 : (k : ℝ) * ∑ n ∈ Finset.Ico p q, 1 / (n : ℝ) = ∑ n ∈ Finset.Ico p q, (k : ℝ) / n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [a4, mul_sub] at a3
    change (c q : ℝ) ≤ _ at a1
    change _ < (c p : ℝ) + 1 at a2
    linarith
  calc ((G'.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal G'.card := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (2 + ∑ n ∈ Finset.Ico p q, (k : ℝ) / n) := ENNReal.ofReal_le_ofReal h6
    _ = 2 + ∑ n ∈ Finset.Ico p q, ENNReal.ofReal ((k : ℝ) / n) := by
        rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun n _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]; simp
    _ = 2 + ∑ n ∈ Finset.Ico p q, if f n = k then ENNReal.ofReal ((k : ℝ) / n) else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [ite_eq_left (hpl n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2.le)]
    _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _

/-- **Display (2).** -/
lemma ser_iff_times {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {f : ℕ → ℕ}
    (hf : ∃ M, ∀ m n, M ≤ m → m ≤ n → f m ≤ f n) : ser f x < ⊤ ↔ ∑' n, tt f x n < ⊤ := by
  classical
  refine ⟨times_of_ser h0 h1 f, fun h => ?_⟩
  obtain ⟨M0, hM0⟩ := hf
  have hM := fun m n (h1 : M0 + 1 ≤ m) => hM0 m n (by omega)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => mul_le_mul' (plateau (by omega) hM k) le_rfl) ?_
  simp only [add_mul, ENNReal.tsum_add, Finset.sum_mul, ite_mul, one_mul, zero_mul, ← ENNReal.tsum_mul_right,
    ENNReal.tsum_mul_left]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top (by simp) (w_summable h0 h1)⟩, ?_⟩
  · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine ENNReal.sum_lt_top.2 fun n _ => ?_
    simp_rw [eq_comm (a := f n)]
    rw [tsum_ite_eq (f n) fun k => ENNReal.ofReal (w x k)]; exact ENNReal.ofReal_lt_top
  · rw [ENNReal.tsum_comm]
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun n => ?_)) h
    simp_rw [eq_comm (a := f n)]
    rw [tsum_ite_eq (f n) fun k : ℕ => ENNReal.ofReal ((k : ℝ) / n) * ENNReal.ofReal (w x k), tt]

end ExcursionCoverage
