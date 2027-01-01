import Conjectures.ExcursionCoverage.Diverge
import Mathlib.Analysis.PSeries

/-! # Convergence of the series gives coverage at all large times -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ExcursionCoverage

/-- The times of a cell of positive rank are bounded. -/
lemma cell_finite {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    {n : ℕ | 1 ≤ n ∧ ⌊(k : ℝ) * Real.log n⌋₊ = i}.Finite := by
  refine (finite_Iic ⌈Real.exp (i + 1)⌉₊).subset fun n hn => ?_
  obtain ⟨hn1, hi⟩ := hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := Nat.lt_floor_add_one ((k : ℝ) * Real.log n)
  rw [hi] at h1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : Real.log n ≤ k * Real.log n := le_mul_of_one_le_left (Real.log_natCast_nonneg n) hk1
  have h3 : (n : ℝ) ≤ Real.exp (i + 1) := by
    rw [← Real.log_le_iff_le_exp hnp]; linarith
  have h4 : (n : ℝ) ≤ ⌈Real.exp (i + 1)⌉₊ := h3.trans (Nat.le_ceil _)
  exact_mod_cast h4

/-- The failures in one cell, at times in the range of the one-time bound. -/
def Dk (K x : ℝ) (k i : ℕ) : Set (ℕ → ℤ) :=
  ⋃ n ∈ {n : ℕ | 1 ≤ n ∧ K * k ^ 5 ≤ n ∧ ⌊(k : ℝ) * Real.log n⌋₊ = i}, Ev k n (x * n)

lemma cell_bound {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ C > 0, ∃ K : ℝ, 1 ≤ K ∧
    ∀ k i : ℕ, 1 ≤ k → W (Dk K x k i) ≤ ENNReal.ofReal (C * w x k) := by
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h0' : 0 < x * Real.exp (-1) := by positivity
  have h01 : x * Real.exp (-1) ≤ x := mul_le_of_le_one_right h0.le he
  obtain ⟨C1, hC1, K, hK, hup⟩ := one_upper h0' h01 h1
  obtain ⟨C2, hC2, hsh⟩ := w_shift h0' h01 h1 1
  refine ⟨C1 * C2, by positivity, K, hK, fun k i hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  set s := {n : ℕ | 1 ≤ n ∧ K * k ^ 5 ≤ n ∧ ⌊(k : ℝ) * Real.log n⌋₊ = i} with hs
  have hfin : s.Finite := (cell_finite hk i).subset fun n hn => ⟨hn.1, hn.2.2⟩
  rcases s.eq_empty_or_nonempty with he' | hne
  · rw [Dk, ← hs, he']; simp
  obtain ⟨m, hm, hmax⟩ := hfin.exists_maximalFor id s hne
  have hmax' : ∀ n ∈ s, n ≤ m := fun n hn => by
    by_contra hc; push Not at hc
    exact absurd (hmax hn hc.le) (not_le.2 hc)
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm.1
  set y := x * Real.exp (-(1 / k)) with hy
  have hk2 : (1 : ℝ) / k ≤ 1 := (div_le_one hkp).2 hk1
  have hyI : y ∈ Icc (x * Real.exp (-1)) x := by
    refine ⟨?_, mul_le_of_le_one_right h0.le (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) < 1 / k := by positivity
      linarith))⟩
    rw [hy]; gcongr
  have hsub : Dk K x k i ⊆ Ev k m (y * m) := by
    refine iUnion₂_subset fun n hn => Ev_mono le_rfl (hmax' n hn) ?_
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn.1
    have a1 := Nat.floor_le (show 0 ≤ (k : ℝ) * Real.log n from
      mul_nonneg hkp.le (Real.log_natCast_nonneg n))
    have a2 := Nat.lt_floor_add_one ((k : ℝ) * Real.log m)
    rw [hn.2.2] at a1
    rw [hm.2.2] at a2
    have a3 : Real.log m - 1 / k ≤ Real.log n := by
      refine le_of_mul_le_mul_left ?_ hkp
      rw [mul_sub, mul_one_div_cancel hkp.ne']; linarith
    have a4 : Real.exp (-(1 / k)) * m ≤ n := by
      calc _ = Real.exp (Real.log m - 1 / k) := by
            rw [sub_eq_neg_add, Real.exp_add, Real.exp_log hmp]
        _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.2 a3
        _ = n := Real.exp_log hnp
    rw [hy, mul_assoc]; gcongr
  have hK4 : K * k ^ 4 ≤ m := by
    refine le_trans ?_ hm.2.1
    gcongr 1
    exact pow_le_pow_right₀ hk1 (by norm_num)
  refine (measure_mono hsub).trans ((hup y hyI k hk m hK4).trans (ENNReal.ofReal_le_ofReal ?_))
  have h5 := hsh y hyI x ⟨h01, le_rfl⟩ k hk (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hyI.2])]
    have h6 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / k)) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ))); linarith
    have h7 : x * (1 - 1 / k) ≤ y := mul_le_mul_of_nonneg_left h6 h0.le
    have h8 : x * (1 / k) ≤ 1 * (1 / k) := by gcongr
    linarith)
  calc _ ≤ C1 * (C2 * w x k) := by gcongr
    _ = _ := by ring

/-- Failures at times too early for their rank. -/
lemma high_bound {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {K : ℝ} (hK : 1 ≤ K) : ∃ C > 0, ∃ M : ℕ, 1 ≤ M ∧
    ∀ k n : ℕ, M ≤ n → (n : ℝ) < K * k ^ 5 → W (Ev k n (x * n)) ≤ ENNReal.ofReal (C * (1 / (n : ℝ) ^ 2)) := by
  obtain ⟨C1, hC1, K1, hK1, hup⟩ := one_upper h0 le_rfl h1
  have hI := rate_pos h0 h1
  set I := rate x with hId
  set L := max K K1 with hL
  have hL1 : 1 ≤ L := hK.trans (le_max_left _ _)
  have hL0 : 0 < L := by linarith
  set D := Real.exp I * ((Nat.factorial 10 : ℕ) / I ^ 10) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨C1 * (D * L ^ 2), by positivity, max 1 ⌈L⌉₊, le_max_left _ _, fun k n hn hk => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnL : L ≤ n := (Nat.le_ceil L).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hex : ∃ j : ℕ, (n : ℝ) < L * j ^ 5 := ⟨k, hk.trans_le (by gcongr; exact le_max_left _ _)⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ k := Nat.find_min' hex (hk.trans_le (by gcongr; exact le_max_left _ _))
  have hmin : ∀ j, j < Nat.find hex → L * (j : ℝ) ^ 5 ≤ n := fun j hj => not_lt.1 (Nat.find_min hex hj)
  set j := Nat.find hex with hj
  have hj2 : 2 ≤ j := by
    by_contra hc
    have : j = 0 ∨ j = 1 := by omega
    rcases this with h | h <;> rw [h] at hspec <;> norm_num at hspec <;> linarith
  obtain ⟨q, hq⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqn : K1 * (q : ℝ) ^ 4 ≤ n := by
    refine le_trans ?_ (hmin q (by omega))
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hq1' (by norm_num)) (by positivity) hL0.le
  refine (measure_mono (Ev_mono (by omega : q ≤ k) le_rfl le_rfl)).trans
    ((hup x ⟨le_rfl, le_rfl⟩ q hq1 n hqn).trans (ENNReal.ofReal_le_ofReal ?_))
  have hjp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have e1 : Real.exp (-(q * I)) ≤ D / j ^ 10 := by
    have e2 : Real.exp (-(q * I)) = Real.exp I * Real.exp (-(j * I)) := by
      rw [← Real.exp_add, hq]; congr 1; push_cast; ring
    have e3 := Real.pow_div_factorial_le_exp (x := j * I) (by positivity) 10
    rw [e2, Real.exp_neg]
    calc _ ≤ Real.exp I * ((j * I) ^ 10 / (Nat.factorial 10 : ℕ))⁻¹ := by gcongr
      _ = _ := by rw [hD]; field_simp
  have e4 : 1 / (j : ℝ) ^ 10 ≤ L ^ 2 * (1 / (n : ℝ) ^ 2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (n : ℝ) ^ 2 ≤ (L * j ^ 5) ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ C1 * (D / j ^ 10) := by gcongr; exact (w_le_exp hq1).trans e1
    _ = C1 * (D * (1 / (j : ℝ) ^ 10)) := by ring
    _ ≤ C1 * (D * (L ^ 2 * (1 / (n : ℝ) ^ 2))) := by gcongr
    _ = _ := by ring

/-- **Convergence.** If the counts are eventually positive and the series converges, there are almost
surely no failures at large times. -/
lemma converge {f : ℕ → ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hf : ∀ᶠ n in atTop, 1 ≤ f n)
    (h : ser f x ≠ ⊤) : ∀ᵐ ω ∂W, ∀ᶠ n in atTop, ω ∉ Ev (f n) n (x * n) := by
  classical
  obtain ⟨C, hC, K, hK, hcell⟩ := cell_bound h0 h1
  obtain ⟨C', hC', M, hM, hhigh⟩ := high_bound h0 h1 hK
  have s1 : ∀ᵐ ω ∂W, {p : ℕ × ℕ | ω ∈ if p ∈ Occ f then Dk K x p.1 p.2 else ∅}.Finite := by
    refine ae_finite_setOfPred_mem (ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal C * ser f x) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 h))))
    rw [ser_eq, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ Occ f
    · rw [ite_eq_left hp, ite_eq_left hp, ← ENNReal.ofReal_mul hC.le]; exact hcell p.1 p.2 hp.1
    · rw [ite_eq_right hp]; simp
  have s2 : ∀ᵐ ω ∂W, {n : ℕ | ω ∈ if M ≤ n ∧ (n : ℝ) < K * f n ^ 5 then Ev (f n) n (x * n) else ∅}.Finite := by
    refine ae_finite_setOfPred_mem (ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_)
      (lt_top_iff_ne_top.2
        ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left C').tsum_ofReal_ne_top)))
    by_cases hp : M ≤ n ∧ (n : ℝ) < K * f n ^ 5
    · rw [ite_eq_left hp]; exact hhigh (f n) n hp.1 hp.2
    · rw [ite_eq_right hp]; simp
  filter_upwards [s1, s2] with ω h1 h2
  have h3 : {n : ℕ | 1 ≤ n ∧ 1 ≤ f n ∧ K * f n ^ 5 ≤ n ∧ ω ∈ Ev (f n) n (x * n)}.Finite := by
    refine (h1.biUnion (t := fun p => {n : ℕ | 1 ≤ p.1 ∧ 1 ≤ n ∧ ⌊(p.1 : ℝ) * Real.log n⌋₊ = p.2})
      fun p _ => ?_).subset fun n hn => ?_
    · by_cases hp : 1 ≤ p.1
      · simpa [hp] using cell_finite hp p.2
      · simp [hp]
    · obtain ⟨a1, a2, a3, a4⟩ := hn
      have a5 : (f n, ⌊(f n : ℝ) * Real.log n⌋₊) ∈ Occ f := ⟨a2, n, a1, rfl, rfl⟩
      refine mem_biUnion (x := (f n, ⌊(f n : ℝ) * Real.log n⌋₊)) ?_ ⟨a2, a1, rfl⟩
      rw [mem_ofPred_eq, ite_eq_left a5]
      exact mem_biUnion (x := n) ⟨a1, a3, rfl⟩ a4
  have h4 := Nat.cofinite_eq_atTop ▸ (h3.union h2).eventually_cofinite_notMem
  filter_upwards [hf, h4, eventually_ge_atTop M] with n b1 b2 b3 b4
  refine b2 ?_
  by_cases hp : (n : ℝ) < K * f n ^ 5
  · right; rw [mem_ofPred_eq, ite_eq_left ⟨b3, hp⟩]; exact b4
  · left; exact ⟨hM.trans b3, b1, not_lt.1 hp, b4⟩

end ExcursionCoverage
