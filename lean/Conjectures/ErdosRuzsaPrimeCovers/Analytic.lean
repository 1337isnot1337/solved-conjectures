import Conjectures.ErdosRuzsaPrimeCovers.Cube

/-!
# Prime sums over `(N^{1/3}, √N]`

The range `a' = ⌈N^{1/3}⌉ - 1 < p ≤ b' = ⌊√N⌋` of section 4, the weighted sum
`∑ 2/((1-t)p) = 2 log 2 + O(1/L)` and the reciprocal sum, which is bounded above and below.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- Elementary facts about the range of summation for large `N`. -/
theorem range_facts {N : ℕ} (hL : 1800 ≤ Real.log N) :
    2 ≤ ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1 ∧
    ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1 + 1 = ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ ∧
    ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1 + 1 ≤ ⌊Real.sqrt N⌋₊ ∧
    Real.log N / 3 - 1 ≤ Real.log (⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1 : ℕ) ∧
    Real.log (⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1 : ℕ) ≤ Real.log N / 3 ∧
    Real.log N / 2 - 1 ≤ Real.log ⌊Real.sqrt N⌋₊ ∧
    Real.log ⌊Real.sqrt N⌋₊ ≤ Real.log N / 2 ∧
    (∀ m ∈ Ioc (⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1) ⌊Real.sqrt N⌋₊,
      Real.log N / 3 ≤ Real.log m ∧ Real.log m ≤ Real.log N / 2) ∧
    20 * Real.log N ≤ exp (3 / 20 * Real.log N) := by
  set L := Real.log N
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    simp only [L, this, Real.log_zero] at hL; linarith
  set z := (N : ℝ) ^ (1 / 3 : ℝ)
  have hz : z = exp (L / 3) := by
    simp only [z, L]; rw [Real.rpow_def_of_pos hNpos]; ring_nf
  have hs : Real.sqrt N = exp (L / 2) := by
    have : (N : ℝ) = exp (L / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; rw [show 2 * (L / 2) = L by ring, Real.exp_log hNpos]
    rw [this, Real.sqrt_sq (exp_pos _).le]
  have hlz : Real.log z = L / 3 := by rw [hz, Real.log_exp]
  have hls : Real.log (Real.sqrt N) = L / 2 := by rw [hs, Real.log_exp]
  have hz6 : 6 ≤ z := by rw [hz]; linarith [Real.add_one_le_exp (L / 3)]
  have hzs : 2 * z + 2 ≤ Real.sqrt N := by
    rw [hs, hz]
    have : exp (L / 2) = exp (L / 3) * exp (L / 6) := by rw [← Real.exp_add]; ring_nf
    rw [this]
    have h1 : 6 ≤ exp (L / 6) := by linarith [Real.add_one_le_exp (L / 6)]
    have h2 : 6 ≤ exp (L / 3) := by linarith [Real.add_one_le_exp (L / 3)]
    nlinarith
  have hc1 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc2 : z ≤ ⌈z⌉₊ := Nat.le_ceil z
  have hc0 : 1 ≤ ⌈z⌉₊ := by
    have : (1 : ℝ) ≤ ⌈z⌉₊ := by linarith
    exact_mod_cast this
  have ha : ((⌈z⌉₊ - 1 : ℕ) : ℝ) = ⌈z⌉₊ - 1 := by rw [Nat.cast_sub hc0]; simp
  have hf1 : (⌊Real.sqrt N⌋₊ : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg _)
  have hf2 : Real.sqrt N < ⌊Real.sqrt N⌋₊ + 1 := Nat.lt_floor_add_one _
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by rw [ha]; linarith
    exact_mod_cast this
  · have : ((⌈z⌉₊ - 1 + 1 : ℕ) : ℝ) ≤ ⌊Real.sqrt N⌋₊ := by
      push_cast; rw [ha]; linarith
    exact_mod_cast this
  · have h1 : z / 2 ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by rw [ha]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), hlz] at h2
    linarith
  · have h1 : ((⌈z⌉₊ - 1 : ℕ) : ℝ) ≤ z := by rw [ha]; linarith
    have h0 : (0 : ℝ) < ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by rw [ha]; linarith
    have h2 := Real.log_le_log h0 h1
    rw [hlz] at h2; exact h2
  · have h1 : Real.sqrt N / 2 ≤ (⌊Real.sqrt N⌋₊ : ℝ) := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), hls] at h2
    linarith
  · have h0 : (0 : ℝ) < ⌊Real.sqrt N⌋₊ := by linarith
    have h2 := Real.log_le_log h0 hf1
    rw [hls] at h2; exact h2
  · intro m hm
    rw [mem_Ioc] at hm
    have hm1 : ⌈z⌉₊ ≤ m := by omega
    have hm1' : z ≤ m := le_trans hc2 (by exact_mod_cast hm1)
    have hm2 : (m : ℝ) ≤ Real.sqrt N := le_trans (by exact_mod_cast hm.2) hf1
    have hzpos : 0 < z := by linarith
    constructor
    · have := Real.log_le_log hzpos hm1'
      rw [hlz] at this; exact this
    · have := Real.log_le_log (by linarith) hm2
      rw [hls] at this; exact this
  · have h := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 / 20 * L)
    nlinarith

/-- The weighted sum of section 4: `∑ 2/((L - log p) p) ≤ (2 log 2 + 84/L)/L`. -/
theorem weight_sum {L : ℝ} {a b : ℕ} (hL : 84 ≤ L) (ha : 2 ≤ a) (hab : a + 1 ≤ b)
    (ha1 : L / 3 - 1 ≤ Real.log a) (ha2 : Real.log a ≤ L / 3) (hb2 : Real.log b ≤ L / 2) :
    ∑ p ∈ (Ioc a b).filter Nat.Prime, 2 / ((L - Real.log p) * p) ≤
      (2 * Real.log 2 + 84 / L) / L := by
  have hLpos : 0 < L := by linarith
  have hw := weighted_sum_le (L := L) ha hab (by linarith)
  have e : ∑ p ∈ (Ioc a b).filter Nat.Prime, 2 / ((L - Real.log p) * p) =
      (∑ p ∈ (Ioc a b).filter Nat.Prime, 2 / ((1 - Real.log p / L) * p)) / L := by
    rw [sum_div]
    apply sum_congr rfl; intro p _
    have : (L - Real.log p) = L * (1 - Real.log p / L) := by field_simp
    rw [this]
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hLpos.le
  refine le_trans hw ?_
  have hu : L / 4 ≤ Real.log a := by linarith
  have hlb : 0 < Real.log b := by
    have : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    exact Real.log_pos this
  have hFb : wF L b ≤ 0 := by
    unfold wF
    have : Real.log (Real.log b) ≤ Real.log (L - Real.log b) :=
      Real.log_le_log hlb (by linarith)
    linarith
  have hFa : -(2 * Real.log 2 + 12 / L) ≤ wF L a := by
    show _ ≤ 2 * Real.log (Real.log a) - 2 * Real.log (L - Real.log a)
    have hup : 0 < Real.log a := by linarith
    have hLu : 0 < L - Real.log a := by linarith
    have h1 : Real.log ((L - Real.log a) / (2 * Real.log a)) ≤ (L - Real.log a) / (2 * Real.log a) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hLu.ne' (by positivity), Real.log_mul (by norm_num) hup.ne'] at h1
    have h2 : (L - Real.log a) / (2 * Real.log a) - 1 ≤ 6 / L := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have : 6 / L * (2 * Real.log a) = 12 * Real.log a / L := by ring
      rw [add_mul, this, one_mul]
      have : 3 ≤ 12 * Real.log a / L := by rw [le_div_iff₀ hLpos]; linarith
      linarith
    rw [show (12 : ℝ) / L = 2 * (6 / L) by ring]
    linarith
  have hGa : 6 * wG L a ≤ 72 / L := by
    show 6 * (2 * L / (Real.log a * (L - Real.log a))) ≤ _
    have hup : 0 < Real.log a := by linarith
    have : 2 * L / (Real.log a * (L - Real.log a)) ≤ 12 / L := by
      rw [div_le_div_iff₀ (by nlinarith) hLpos]
      nlinarith
    rw [show (72 : ℝ) / L = 6 * (12 / L) by ring]
    linarith
  rw [show (84 : ℝ) / L = 12 / L + 72 / L by ring]
  linarith

/-- The reciprocal sum over the range is between `1/6` and `1`. -/
theorem recip_range {L : ℝ} {a b : ℕ} (hL : 84 ≤ L) (ha : 2 ≤ a) (hab : a ≤ b)
    (ha1 : L / 3 - 1 ≤ Real.log a) (ha2 : Real.log a ≤ L / 3) (hb1 : L / 2 - 1 ≤ Real.log b)
    (hb2 : Real.log b ≤ L / 2) :
    1 / 6 ≤ ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤ 1 := by
  have hb : 2 ≤ b := le_trans ha hab
  constructor
  · refine le_trans ?_ (recSum_Ioc_ge (by omega) hab hb)
    have hlb : 0 < Real.log b := by linarith
    rw [div_le_div_iff₀ (by norm_num) hlb]
    linarith
  · refine le_trans (recSum_Ioc_le ha hab) ?_
    have hla : 0 < Real.log a := by linarith
    rw [div_le_one hla]
    linarith

end ErdosRuzsaPrimeCovers
