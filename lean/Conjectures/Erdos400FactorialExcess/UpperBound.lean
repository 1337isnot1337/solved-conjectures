import Conjectures.Erdos400FactorialExcess.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős #400: the pointwise upper bound for two factorials and the average law

Section 1 of `two-factors/README.md`: if `a! b! ∣ n!` and `a + b = n + m`, then
`m - O(log 2m) ≤ ν₂(m!) ≤ ν₂(binom(a+b, a)) ≤ log₂(a+b)`, hence
`g₂(n) ≤ log₂ n + O(log log n)`.  From this bound, the half `g₂(n) ≤ (1+ε) log₂ x` of the typical
law holds for all `n ≤ x` once `x` is large, and Section 7 / `REVIEW.md` item 8 (the typical law
implies the summatory asymptotic) is proved as an implication.
-/

namespace Erdos400FactorialExcess

open Nat Finset Filter Topology

/-- `m! ∣ binom(a+b, a)` whenever `a! b! ∣ n!` and `a + b = n + m`. -/
theorem factorial_dvd_choose {a b n m : ℕ} (hd : a ! * b ! ∣ n !) (hs : a + b = n + m) :
    m ! ∣ (a + b).choose a := by
  have h1 : a ! * b ! * m ! ∣ (a + b)! := by
    rw [hs]
    exact dvd_trans (mul_dvd_mul_right hd _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)
  have h2 : (a + b)! = a ! * b ! * (a + b).choose a := by
    rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b), Nat.add_sub_cancel_left]
    ring
  rw [h2] at h1
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h1

/-- The binary digit sum is at most the number of binary digits. -/
theorem digitSum_two_le (m : ℕ) (hm : m ≠ 0) : (Nat.digits 2 m).sum ≤ Nat.log 2 m + 1 := by
  rw [← Nat.length_digits 2 m (by norm_num) hm]
  have : ∀ d ∈ Nat.digits 2 m, d ≤ 1 := fun d hd => by
    have := Nat.digits_lt_base (by norm_num) hd; omega
  simpa using List.sum_le_length_nsmul _ 1 this

/-- `2 log₂ m ≤ m`. -/
theorem two_mul_log_le (m : ℕ) : 2 * Nat.log 2 m ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
    have h2 : ∀ k : ℕ, 2 * k ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    exact (h2 _).trans h1

/-- **Carry bound at 2** (`two-factors/README.md`, Section 1): if `1 ≤ n`, `a, b ≥ 1`,
`a! b! ∣ n!` and `a + b = n + m`, then `m ≤ log₂ n + log₂ m + 2`. -/
theorem excess_le_log {a b n m : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hd : a ! * b ! ∣ n !) (hs : a + b = n + m) :
    m ≤ Nat.log 2 n + Nat.log 2 m + 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  have hadm : Admissible 2 n ![a, b] := ⟨fun i => by fin_cases i <;> simpa, by simpa using hd⟩
  have haT : a ≤ n := by have := hadm.le 0; simp [max_eq_left hn] at this; exact this
  have hbT : b ≤ n := by have := hadm.le 1; simp [max_eq_left hn] at this; exact this
  have h1 : (m !).factorization 2 ≤ ((a + b).choose a).factorization 2 :=
    (Nat.factorization_le_iff_dvd (by positivity)
      (Nat.choose_pos (Nat.le_add_right a b)).ne').2 (factorial_dvd_choose hd hs) 2
  have h2 := Nat.factorization_choose_le_log (p := 2) (n := a + b) (k := a)
  have h3 := Nat.sub_one_mul_factorization_factorial (n := m) Nat.prime_two
  have h4 := digitSum_two_le m hm.ne'
  have h5 : Nat.log 2 (a + b) ≤ Nat.log 2 n + 1 := by
    have : Nat.log 2 (a + b) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
    rwa [Nat.log_mul_base (by norm_num) (by omega)] at this
  have h6 : (Nat.digits 2 m).sum ≤ m := Nat.digit_sum_le 2 m
  simp only [show 2 - 1 = 1 from rfl, one_mul] at h3
  omega

/-- **Pointwise upper bound for two factorials**, explicit form of
`g₂(n) ≤ log₂ n + O(log log n)`: for `n ≥ 1`,
`g₂(n) ≤ ⌊log₂ n⌋ + ⌊log₂(2⌊log₂ n⌋ + 4)⌋ + 2`. -/
theorem g_two_le (n : ℕ) (hn : 1 ≤ n) :
    g 2 n ≤ Nat.log 2 n + Nat.log 2 (2 * Nat.log 2 n + 4) + 2 := by
  obtain ⟨a, ha, hs⟩ := exists_attaining 1 n
  have hd : (a 0)! * (a 1)! ∣ n ! := by simpa [Fin.prod_univ_two] using ha.2
  have hs' : a 0 + a 1 = n + g 2 n := by simpa [Fin.sum_univ_two] using hs
  have h := excess_le_log hn (ha.1 0) (ha.1 1) hd hs'
  set m := g 2 n
  set L := Nat.log 2 n
  have h2 := two_mul_log_le m
  have hm : m ≤ 2 * L + 4 := by omega
  have : Nat.log 2 m ≤ Nat.log 2 (2 * L + 4) := Nat.log_mono_right hm
  omega

/-- `log_b(2y+4) + 2 = o(y)`. -/
theorem eventually_logb_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.logb 2 (2 * y + 4) + 2 ≤ c * y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hO := (Real.isLittleO_log_id_atTop.bound (c := c * Real.log 2 / 8) (by positivity))
  have hlin : Tendsto (fun y : ℝ => 2 * y + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [hlin.eventually hO, eventually_ge_atTop (max 2 (8 / c))] with y hy hy2
  have hy2' : 2 ≤ y := le_trans (le_max_left _ _) hy2
  have hyc : 8 / c ≤ y := le_trans (le_max_right _ _) hy2
  simp only [Real.norm_eq_abs, id] at hy
  have hpos : 0 < 2 * y + 4 := by linarith
  have hlog : Real.log (2 * y + 4) ≤ c * Real.log 2 / 8 * (2 * y + 4) := by
    have := le_abs_self (Real.log (2 * y + 4))
    rw [abs_of_pos hpos] at hy
    linarith
  have h1 : Real.logb 2 (2 * y + 4) ≤ c * (2 * y + 4) / 8 := by
    rw [Real.logb, div_le_iff₀ hlog2]
    calc Real.log (2 * y + 4) ≤ c * Real.log 2 / 8 * (2 * y + 4) := hlog
      _ = c * (2 * y + 4) / 8 * Real.log 2 := by ring
  have h2 : 2 ≤ c * y / 4 := by
    rw [div_le_iff₀ hc] at hyc
    linarith
  nlinarith

/-- **Upper half of the typical law**: for every `ε > 0`, once `x` is large,
`g₂(n) ≤ (1 + ε) log₂ x` for every `1 ≤ n ≤ x`. -/
theorem eventually_g_two_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ n, 1 ≤ n → n ≤ x → (g 2 n : ℝ) ≤ (1 + ε) * Real.logb 2 x := by
  have hT : Tendsto (fun x : ℕ => Real.logb 2 x) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually (eventually_logb_small hε)] with x hx n hn hnx
  set y := Real.logb 2 x
  have hL : (Nat.log 2 x : ℝ) ≤ y := Real.natLog_le_logb x 2
  have hg := g_two_le n hn
  have hmono1 : Nat.log 2 n ≤ Nat.log 2 x := Nat.log_mono_right hnx
  have hmono2 : Nat.log 2 (2 * Nat.log 2 n + 4) ≤ Nat.log 2 (2 * Nat.log 2 x + 4) :=
    Nat.log_mono_right (by omega)
  have hb : (Nat.log 2 (2 * Nat.log 2 x + 4) : ℝ) ≤ Real.logb 2 (2 * y + 4) := by
    calc (Nat.log 2 (2 * Nat.log 2 x + 4) : ℝ)
        ≤ Real.logb 2 ((2 * Nat.log 2 x + 4 : ℕ) : ℝ) := Real.natLog_le_logb _ 2
      _ ≤ Real.logb 2 (2 * y + 4) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        push_cast; linarith
  have : (g 2 n : ℝ) ≤ (Nat.log 2 x : ℝ) + Nat.log 2 (2 * Nat.log 2 x + 4) + 2 := by
    exact_mod_cast hg.trans (by omega)
  linarith

/-- The typical law for two factors (`two-factors/README.md`, Theorem, first part). -/
def TwoFactorTypicalLaw : Prop :=
  ∀ ε > 0, Tendsto (fun x : ℕ =>
    ((#{n ∈ Icc 1 x | ε * Real.logb 2 x < |(g 2 n : ℝ) - Real.logb 2 x|} : ℕ) : ℝ) / x)
    atTop (𝓝 0)

/-- The average law for two factors (`two-factors/README.md`, Theorem, second part). -/
def TwoFactorAverageLaw : Prop :=
  Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x, (g 2 n : ℝ)) / (x * Real.logb 2 x)) atTop (𝓝 1)

/-- **The typical law implies the average law** (`two-factors/README.md`, Section 7;
`REVIEW.md`, item 8), using the uniform logarithmic upper bound and `g₂ ≥ 0`. -/
theorem averageLaw_of_typicalLaw (hT : TwoFactorTypicalLaw) : TwoFactorAverageLaw := by
  have hlog : Tendsto (fun x : ℕ => Real.logb 2 x) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ x : ℕ in atTop, 0 < Real.logb 2 x ∧ (0 : ℝ) < x := by
    filter_upwards [hlog.eventually (eventually_gt_atTop 0), eventually_ge_atTop 1]
      with x h1 h2
    exact ⟨h1, by exact_mod_cast h2⟩
  have hcard : ∀ x : ℕ, ((#(Icc 1 x) : ℕ) : ℝ) = x := by intro x; simp
  rw [TwoFactorAverageLaw, tendsto_order]
  constructor
  · intro a ha
    set ε : ℝ := min (1 / 2) ((1 - a) / 3)
    have hε : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ (1 - a) / 3 := min_le_right _ _
    filter_upwards [hpos, (hT ε hε).eventually (gt_mem_nhds hε)] with x ⟨hy, hx⟩ hbad
    set y := Real.logb 2 x
    set S := Icc 1 x
    set bad := S.filter (fun n => ε * y < |(g 2 n : ℝ) - y|)
    set good := S.filter (fun n => ¬ (ε * y < |(g 2 n : ℝ) - y|))
    have hsplit : ((#good : ℕ) : ℝ) = x - #bad := by
      have := Finset.card_filter_add_card_filter_not (s := S)
        (fun n => ε * y < |(g 2 n : ℝ) - y|)
      have h' : ((#bad : ℕ) : ℝ) + #good = x := by rw [← hcard x]; exact_mod_cast this
      linarith
    have hbad' : ((#bad : ℕ) : ℝ) < ε * x := by
      rw [div_lt_iff₀ hx] at hbad; exact hbad
    have hsum : ((#good : ℕ) : ℝ) * ((1 - ε) * y) ≤ ∑ n ∈ S, (g 2 n : ℝ) := by
      calc ((#good : ℕ) : ℝ) * ((1 - ε) * y) = ∑ _n ∈ good, (1 - ε) * y := by simp
        _ ≤ ∑ n ∈ good, (g 2 n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have := (Finset.mem_filter.1 hn).2
          push Not at this
          have := neg_abs_le ((g 2 n : ℝ) - y)
          nlinarith
        _ ≤ ∑ n ∈ S, (g 2 n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
    rw [lt_div_iff₀ (by positivity)]
    have : (x - ε * x) * ((1 - ε) * y) ≤ ∑ n ∈ S, (g 2 n : ℝ) := by
      refine le_trans ?_ hsum
      rw [hsplit]
      apply mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    have key : a * (x * y) < (x - ε * x) * ((1 - ε) * y) := by
      have : (x - ε * x) * ((1 - ε) * y) = (1 - ε) * (1 - ε) * (x * y) := by ring
      rw [this]
      have hxy : 0 < x * y := by positivity
      have : a < (1 - ε) * (1 - ε) := by nlinarith
      nlinarith
    linarith
  · intro b hb
    set ε : ℝ := (b - 1) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    filter_upwards [hpos, eventually_g_two_le ε hε] with x ⟨hy, hx⟩ hup
    set y := Real.logb 2 x
    have hsum : ∑ n ∈ Icc 1 x, (g 2 n : ℝ) ≤ x * ((1 + ε) * y) := by
      calc ∑ n ∈ Icc 1 x, (g 2 n : ℝ) ≤ ∑ _n ∈ Icc 1 x, (1 + ε) * y := by
            refine Finset.sum_le_sum fun n hn => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
            exact hup n h1 h2
        _ = x * ((1 + ε) * y) := by simp
    rw [div_lt_iff₀ (by positivity)]
    have : x * ((1 + ε) * y) < b * (x * y) := by
      have hxy : 0 < x * y := by positivity
      have : 1 + ε < b := by simp only [ε]; linarith
      nlinarith
    linarith

end Erdos400FactorialExcess
