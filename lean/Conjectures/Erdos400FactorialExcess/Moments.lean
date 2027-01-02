import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Erdős #400: the finite moment facts of `general.md`, Section 3

* `integral_ceil_sub`: `∫₀¹ ⌈y - s⌉ ds = y` (the chosen prime's average).
* `mean_decomp`, `variance_decomp`: mean `(h+1)/2 - s` and variance `(h²-1)/12 + s(1-s)` of
  `⌊h r⌋ + [s < {h r}]` when `⌊h r⌋` is uniform on `0, …, h-1` and the indicator is an
  independent Bernoulli variable of mean `1 - s` — the formulas behind (5) and (6).
* `cov_nonneg_of_monotone`: nonnegative covariance of two nondecreasing functions of one
  variable (Chebyshev's sum inequality).
* `tilt_density_spec`: the change of law with density `1 + (sgn Y - E sgn Y)/2` lies in
  `[0,2]`, has mean one, and gains exactly `E|Y|/2` for centered `Y`.
* `moment_interpolation`: `(E Y²)³ ≤ (E|Y|)² E Y⁴` (interpolation between the first and fourth
  moments), and `abs_tilt_loss_le`: a density with `|d - 1| ≤ 1` changes a mean by at most
  `√(E Y²)` (the Cauchy–Schwarz loss for the other primes).
-/

namespace Erdos400FactorialExcess

open Finset

/-- `∫₀¹ ⌈y - s⌉ ds = y` for `0 ≤ y ≤ 1` (`general.md`, Section 3). -/
theorem integral_ceil_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ s in (0 : ℝ)..1, (⌈y - s⌉ : ℝ) = y := by
  have e1 : Set.EqOn (fun _ : ℝ => (1 : ℝ)) (fun s => (⌈y - s⌉ : ℝ)) (Set.uIoo 0 y) := by
    intro s hs
    rw [Set.uIoo_of_le hy0] at hs
    obtain ⟨h1, h2⟩ := hs
    have : ⌈y - s⌉ = 1 := by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    simp [this]
  have e2 : Set.EqOn (fun _ : ℝ => (0 : ℝ)) (fun s => (⌈y - s⌉ : ℝ)) (Set.uIoo y 1) := by
    intro s hs
    rw [Set.uIoo_of_le hy1] at hs
    obtain ⟨h1, h2⟩ := hs
    have : ⌈y - s⌉ = 0 := by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    simp [this]
  have i1 : IntervalIntegrable (fun s => (⌈y - s⌉ : ℝ)) MeasureTheory.volume 0 y :=
    (intervalIntegrable_const).congr_uIoo e1
  have i2 : IntervalIntegrable (fun s => (⌈y - s⌉ : ℝ)) MeasureTheory.volume y 1 :=
    (intervalIntegrable_const).congr_uIoo e2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr_uIoo e2]
  simp

theorem sum_range_poly (h : ℕ) (α β γ : ℝ) :
    ∑ k ∈ range h, (α + β * k + γ * (k : ℝ) ^ 2) =
      α * h + β * (h * (h - 1) / 2) + γ * (h * (h - 1) * (2 * h - 1) / 6) := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Mean behind (5)**: if `k` is uniform on `0, …, h-1` and `B` is an independent Bernoulli
variable with `P(B = 1) = 1 - s`, then `E(k + B) = (h+1)/2 - s`. -/
theorem mean_decomp (h : ℕ) (hh : 1 ≤ h) (s : ℝ) :
    (∑ k ∈ range h, (s * k + (1 - s) * (k + 1))) / h = ((h : ℝ) + 1) / 2 - s := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have : ∑ k ∈ range h, (s * k + (1 - s) * ((k : ℝ) + 1)) =
      ∑ k ∈ range h, ((1 - s) + 1 * k + 0 * (k : ℝ) ^ 2) :=
    sum_congr rfl fun k _ => by ring
  rw [this, sum_range_poly, div_eq_iff hpos.ne']
  ring

/-- **Variance (6)**: with the same law, `Var(k + B) = (h² - 1)/12 + s(1-s)`; dividing by `h²`
gives (6) for `f_s` of a uniform argument. -/
theorem variance_decomp (h : ℕ) (hh : 1 ≤ h) (s : ℝ) :
    (∑ k ∈ range h, (s * ((k : ℝ) - (((h : ℝ) + 1) / 2 - s)) ^ 2 +
      (1 - s) * ((k : ℝ) + 1 - (((h : ℝ) + 1) / 2 - s)) ^ 2)) / h =
      (((h : ℝ) ^ 2 - 1) / 12 + s * (1 - s)) := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  set μ : ℝ := ((h : ℝ) + 1) / 2 - s
  have : ∑ k ∈ range h, (s * ((k : ℝ) - μ) ^ 2 + (1 - s) * ((k : ℝ) + 1 - μ) ^ 2) =
      ∑ k ∈ range h, ((s * μ ^ 2 + (1 - s) * (1 - μ) ^ 2) +
        (-2 * s * μ + 2 * (1 - s) * (1 - μ)) * k + 1 * (k : ℝ) ^ 2) :=
    sum_congr rfl fun k _ => by ring
  rw [this, sum_range_poly, div_eq_iff hpos.ne']
  simp only [μ]
  ring

/-- **Nonnegative covariance** (`general.md`, Section 3): two nondecreasing functions of one
variable, sampled at any finite family of points, have nonnegative covariance under the
uniform law: `(∑ F)(∑ G) ≤ N ∑ F G`. -/
theorem cov_nonneg_of_monotone {ι : Type*} (s : Finset ι) (x : ι → ℝ) {F G : ℝ → ℝ}
    (hF : Monotone F) (hG : Monotone G) :
    (∑ i ∈ s, F (x i)) * (∑ i ∈ s, G (x i)) ≤ #s * ∑ i ∈ s, F (x i) * G (x i) := by
  apply MonovaryOn.sum_mul_sum_le_card_mul_sum
  intro i _ j _ hij
  apply hF
  by_contra hc
  push Not at hc
  exact absurd (hG hc.le) (not_le.2 hij)

/-- The sign function. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_mul_self (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split_ifs with h1 h2
  · rw [abs_of_pos h1]; ring
  · rw [abs_of_neg h2]; ring
  · have : x = 0 := by linarith
    simp [this]

theorem abs_sgn_le (x : ℝ) : -1 ≤ sgn x ∧ sgn x ≤ 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- **The change of law** (`general.md`, Section 3): for a nonempty finite reference law and a
centered score `Y`, the density `d = 1 + (sgn Y - E sgn Y)/2` lies in `[0,2]`, has mean one,
and `E(dY) = E|Y|/2`. -/
theorem tilt_density_spec {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → ℝ)
    (hY : ∑ i ∈ s, Y i = 0) :
    let c := (∑ i ∈ s, sgn (Y i)) / #s
    let d := fun i => 1 + (sgn (Y i) - c) / 2
    (∀ i, 0 ≤ d i ∧ d i ≤ 2) ∧ (∑ i ∈ s, d i) / #s = 1 ∧
      (∑ i ∈ s, d i * Y i) / #s = ((∑ i ∈ s, |Y i|) / #s) / 2 := by
  intro c d
  have hN : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    have h1 : ∑ i ∈ s, sgn (Y i) ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => (abs_sgn_le _).2
    have h2 : ∑ _i ∈ s, (-1 : ℝ) ≤ ∑ i ∈ s, sgn (Y i) := sum_le_sum fun i _ => (abs_sgn_le _).1
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1 h2
    constructor
    · rw [le_div_iff₀ hN]; linarith
    · rw [div_le_iff₀ hN]; linarith
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have := abs_sgn_le (Y i)
    simp only [d]; constructor <;> linarith
  · rw [div_eq_one_iff_eq hN.ne']
    simp only [d, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, sum_sub_distrib]
    simp only [c]
    field_simp
    ring
  · have : ∑ i ∈ s, d i * Y i = ∑ i ∈ s, Y i + (∑ i ∈ s, sgn (Y i) * Y i) / 2 -
        c / 2 * ∑ i ∈ s, Y i := by
      simp only [d, add_mul, one_mul, sum_add_distrib, sub_div, sub_mul, sum_sub_distrib,
        ← sum_div, mul_sum, div_mul_eq_mul_div]
      ring
    rw [this, hY]
    simp only [sgn_mul_self]
    ring

/-- `(∑ |y|)² ≤ N ∑ y²`. -/
theorem sq_sum_abs_le {ι : Type*} (s : Finset ι) (Y : ι → ℝ) :
    (∑ i ∈ s, |Y i|) ^ 2 ≤ #s * ∑ i ∈ s, Y i ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |Y i|)
  simpa [sq_abs] using this

/-- **Interpolation between the first and fourth moments** (sum form):
`(∑ y²)³ ≤ (∑ |y|)² ∑ y⁴`, i.e. `(E Y²)³ ≤ (E|Y|)² E Y⁴` for any finite uniform law. -/
theorem moment_interpolation {ι : Type*} (s : Finset ι) (Y : ι → ℝ) :
    (∑ i ∈ s, Y i ^ 2) ^ 3 ≤ (∑ i ∈ s, |Y i|) ^ 2 * ∑ i ∈ s, Y i ^ 4 := by
  set S1 := ∑ i ∈ s, |Y i|
  set S2 := ∑ i ∈ s, Y i ^ 2
  set S3 := ∑ i ∈ s, |Y i| ^ 3
  set S4 := ∑ i ∈ s, Y i ^ 4
  have h34 : S3 ^ 2 ≤ S2 * S4 := by
    have := sum_mul_sq_le_sq_mul_sq s (fun i => |Y i|) (fun i => Y i ^ 2)
    have e1 : ∑ i ∈ s, |Y i| * Y i ^ 2 = S3 :=
      sum_congr rfl fun i _ => by rw [← sq_abs (Y i)]; ring
    have e2 : ∑ i ∈ s, |Y i| ^ 2 = S2 := sum_congr rfl fun i _ => sq_abs _
    have e3 : ∑ i ∈ s, (Y i ^ 2) ^ 2 = S4 := sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3] at this; exact this
  have h23 : S2 ^ 2 ≤ S1 * S3 := by
    have := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt |Y i|)
      (fun i => Real.sqrt |Y i| * |Y i|)
    have hs : ∀ i, Real.sqrt |Y i| ^ 2 = |Y i| := fun i => Real.sq_sqrt (abs_nonneg _)
    have e1 : ∑ i ∈ s, Real.sqrt |Y i| * (Real.sqrt |Y i| * |Y i|) = S2 :=
      sum_congr rfl fun i _ => by
        rw [← mul_assoc, ← sq, hs, ← sq_abs (Y i)]; ring
    have e2 : ∑ i ∈ s, Real.sqrt |Y i| ^ 2 = S1 := sum_congr rfl fun i _ => hs i
    have e3 : ∑ i ∈ s, (Real.sqrt |Y i| * |Y i|) ^ 2 = S3 :=
      sum_congr rfl fun i _ => by rw [mul_pow, hs]; ring
    rw [e1, e2, e3] at this; exact this
  have hS1 : 0 ≤ S1 := sum_nonneg fun i _ => abs_nonneg _
  have hS2 : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
  have hS3 : 0 ≤ S3 := sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) 3
  have hS4 : 0 ≤ S4 := sum_nonneg fun i _ => by positivity
  rcases hS2.lt_or_eq with hpos | hzero
  · have h4 : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := by
      calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
        _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (by positivity) h23 2
        _ = S1 ^ 2 * S3 ^ 2 := by ring
        _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left h34 (by positivity)
    have : S2 * S2 ^ 3 ≤ S2 * (S1 ^ 2 * S4) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- **Average form of the interpolation**: `(E Y²)³ ≤ (E|Y|)² E Y⁴`. -/
theorem moment_interpolation_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → ℝ) :
    ((∑ i ∈ s, Y i ^ 2) / #s) ^ 3 ≤ ((∑ i ∈ s, |Y i|) / #s) ^ 2 * ((∑ i ∈ s, Y i ^ 4) / #s) := by
  have hN : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have := moment_interpolation s Y
  have e : (#s : ℝ) ^ 2 * #s = (#s : ℝ) ^ 3 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Loss for the other primes** (`general.md`, Section 3, Cauchy–Schwarz): if
`|d i - 1| ≤ 1`, then `(E((d - 1) Y))² ≤ E Y²`. -/
theorem abs_tilt_loss_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y d : ι → ℝ)
    (hd : ∀ i, |d i - 1| ≤ 1) :
    ((∑ i ∈ s, (d i - 1) * Y i) / #s) ^ 2 ≤ (∑ i ∈ s, Y i ^ 2) / #s := by
  have hN : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h1 : |∑ i ∈ s, (d i - 1) * Y i| ≤ ∑ i ∈ s, |Y i| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd i)
  have h2 := sq_sum_abs_le s Y
  have h3 : (∑ i ∈ s, (d i - 1) * Y i) ^ 2 ≤ (∑ i ∈ s, |Y i|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  calc (∑ i ∈ s, (d i - 1) * Y i) ^ 2 * #s ≤ (#s * ∑ i ∈ s, Y i ^ 2) * #s :=
        mul_le_mul_of_nonneg_right (h3.trans h2) hN.le
    _ = (∑ i ∈ s, Y i ^ 2) * (#s : ℝ) ^ 2 := by ring

end Erdos400FactorialExcess
