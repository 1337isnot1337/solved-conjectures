import Conjectures.HallTenenbaumMinimum.Comparison
import Conjectures.HallTenenbaumMinimum.Tilt

/-!
# Hall–Tenenbaum minimum: the mean minimum of shifted multiplicative functions

`minimum_theorem` is the Theorem (3) of `PROOF.md`: the comparison theorem applied to the
minimum, together with the evaluation (5) of the Poisson expectation `E exp (min a_i P_i)`.
-/

namespace HallTenenbaumMinimum

open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The minimum of the coordinates. -/
noncomputable def minF (v : ι → ℝ) : ℝ := univ.inf' univ_nonempty v

/-- The minimum is nondecreasing and `min (2 v) = 2 min v`. -/
theorem testFunction_minF : TestFunction (minF (ι := ι)) 2 where
  nonneg v hv := by
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) v
    rw [minF, hi]; linarith [hv i]
  mono v w _ hvw := by
    unfold minF
    exact le_inf' _ _ fun i _ => (inf'_le _ (mem_univ i)).trans (hvw i)
  double v _ := by
    unfold minF
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) v
    rw [hi]
    exact inf'_le _ (mem_univ i)

theorem powFn_minF {b : ι → ℝ} (hb : ∀ i, 0 < b i) (m : ι → ℕ) :
    powFn minF b m = expMin (fun i => Real.log (b i)) m := by
  have e : ∀ i, b i ^ m i = Real.exp (Real.log (b i) * m i) := fun i => by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (hb i)]
  unfold powFn minF expMin
  apply le_antisymm
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι))
      (fun i => Real.log (b i) * (m i : ℝ))
    rw [hi, ← e i]
    exact inf'_le _ (mem_univ i)
  · apply le_inf'
    intro i _
    rw [e i]
    exact Real.exp_le_exp.2 (inf'_le _ (mem_univ i))

/-- **Theorem (3) of `PROOF.md`.** Let `u > 0` solve `∑ max 0 (log (u / a i)) / a i = 1` with
`a i = log b i`, let `s` be the number of `i` with `a i < u` and `γ = ∑_{a i < u} (u / a i - 1)`.
Uniformly in `x ^ δ ≤ y ≤ x`, the sum of `min_i f_i (n + h_i)` over `x < n ≤ x + y` has order
`y (log x) ^ γ (log log x) ^ (-(s - 1) / 2)`. -/
theorem minimum_theorem {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {h : ι → ℤ} (hh : Function.Injective h) {δ : ℝ} (hδ : 0 < δ)
    {u : ℝ} (hu : 0 < u) (htilt : tiltSum (fun i => Real.log (b i)) u = 1) :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ y : ℝ, x ^ δ ≤ y → y ≤ x →
      c * y * (Real.log x ^ gammaExp (fun i => Real.log (b i)) u *
        Real.log (Real.log x) ^ (-(((active (fun i => Real.log (b i)) u).card : ℝ) - 1) / 2)) ≤
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, univ.inf' univ_nonempty (fun i => f i ((n : ℤ) + h i).toNat) ∧
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, univ.inf' univ_nonempty (fun i => f i ((n : ℤ) + h i).toNat) ≤
        C * y * (Real.log x ^ gammaExp (fun i => Real.log (b i)) u *
        Real.log (Real.log x) ^ (-(((active (fun i => Real.log (b i)) u).card : ℝ) - 1) / 2)) := by
  set a : ι → ℝ := fun i => Real.log (b i) with ha
  have ha0 : ∀ i, 0 < a i := fun i => Real.log_pos (hf.one_lt i)
  have hb0 : ∀ i, 0 < b i := fun i => lt_trans one_pos (hf.one_lt i)
  obtain ⟨c₁, C₁, x₁, hc₁, hC₁, hcmp⟩ := comparison_theorem hf hh hδ 2
  obtain ⟨c₂, C₂, L₀, hc₂, hC₂, hL₀, hmean⟩ := mean_exp_min_bounds ha0 hu htilt
  refine ⟨c₁ * c₂, C₁ * C₂, max x₁ (Real.exp (Real.exp L₀)), by positivity, by positivity,
    fun x hx y hxy hyx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : Real.exp (Real.exp L₀) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx2
  have hlx : Real.exp L₀ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx2
    rwa [Real.log_exp] at this
  have hlx0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlx
  have hL : L₀ ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hlx
    rwa [Real.log_exp] at this
  obtain ⟨hlo, hhi⟩ := hmean _ hL
  have hpow : Real.exp (gammaExp a u * Real.log (Real.log x)) = Real.log x ^ gammaExp a u := by
    rw [Real.rpow_def_of_pos hlx0, mul_comm]
  rw [hpow] at hlo hhi
  have hy0 : 0 ≤ y := le_trans (by positivity) hxy
  have hpm : poissonMean (fun _ => Real.log (Real.log x)) (powFn minF b) =
      poissonMean (fun _ => Real.log (Real.log x)) (expMin a) := by
    unfold poissonMean
    congr 1
    funext m
    rw [powFn_minF hb0]
  obtain ⟨h1, h2⟩ := hcmp minF testFunction_minF x hx1 y hxy hyx
  rw [hpm] at h1 h2
  constructor
  · refine le_trans ?_ h1
    calc c₁ * c₂ * y * (Real.log x ^ gammaExp a u *
          Real.log (Real.log x) ^ (-(((active a u).card : ℝ) - 1) / 2))
        = c₁ * y * (c₂ * (Real.log x ^ gammaExp a u *
          Real.log (Real.log x) ^ (-(((active a u).card : ℝ) - 1) / 2))) := by ring
      _ ≤ _ := by gcongr
  · refine h2.trans ?_
    calc C₁ * y * poissonMean (fun _ => Real.log (Real.log x)) (expMin a)
        ≤ C₁ * y * (C₂ * (Real.log x ^ gammaExp a u *
          Real.log (Real.log x) ^ (-(((active a u).card : ℝ) - 1) / 2))) := by gcongr
      _ = _ := by ring

end HallTenenbaumMinimum
