import Conjectures.Erdos288HarmonicIntervals.Main

/-!
# Erdős 288: consequences stated in the README

* `bounded_b_finite`: for bounded `b` only finitely many disjoint pairs have an integral
  total (needs only Sylvester's theorem).
* `disjointSolutions_finite_seven_eighths`: the example `θ = 7/8`.
* `power_le_range`: `M (log b)^κ ≤ (log b) exp(-(log log b)^θ)` eventually, for `κ < 1`.
* `power_range_finite`, `fixed_total_finite`: finitely many disjoint pairs with total
  `1 ≤ m ≤ M (log b)^κ`, and with any fixed total (conditional on the four hypotheses).
-/

namespace Erdos288HarmonicIntervals

open Finset Filter

/-- **Bounded `b`** (README): given Sylvester's theorem, for each bound `N` only finitely
many disjoint pairs `[a,b]`, `[c,d]` with `b < c` and `b ≤ N` have an integral total. -/
theorem bounded_b_finite (hSyl : SylvesterTheorem) (N : ℕ) :
    {x : ℕ × ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
      x.2.1 ≤ N ∧ ∃ m : ℤ, recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = m}.Finite := by
  refine Set.Finite.subset ((Set.finite_Iic N).prod <| (Set.finite_Iic N).prod <|
    (Set.finite_Iic (Nat.factorial N)).prod (Set.finite_Iic (Nat.factorial N))) ?_
  rintro ⟨a, b, c, d⟩ hx
  simp only [Set.mem_ofPred_eq] at hx
  obtain ⟨ha, hab, hbc, hcd, hbN, m, hm⟩ := hx
  have hdl := upper_end_le_lcmUpto hSyl ha hab hbc hcd hm
  have hdf : d ≤ Nat.factorial N :=
    hdl.trans ((Nat.le_of_dvd (Nat.factorial_pos b) (Nat.lcmUpto_dvd_factorial b)).trans
      (Nat.factorial_le hbN))
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, hbN, by omega, hdf⟩

/-- The example `θ = 7/8` of the README. -/
theorem disjointSolutions_finite_seven_eighths (hSep : SeparationTheorem)
    (hSyl : SylvesterTheorem) (hBHP : BakerHarmanPintz) (hSander : SanderBound) :
    (disjointSolutions (7 / 8)).Finite :=
  disjointSolutions_finite hSep hSyl hBHP hSander (by norm_num) (by norm_num)

/-- For `θ < 1`, `κ < 1` and `M > 0`, eventually
`M (log b)^κ ≤ (log b) exp(-(log log b)^θ)`. -/
theorem power_le_range {θ κ M : ℝ} (hθ : θ < 1) (hκ : κ < 1) (hM : 0 < M) :
    ∀ᶠ b : ℝ in atTop,
      M * Real.log b ^ κ ≤ Real.log b * Real.exp (-(Real.log (Real.log b) ^ θ)) := by
  have hLL : Tendsto (fun b : ℝ => Real.log (Real.log b)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h1 := (tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).eventually_ge_atTop
    (2 / (1 - κ))
  have h2 := (tendsto_id (α := ℝ)).eventually_ge_atTop (2 * |Real.log M| / (1 - κ))
  have hL : ∀ᶠ L : ℝ in atTop,
      2 / (1 - κ) ≤ L ^ (1 - θ) ∧ 2 * |Real.log M| / (1 - κ) ≤ L ∧ 0 < L :=
    h1.and (h2.and (eventually_gt_atTop 0))
  filter_upwards [hLL.eventually hL, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with b ⟨hL1, hL2, hL0⟩ hB0
  set B := Real.log b
  set L := Real.log B
  have hk : 0 < 1 - κ := by linarith
  have hLθ : L ^ θ ≤ (1 - κ) * L / 2 := by
    have hsplit : L = L ^ θ * L ^ (1 - θ) := by rw [← Real.rpow_add hL0]; norm_num
    have hpos : 0 < L ^ θ := by positivity
    have : L ^ θ * (2 / (1 - κ)) ≤ L := by
      calc L ^ θ * (2 / (1 - κ)) ≤ L ^ θ * L ^ (1 - θ) := by gcongr
        _ = L := hsplit.symm
    rw [mul_div_assoc', div_le_iff₀ hk] at this
    linarith
  have hlogM : Real.log M ≤ (1 - κ) * L / 2 := by
    have : 2 * |Real.log M| ≤ (1 - κ) * L := by
      rw [div_le_iff₀ hk] at hL2; linarith
    linarith [le_abs_self (Real.log M)]
  have hBexp : B = Real.exp L := (Real.exp_log hB0).symm
  rw [Real.rpow_def_of_pos hB0, show M = Real.exp (Real.log M) from (Real.exp_log hM).symm,
    ← Real.exp_add]
  conv_rhs => rw [hBexp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : Real.log B * κ = κ * L := by ring
  rw [this]
  nlinarith

/-- **Growing range** (README): under the four hypotheses, for every `κ < 1` and `M > 0`,
only finitely many disjoint pairs have integral total `1 ≤ m ≤ M (log b)^κ`. -/
theorem power_range_finite (hSep : SeparationTheorem) (hSyl : SylvesterTheorem)
    (hBHP : BakerHarmanPintz) (hSander : SanderBound) {κ M : ℝ} (hκ : κ < 1) (hM : 0 < M) :
    {x : ℕ × ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
      ∃ m : ℕ, 1 ≤ m ∧ recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = m ∧
        (m : ℝ) ≤ M * Real.log x.2.1 ^ κ}.Finite := by
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (power_le_range (θ := 7 / 8) (by norm_num) hκ hM)
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 hev
  refine ((disjointSolutions_finite_seven_eighths hSep hSyl hBHP hSander).union
    (bounded_b_finite hSyl (max b₂ 3))).subset ?_
  rintro ⟨a, b, c, d⟩ hx
  simp only [Set.mem_ofPred_eq] at hx
  obtain ⟨ha, hab, hbc, hcd, m, hm1, hm, hmle⟩ := hx
  by_cases hb : max b₂ 3 ≤ b
  · left
    simp only [disjointSolutions, Set.mem_ofPred_eq]
    refine ⟨ha, hab, hbc, hcd, m, hm1, hm, le_trans hmle (hb₂ b (by omega))⟩
  · right
    simp only [Set.mem_ofPred_eq]
    exact ⟨ha, hab, hbc, hcd, by omega, m, by rw [hm]; push_cast; rfl⟩

/-- **Each fixed total** (README): under the four hypotheses, for each integer `m ≥ 1` only
finitely many disjoint pairs have total exactly `m`. -/
theorem fixed_total_finite (hSep : SeparationTheorem) (hSyl : SylvesterTheorem)
    (hBHP : BakerHarmanPintz) (hSander : SanderBound) (m : ℕ) (hm : 1 ≤ m) :
    {x : ℕ × ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
      recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = m}.Finite := by
  refine (power_range_finite hSep hSyl hBHP hSander (κ := 0) (M := m + 1) (by norm_num)
    (by positivity)).subset ?_
  rintro ⟨a, b, c, d⟩ hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨ha, hab, hbc, hcd, htot⟩ := hx
  exact ⟨ha, hab, hbc, hcd, m, hm, htot, by rw [Real.rpow_zero]; linarith⟩

end Erdos288HarmonicIntervals
