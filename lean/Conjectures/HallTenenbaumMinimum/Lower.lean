import Conjectures.HallTenenbaumMinimum.LowerCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hall–Tenenbaum minimum: the lower comparison

`lower_comparison` is the lower half of the comparison theorem in `SIEVE.md`, for the integers of
any interval `(u, v]` with `v - u ≥ x ^ δ` and nonnegative distinct shifts. The implied constant
does not depend on the test function `F`, only on a bound for its doubling constant.
-/

namespace HallTenenbaumMinimum

open Finset Filter

variable {ι : Type*} [Fintype ι]

theorem eventually_log_le (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, a + b * Real.log t ≤ c * t := by
  have h1 : ∀ᶠ t : ℝ in atTop, |b| * |Real.log t| ≤ c / 2 * t := by
    have h := Real.isLittleO_log_id_atTop.bound (show 0 < c / (2 * (|b| + 1)) by positivity)
    filter_upwards [h, eventually_gt_atTop 0] with t ht ht0
    simp only [Real.norm_eq_abs, id, abs_of_pos ht0] at ht
    calc |b| * |Real.log t| ≤ (|b| + 1) * (c / (2 * (|b| + 1)) * t) := by
          gcongr; linarith
      _ = _ := by field_simp
  filter_upwards [h1, eventually_ge_atTop (2 * |a| / c)] with t h2 h3
  rw [div_le_iff₀ hc] at h3
  have h4 : b * Real.log t ≤ |b| * |Real.log t| := by rw [← abs_mul]; exact le_abs_self _
  linarith [le_abs_self a]

/-- The real numbers `x` with `log x` large. -/
theorem exists_log_ge {p : ℝ → Prop} (h : ∀ᶠ t : ℝ in atTop, p t) :
    ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x → p (Real.log x) := by
  obtain ⟨t₀, ht⟩ := eventually_atTop.1 h
  refine ⟨Real.exp (max t₀ 1), Real.one_lt_exp_iff.2 (by positivity), fun x hx => ht _ ?_⟩
  exact (le_max_left _ _).trans ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx)).2 hx)

/-- **Lower comparison.** -/
theorem lower_comparison [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {h : ι → ℕ} (hh : Function.Injective h) {δ : ℝ} (hδ : 0 < δ) (ℓ : ℕ) :
    ∃ c x₀ : ℝ, 0 < c ∧ 1 < x₀ ∧ ∀ (F : (ι → ℝ) → ℝ) (D : ℝ), TestFunction F D → D ≤ 2 ^ ℓ →
      ∀ x : ℝ, x₀ ≤ x → ∀ u v : ℕ, u ≤ v → x ^ δ ≤ (v : ℝ) - u →
      c * ((v : ℝ) - u) * poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) ≤
        ∑ n ∈ Ioc u v, F (fun i => f i (n + h i)) := by
  classical
  set k := Fintype.card ι with hk
  obtain ⟨E, hE⟩ := sieve_two_sided k
  obtain ⟨C, hC⟩ := growth_powFn hf.one_lt ℓ
  obtain ⟨T, L₁, hT0, hL₁, hhalf⟩ := Growth.half (ι := ι) (A := 2 ^ ℓ) (C := C) (by positivity)
  set P : ℕ := 2 * k + ∑ i, h i + 1 + ⌈16 * T ^ 2⌉₊ with hP
  have hPk : 2 * k ≤ P := by omega
  have hPh : ∀ i, h i < P := by
    intro i
    have : h i ≤ ∑ i, h i := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    omega
  have hPT : 16 * T ^ 2 ≤ P := by
    have h1 := Nat.le_ceil (16 * T ^ 2)
    have h2 : (⌈16 * T ^ 2⌉₊ : ℝ) ≤ P := by exact_mod_cast (by omega : ⌈16 * T ^ 2⌉₊ ≤ P)
    linarith
  obtain ⟨c₁, hc₁, hmert⟩ := sum_inv_pool_bounds P
  set η : ℝ := δ / 8 with hη
  have hη0 : 0 < η := by positivity
  set U : ℝ := 1 + 16 * T / η + 4 * E / δ with hU
  have hU1 : 1 ≤ U := by
    have h1 : 0 ≤ 16 * T / η := by positivity
    have h2 : 0 ≤ 4 * E / δ := by positivity
    linarith
  have hU0 : 0 < U := by linarith
  have hUT : 16 * T ≤ U * η := by
    have h1 : 16 * T / η ≤ U := by
      have h2 : 0 ≤ 4 * E / δ := by positivity
      linarith
    rwa [div_le_iff₀ hη0] at h1
  have hUE : 4 * E ≤ U * δ := by
    have h1 : 4 * E / δ ≤ U := by
      have h2 : 0 ≤ 16 * T / η := by positivity
      linarith
    rwa [div_le_iff₀ hδ] at h1
  set c₂ := c₁ + Real.log U with hc₂
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  set K : ℝ := Real.exp (-(k * c₁) - k ^ 2) with hK
  set K' : ℝ := Real.exp (-(2 * c₂ * T)) with hK'
  -- large `x`
  have hev : ∀ᶠ t : ℝ in atTop, U * Real.log 4 ≤ t ∧ L₁ + 2 * c₂ + 2 ≤ Real.log t ∧
      (Real.log 4 + k * c₁ + k ^ 2) + k * Real.log t ≤ δ / 2 * t := by
    refine (eventually_ge_atTop _).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and (eventually_log_le _ _ (by positivity)))
  obtain ⟨x₀, hx₀, hlarge⟩ := exists_log_ge hev
  refine ⟨K * K' / 32, x₀, by positivity, hx₀, fun F D hF hD x hx u v huv hxv => ?_⟩
  obtain ⟨ht1, ht2, ht3⟩ := hlarge x hx
  have hx0 : 0 < x := by linarith
  set t := Real.log x with ht
  set L := Real.log t with hL
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by nlinarith
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = t := Real.exp_log ht0
  have hxe : ∀ a : ℝ, x ^ a = Real.exp (a * t) := fun a => by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  set Y : ℝ := Real.exp (t / U) with hY
  have hlogY : Real.log Y = t / U := Real.log_exp _
  have hY4 : 4 ≤ Y := by
    rw [hY, ← Real.log_le_iff_le_exp (by norm_num), le_div_iff₀ hU0]; linarith
  have hllY : Real.log (Real.log Y) = L - Real.log U := by
    rw [hlogY, Real.log_div ht0.ne' hU0.ne']
  obtain ⟨hlam1, hlam2⟩ := hmert Y hY4
  rw [hllY] at hlam1 hlam2
  set S := pool P Y with hS
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ∑ p ∈ S, 1 / (p : ℝ) := ⟨_, rfl⟩
  rw [← hlam] at hlam1 hlam2
  have hlamL : L - c₂ ≤ lam := by rw [hc₂]; linarith
  have hlamU : lam ≤ L + c₁ := by linarith
  have hhalfL : L / 2 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  set W := ∏ p ∈ S, (1 - (k : ℝ) / p) with hW
  have hWge : Real.exp (-(k * L)) * K ≤ W := by
    have h1 := (avoid_bounds (k := k) (P := P) (by omega) hPk S
      (fun p hp => (mem_filter.1 hp).2)).1
    rw [← hlam] at h1
    refine le_trans ?_ h1
    rw [hK, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (k : ℝ) * lam ≤ k * (L + c₁) := by gcongr
    linarith
  set X : ℝ := x ^ η with hX
  have hX1 : 1 < X := by rw [hX, hxe]; exact Real.one_lt_exp_iff.2 (by positivity)
  have hlogX : Real.log X = η * t := by rw [hX, hxe, Real.log_exp]
  have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
  have hsmall : 4 * X ^ 2 * (⌊Y⌋₊ : ℝ) ^ E ≤ ((v : ℝ) - u) * W := by
    have h1 : (⌊Y⌋₊ : ℝ) ^ E ≤ Real.exp (δ / 4 * t) := by
      calc (⌊Y⌋₊ : ℝ) ^ E ≤ Y ^ E := by
            have := Nat.floor_le (show 0 ≤ Y by linarith); gcongr
        _ = Real.exp (E * (t / U)) := by rw [hY, Real.exp_nat_mul]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            have h2 : (E : ℝ) / U ≤ δ / 4 := by rw [div_le_iff₀ hU0]; linarith
            calc (E : ℝ) * (t / U) = E / U * t := by ring
              _ ≤ _ := by gcongr
    have h3 : X ^ 2 = Real.exp (δ / 4 * t) := by
      rw [hX, hxe, ← Real.exp_nat_mul, hη]; congr 1; push_cast; ring
    calc 4 * X ^ 2 * (⌊Y⌋₊ : ℝ) ^ E ≤ 4 * Real.exp (δ / 4 * t) * Real.exp (δ / 4 * t) := by
          rw [h3]; gcongr
      _ = Real.exp (Real.log 4 + δ / 2 * t) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ Real.exp (δ * t) * (Real.exp (-(k * L)) * K) := by
          rw [hK, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.2
          linarith
      _ ≤ _ := by rw [← hxe]; gcongr
  -- the truncated expectation
  have hG := hC F D hF hD
  obtain ⟨Sf, hSf, hhalf'⟩ := hhalf _ hG L (by linarith)
  have hratio : ∀ m ∈ Sf, (∑ i, (m i : ℝ)) ≤ 2 * T * lam := by
    intro m hm
    have h1 := hSf m hm
    have h2 : T * L ≤ T * (2 * lam) := by gcongr; linarith
    linarith
  have hcore := lower_core hf hF hE hh hPk hPh (by linarith) hX1 hlam hlam0 huv hsmall Sf
    (fun m hm => by
      have h1 := hratio m hm
      have h0 : 0 ≤ ∑ i, (m i : ℝ) := sum_nonneg fun i _ => by positivity
      have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      rw [div_le_iff₀ (by positivity)]
      calc (∑ i, (m i : ℝ)) ^ 2 ≤ (2 * T * lam) ^ 2 := by gcongr
        _ = 1 / 4 * (lam ^ 2 * (16 * T ^ 2)) := by ring
        _ ≤ _ := by gcongr)
    (fun m hm => by
      have h1 := hratio m hm
      have h0 : 0 ≤ ∑ i, (m i : ℝ) := sum_nonneg fun i _ => by positivity
      have h2 := sum_log_pool_le P (Y := Y) (by linarith)
      rw [hlogY] at h2
      rw [hlogX, div_le_iff₀ (by positivity)]
      calc (∑ i, (m i : ℝ)) * ∑ p ∈ pool P Y, Real.log p / p ≤
            (2 * T * lam) * (2 * (t / U)) := by
            apply mul_le_mul h1 h2 _ (by positivity)
            exact sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (by positivity)
        _ = lam * t / U * (16 * T) / 4 := by ring
        _ ≤ lam * t / U * (U * η) / 4 := by gcongr
        _ = _ := by field_simp)
  have hterm : ∀ m ∈ Sf, K' * ((∏ i, L ^ m i / (m i).factorial) * powFn F b m) ≤
      (∏ i, lam ^ m i / (m i).factorial) * powFn F b m := by
    intro m hm
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hG.nonneg m)
    have hc₂0 : 0 ≤ c₂ := by linarith
    have h1 : L * Real.exp (-2 * (c₂ / L)) ≤ lam := by
      have h2 := Erdos301Density.one_sub_ge_exp (y := c₂ / L) (by positivity)
        (by rw [div_le_iff₀ hL0]; linarith)
      calc _ ≤ L * (1 - c₂ / L) := by gcongr
        _ = L - c₂ := by field_simp
        _ ≤ _ := hlamL
    calc K' * ∏ i, L ^ m i / (m i).factorial
        ≤ Real.exp (-2 * (c₂ / L) * ∑ i, (m i : ℝ)) * ∏ i, L ^ m i / (m i).factorial := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.exp_le_exp.2
          have h3 : 2 * (c₂ / L) * ∑ i, (m i : ℝ) ≤ 2 * (c₂ / L) * (T * L) := by
            have := hSf m hm; gcongr
          have h4 : 2 * (c₂ / L) * (T * L) = 2 * c₂ * T := by field_simp
          linarith
      _ = ∏ i, (L * Real.exp (-2 * (c₂ / L))) ^ m i / (m i).factorial := by
          rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
          apply prod_congr rfl
          intro i _
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm ((m i : ℕ) : ℝ)]; ring
      _ ≤ _ := by
          apply prod_le_prod₀ (fun i _ => by positivity)
          intro i _
          gcongr
  have hsum0 : 0 ≤ ∑ m ∈ Sf, (∏ i, L ^ m i / (m i).factorial) * powFn F b m :=
    sum_nonneg fun m _ => mul_nonneg (by positivity) (hG.nonneg m)
  have hsum1 := sum_le_sum hterm
  rw [← mul_sum] at hsum1
  calc K * K' / 32 * ((v : ℝ) - u) * poissonMean (fun _ => L) (powFn F b)
      = K * K' / 8 * ((v : ℝ) - u) * (poissonMean (fun _ => L) (powFn F b) / 4) := by ring
    _ ≤ K * K' / 8 * ((v : ℝ) - u) * (Real.exp (-(k * L)) *
          ∑ m ∈ Sf, (∏ i, L ^ m i / (m i).factorial) * powFn F b m) := by gcongr
    _ = ((v : ℝ) - u) * (Real.exp (-(k * L)) * K) / 8 *
          (K' * ∑ m ∈ Sf, (∏ i, L ^ m i / (m i).factorial) * powFn F b m) := by ring
    _ ≤ ((v : ℝ) - u) * W / 8 *
          ∑ m ∈ Sf, (∏ i, lam ^ m i / (m i).factorial) * powFn F b m := by
        have h1 : 0 ≤ W := le_trans (by positivity) hWge
        gcongr
    _ ≤ _ := hcore

end HallTenenbaumMinimum
