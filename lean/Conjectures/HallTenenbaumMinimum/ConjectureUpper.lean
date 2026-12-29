import Conjectures.HallTenenbaumMinimum.ConjectureLower

/-!
# Hall–Tenenbaum minimum: consecutive integers, upper bound

The upper half of (1) of `PROOF.md`. The integers `n ≤ √x` contribute `O(x ^ (3 / 4))` by the
crude bound of Section 1 of `SIEVE.md`, and the upper comparison on `(√x, x]` with the
evaluation of `E exp (log 2 min_j P_j)` bounds the rest.
-/

namespace HallTenenbaumMinimum

open Finset Filter

/-- `x ^ (3 / 4)` is negligible against the main term. -/
theorem three_quarters_le {x γ e : ℝ} (hx : 1 < x) (hγ : 0 ≤ γ) (he : 0 ≤ e)
    (hlx : 1 ≤ Real.log x) (hll : 0 < Real.log (Real.log x))
    (hlog : e * Real.log (Real.log x) ≤ 1 / 4 * Real.log x) :
    x ^ (3 / 4 : ℝ) ≤ x * (Real.log x ^ γ * Real.log (Real.log x) ^ (-e)) := by
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ Real.log x ^ γ := Real.one_le_rpow hlx hγ
  have h2 : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
    have := Real.log_le_sub_one_of_pos hll
    linarith
  have h3 : x ^ (-(1 / 4 : ℝ)) ≤ Real.log (Real.log x) ^ (-e) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hll]
    apply Real.exp_le_exp.2
    nlinarith
  have h4 : x ^ (3 / 4 : ℝ) = x * x ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
  rw [h4]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  calc x ^ (-(1 / 4 : ℝ)) = 1 * x ^ (-(1 / 4 : ℝ)) := (one_mul _).symm
    _ ≤ _ := mul_le_mul h1 h3 (by positivity) (by positivity)

/-- The integers up to `√x` contribute `O(x ^ (3 / 4))`. -/
theorem small_part_le {k : ℕ} [Nonempty (Fin k)] {Ccr : ℝ} (hC : 0 < Ccr)
    (hcr : ∀ (F : (Fin k → ℝ) → ℝ) (D : ℝ), TestFunction F D → D ≤ 2 ^ 1 → ∀ x : ℝ, 1 ≤ x →
      ∀ N : Fin k → ℕ, (∀ i, N i ≠ 0) → (∀ i, (N i : ℝ) ≤ x ^ 2) →
        F (fun i => tauPow 1 (N i)) ≤ Ccr * x ^ (1 / 4 : ℝ) * F (fun _ => 1))
    {x : ℝ} (hx : (k : ℝ) + 9 ≤ x) (u : ℕ) (hu : (u : ℝ) ≤ √x) :
    ∑ n ∈ Ioc 0 u, minF (fun i : Fin k => tauPow 1 (n + (i : ℕ))) ≤ Ccr * x ^ (3 / 4 : ℝ) := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hx0 : 0 < x := by linarith
  have hsx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : 1 ≤ √x := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsle : √x ≤ x := by nlinarith
  have hx2 : x + k ≤ x ^ 2 := by nlinarith
  have hone : minF (fun _ : Fin k => (1 : ℝ)) = 1 := by
    unfold minF; exact inf'_const _ _
  have hpt : ∀ n ∈ Ioc 0 u, minF (fun i : Fin k => tauPow 1 (n + (i : ℕ))) ≤
      Ccr * x ^ (1 / 4 : ℝ) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
    have hnu : (n : ℝ) ≤ √x := le_trans (by exact_mod_cast hn2) hu
    have hN : ∀ i : Fin k, ((n + (i : ℕ) : ℕ) : ℝ) ≤ x ^ 2 := by
      intro i
      have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.2.le
      push_cast
      linarith
    have h1 := hcr minF 2 testFunction_minF (by norm_num) x (by linarith) (fun i => n + (i : ℕ))
      (fun i => by omega) hN
    rwa [hone, mul_one] at h1
  calc _ ≤ ∑ n ∈ Ioc 0 u, Ccr * x ^ (1 / 4 : ℝ) := sum_le_sum hpt
    _ = u * (Ccr * x ^ (1 / 4 : ℝ)) := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
    _ ≤ √x * (Ccr * x ^ (1 / 4 : ℝ)) := by gcongr
    _ = Ccr * x ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx0]; norm_num

/-- **Upper bound of the Hall–Tenenbaum estimate** (1) of `PROOF.md`, conjectured by Hall and
Tenenbaum. -/
theorem hall_tenenbaum_upper (k : ℕ) (hk : 0 < k) : ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Icc 1 ⌊x⌋₊, (range k).inf' ⟨0, mem_range.2 hk⟩
        (fun j => (((n + j).divisors.card : ℕ) : ℝ)) ≤
      C * x * (Real.log x ^ gammaK k * Real.log (Real.log x) ^ (-((k : ℝ) - 1) / 2)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hf := multData_tauPow (c := fun _ : Fin k => (1 : ℝ)) (fun _ => one_pos)
  have hinj : Function.Injective (fun j : Fin k => (j : ℕ)) := Fin.val_injective
  obtain ⟨C₁, x₁, hC₁, -, hup⟩ := upper_comparison hf hinj (one_half_pos (α := ℝ)) 1
  obtain ⟨Ccr, hCcr, hcr⟩ := crude_bound hf 1 (show (0 : ℝ) < 1 / 4 by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨t1, t2, t3⟩ := tilt_tau (ι := Fin k) (k := k) (Fintype.card_fin k).symm
  obtain ⟨_c₂, C₂, L₀, _hc₂, hC₂, hL₀, hmean⟩ := mean_exp_min_bounds
    (a := fun _ : Fin k => 1 * Real.log 2) (fun _ => by positivity)
    (by positivity : (0 : ℝ) < 2 ^ (1 / (k : ℝ)) * Real.log 2) t1
  rw [t2, t3, card_univ, Fintype.card_fin] at hmean
  have ea : (fun i : Fin k => Real.log ((fun _ : Fin k => (2 : ℝ) ^ (1 : ℝ)) i)) =
      fun _ => 1 * Real.log 2 := funext fun _ => Real.log_rpow two_pos 1
  set e : ℝ := ((k : ℝ) - 1) / 2 with he
  have he0 : 0 ≤ e := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [he]; linarith
  have hev : ∀ᶠ t : ℝ in atTop, 0 + e * Real.log t ≤ 1 / 4 * t ∧ Real.exp 1 ≤ t :=
    (eventually_log_le 0 e (by norm_num : (0 : ℝ) < 1 / 4)).and (eventually_ge_atTop _)
  obtain ⟨x₂, -, hx₂⟩ := exists_log_ge hev
  refine ⟨C₁ * C₂ + Ccr, max (max x₁ x₂) (max ((k : ℝ) + 9) (Real.exp (Real.exp L₀))),
    by positivity, fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxk : (k : ℝ) + 9 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxL : Real.exp (Real.exp L₀) ≤ x := le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) hx
  obtain ⟨hl1, hl2'⟩ := hx₂ x hx2
  rw [zero_add] at hl1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hx9 : 9 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hl2'
  have hlx0 : 0 < Real.log x := by linarith
  have hLx : L₀ ≤ Real.log (Real.log x) := by
    have h1 : Real.exp L₀ ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hxL
      rwa [Real.log_exp] at this
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hll : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by linarith) hLx
  set T := Real.log x ^ gammaK k * Real.log (Real.log x) ^ (-((k : ℝ) - 1) / 2) with hT
  have hT0 : 0 ≤ T := by positivity
  -- the summands
  have hterm : ∀ n : ℕ, (range k).inf' ⟨0, mem_range.2 hk⟩
      (fun j => (((n + j).divisors.card : ℕ) : ℝ)) =
      minF (fun i : Fin k => tauPow 1 (n + (i : ℕ))) := by
    intro n
    rw [range_inf'_eq hk]
    unfold minF
    simp only [tauPow_apply one_ne_zero, Real.rpow_one]
  simp only [hterm]
  -- the split at `√x`
  set u := ⌊√x⌋₊ with hu
  set v := ⌊x⌋₊ with hv
  have hs3 : 3 ≤ √x := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx9
  have hsx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hu1 : (u : ℝ) ≤ √x := Nat.floor_le (by positivity)
  have hu2 : √x < u + 1 := Nat.lt_floor_add_one _
  have hv1 : (v : ℝ) ≤ x := Nat.floor_le hx0.le
  have hv2 : x < v + 1 := Nat.lt_floor_add_one _
  have huv : u ≤ v := Nat.floor_le_floor (by nlinarith)
  have hIcc : Icc 1 v = Ioc 0 v := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc, ← sum_Ioc_consecutive _ (Nat.zero_le u) huv]
  -- the main part
  have hvx : ∀ i : Fin k, ((v + (i : ℕ) : ℕ) : ℝ) ≤ x ^ 2 := fun i => by
    have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.2.le
    push_cast
    nlinarith
  have hsq : x ^ (1 / 2 : ℝ) ≤ (v : ℝ) - u := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith
  have hbig := hup minF 2 testFunction_minF (by norm_num) x hx1 u v huv hsq hvx
  have hpm : poissonMean (fun _ => Real.log (Real.log x)) (powFn minF fun _ : Fin k => (2 : ℝ) ^ (1 : ℝ)) =
      poissonMean (fun _ => Real.log (Real.log x)) (expMin (fun _ : Fin k => 1 * Real.log 2)) := by
    unfold poissonMean
    congr 1
    funext m
    rw [powFn_minF (fun _ => by positivity), ea]
  rw [hpm] at hbig
  obtain ⟨-, hM⟩ := hmean _ hLx
  have hpow : Real.exp ((k : ℝ) * ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) * Real.log (Real.log x)) =
      Real.log x ^ gammaK k := by
    rw [Real.rpow_def_of_pos hlx0, mul_comm]; rfl
  rw [hpow, ← hT] at hM
  have hM0 : 0 ≤ poissonMean (fun _ => Real.log (Real.log x)) (expMin (fun _ : Fin k => 1 * Real.log 2)) := by
    obtain ⟨CG, -, hG⟩ := expMin_growth (fun _ : Fin k => by positivity : ∀ _ : Fin k, 0 < 1 * Real.log 2)
    exact hG.zero_nonneg.trans (hG.zero_le_mean hll.le)
  have hbig' : ∑ n ∈ Ioc u v, minF (fun i : Fin k => tauPow 1 (n + (i : ℕ))) ≤
      C₁ * C₂ * x * T := by
    refine hbig.trans ?_
    have hvu : (v : ℝ) - u ≤ x := by
      have : (0 : ℝ) ≤ u := by positivity
      linarith
    calc C₁ * ((v : ℝ) - u) * _ ≤ C₁ * x * (C₂ * T) := by gcongr
      _ = _ := by ring
  have hsmall := small_part_le hCcr hcr hxk u hu1
  have h34 := three_quarters_le (by linarith : 1 < x) (gammaK_nonneg k) he0 hlx1 hll hl1
  rw [show -((k : ℝ) - 1) / 2 = -e by rw [he]; ring] at hT
  rw [← hT] at h34
  calc _ ≤ Ccr * x ^ (3 / 4 : ℝ) + C₁ * C₂ * x * T := add_le_add hsmall hbig'
    _ ≤ Ccr * (x * T) + C₁ * C₂ * x * T := by gcongr
    _ = _ := by rw [hT]; ring

end HallTenenbaumMinimum
