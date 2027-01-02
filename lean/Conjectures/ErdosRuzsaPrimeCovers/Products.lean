import Conjectures.ErdosRuzsaPrimeCovers.Defs

/-!
# Consequences of Mertens' product theorem

From `MertensProductTheorem` (stated for `∏_{p ≤ x}`) we derive the same asymptotic for the
strict product `Vb z = ∏_{p < z}`, and two-sided bounds `≍ 1 / log` for both products.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

local notation "γE" => Real.exp eulerMascheroniConstant

theorem expγ_pos : 0 < γE := Real.exp_pos _

theorem one_le_expγ : 1 ≤ γE := by
  have := one_half_lt_eulerMascheroniConstant
  exact Real.one_le_exp (by linarith)

/-- The product over `p ≤ y`, as a strict product. -/
theorem prod_primesLe_eq_Vb (y : ℝ) :
    ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) = Vb ((⌊y⌋₊ : ℝ) + 1) := by
  unfold Vb primesLe
  congr 2
  rw [show ((⌊y⌋₊ : ℝ) + 1) = ((⌊y⌋₊ + 1 : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]

/-- Mertens' theorem for the strict product `∏_{p < z}`. -/
theorem mertens_strict (hM : MertensProductTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 3 ≤ z → |Vb z * γE * Real.log z - 1| ≤ C / Real.log z := by
  obtain ⟨C, hC⟩ := hM
  have hC0 : 0 ≤ C := by
    have h := hC 2 le_rfl
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := (abs_nonneg _).trans h
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hl)
  refine ⟨2 * (C + γE), by linarith [expγ_pos], fun z hz => ?_⟩
  set n : ℕ := ⌈z⌉₊ - 1
  have hceil1 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
  have hceil2 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc3 : 3 ≤ ⌈z⌉₊ := by
    have : (3 : ℝ) ≤ ⌈z⌉₊ := le_trans hz hceil1
    exact_mod_cast this
  have hn : (n : ℝ) = (⌈z⌉₊ : ℝ) - 1 := by
    simp only [n]; rw [Nat.cast_sub (by omega)]; simp
  set x : ℝ := (n : ℝ) with hxdef
  have hx2 : 2 ≤ x := by rw [hn]; have : (3:ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast hc3
                         linarith
  have hxz : x < z := by rw [hn]; linarith
  have hzx : z - 1 ≤ x := by rw [hn]; linarith
  have hprod : ∏ p ∈ primesLe x, (1 - 1 / (p : ℝ)) = Vb z := by
    unfold primesLe Vb
    congr 2
    simp only [x, Nat.floor_natCast, n]; omega
  have h := hC x hx2
  rw [hprod] at h
  set V := Vb z
  have hV0 := Vb_pos z
  have hV1 := Vb_le_one z
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlz3 : 1 ≤ Real.log z := by
    have : Real.log 3 ≤ Real.log z := Real.log_le_log (by norm_num) hz
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hlxz : Real.log x ≤ Real.log z := Real.log_le_log (by linarith) hxz.le
  have hdiff : Real.log z - Real.log x ≤ 1 / x := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < z / x by apply div_pos <;> linarith)
    have e : z / x - 1 = (z - x) / x := by field_simp
    have e2 : (z - x) / x ≤ 1 / x := div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hxlog : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hlxpos : 0 < Real.log x := by linarith
  have hinvx : 1 / x ≤ 1 / Real.log x := one_div_le_one_div_of_le hlxpos hxlog
  have hhalf : Real.log z ≤ 2 * Real.log x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2
    linarith
  have hE := expγ_pos
  -- |V E lz - 1| ≤ |V E lx - 1| + V E (lz - lx)
  have hVE : 0 ≤ V * γE := by positivity
  have k1 : V * γE * (Real.log z - Real.log x) ≤ γE * (1 / Real.log x) := by
    have : V * γE ≤ γE := by nlinarith
    calc V * γE * (Real.log z - Real.log x) ≤ γE * (Real.log z - Real.log x) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ ≤ γE * (1 / Real.log x) := mul_le_mul_of_nonneg_left (by linarith) hE.le
  have k2 : |V * γE * Real.log z - 1| ≤ |V * γE * Real.log x - 1| +
      V * γE * (Real.log z - Real.log x) := by
    have : V * γE * Real.log z - 1 = (V * γE * Real.log x - 1) +
        V * γE * (Real.log z - Real.log x) := by ring
    rw [this]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_of_nonneg (mul_nonneg hVE (by linarith))]
  have k3 : C / Real.log x + γE * (1 / Real.log x) ≤ 2 * (C + γE) / Real.log z := by
    have e : C / Real.log x + γE * (1 / Real.log x) = (C + γE) / Real.log x := by ring
    rw [e, div_le_div_iff₀ hlxpos (by linarith)]
    nlinarith
  linarith

theorem Vb_upper (hM : MertensProductTheorem) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 2 ≤ z → Vb z ≤ C / Real.log z := by
  obtain ⟨C, hC0, hC⟩ := mertens_strict hM
  refine ⟨max 2 (1 + C), by positivity, fun z hz => ?_⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlz]
  by_cases h3 : 3 ≤ z
  · have h := (abs_le.1 (hC z h3)).2
    have hlz1 : 1 ≤ Real.log z := by
      have : Real.log 3 ≤ Real.log z := Real.log_le_log (by norm_num) h3
      have h3 : (1 : ℝ) < Real.log 3 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        have := Real.exp_one_lt_d9; linarith
      linarith
    have : C / Real.log z ≤ C := div_le_self hC0 hlz1
    have hE := one_le_expγ
    have hV := Vb_pos z
    have : Vb z * Real.log z ≤ Vb z * γE * Real.log z := by
      have := mul_pos hV hlz; nlinarith
    linarith [le_max_right 2 (1 + C)]
  · have hl3 : Real.log z ≤ 2 := by
      have : Real.log z ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        have := Real.add_one_le_exp (2:ℝ); linarith
      linarith
    have := Vb_le_one z
    have := Vb_pos z
    have : Vb z * Real.log z ≤ Real.log z := by nlinarith
    linarith [le_max_left 2 (1 + C)]

theorem Vb_lower (hM : MertensProductTheorem) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 2 ≤ z → c / Real.log z ≤ Vb z := by
  obtain ⟨C, hC0, hC⟩ := mertens_strict hM
  set z1 : ℝ := max 3 (Real.exp (2 * C + 1))
  have hz13 : 3 ≤ z1 := le_max_left _ _
  have hlz1 : 2 * C + 1 ≤ Real.log z1 := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact le_max_right _ _
  have hE := expγ_pos
  have key : ∀ z, z1 ≤ z → 1 / (2 * γE * Real.log z) ≤ Vb z := by
    intro z hz
    have hz3 : 3 ≤ z := le_trans hz13 hz
    have hlz : 2 * C + 1 ≤ Real.log z :=
      le_trans hlz1 (Real.log_le_log (by linarith) hz)
    have hlzp : 0 < Real.log z := by linarith
    have h := (abs_le.1 (hC z hz3)).1
    have : C / Real.log z ≤ 1 / 2 := by
      rw [div_le_iff₀ hlzp]; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlz1p : 0 < Real.log z1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (2 * γE * Real.log z1), by positivity, fun z hz => ?_⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  by_cases h : z1 ≤ z
  · refine le_trans ?_ (key z h)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.log z1 ≤ Real.log z := Real.log_le_log (by linarith) h
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    nlinarith [mul_pos hE hlz, mul_pos hE hlz1p]
  · have h1 := key z1 le_rfl
    have h2 := Vb_anti (le_of_lt (not_le.1 h))
    refine le_trans ?_ (le_trans h1 h2)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
    nlinarith [mul_pos hE hlz1p]

/-- Bounds for `∏_{p ≤ y} (1 - 1/p)`. -/
theorem primesLe_prod_bounds (hM : MertensProductTheorem) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      c / Real.log y ≤ ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ≤ C / Real.log y := by
  obtain ⟨c, hc, hlow⟩ := Vb_lower hM
  obtain ⟨C, hC, hup⟩ := Vb_upper hM
  refine ⟨c / 2, C, by positivity, hC, fun y hy => ?_⟩
  rw [prod_primesLe_eq_Vb]
  have hf1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hf2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  constructor
  · refine le_trans ?_ (hlow _ (by linarith))
    have h1 : Real.log ((⌊y⌋₊ : ℝ) + 1) ≤ 2 * Real.log y := by
      rw [← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have h0 : 0 < Real.log ((⌊y⌋₊ : ℝ) + 1) := Real.log_pos (by linarith)
    rw [div_div, div_le_div_iff₀ (by positivity) h0]
    nlinarith
  · refine le_trans (hup _ (by linarith)) ?_
    exact div_le_div_of_nonneg_left hC.le hly (Real.log_le_log (by linarith) hf1.le)

end ErdosRuzsaPrimeCovers
