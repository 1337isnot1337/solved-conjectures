import Conjectures.SimplexCoverDeficit

/-!
# Beating the regular simplex in sufficiently high dimensions

The lower bound for the achievable deficit tends to a number strictly
larger than one half. The deficit for the benchmark never exceeds one half.
No limit theorem for optimal covers is used here.
-/
open Filter
namespace SimplexSphereCover
noncomputable section

lemma lam_lower (n : ℕ) : 1 - 2/((n:ℝ)+1) ≤ lam n := by
  have h : (n:ℝ) ≤ 2 * rHalf n + 1 := by
    exact_mod_cast (show n ≤ 2*rHalf n + 1 by unfold rHalf; omega)
  have h' : (rHalf n : ℝ) ≤ sHalf n := by exact_mod_cast rHalf_le_sHalf n
  calc
    1 - 2/((n:ℝ)+1) ≤ (rHalf n : ℝ) / (rHalf n + 1) := by
      field_simp
      linarith only [h]
    _ ≤ lam n := by
      apply le_of_sq_le_sq _ (lam_nonneg n)
      rw [div_pow, lam_sq]
      push_cast
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (rHalf n))]

theorem benchmark_deficit {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) * (1 - simplexDiam n / 2) ≤ 1/2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have h : 2 - 1/(n:ℝ) ≤ simplexDiam n := by
    apply le_of_sq_le_sq _ (simplexDiam_pos n).le
    rw [simplexDiam_sq]
    calc
      _ ≤ 4 - 4 / ((n:ℝ)+1) := by
        field_simp
        linarith only [hn']
      _ ≤ _ := by
        have hl := lam_lower n
        rw [div_eq_mul_inv] at hl ⊢
        linarith only [hl]
  have hh := mul_le_mul_of_nonneg_left h hn0.le
  rw [mul_sub, mul_one_div_cancel hn0.ne'] at hh
  linarith only [hh]

theorem eventual_improvement :
    ∀ᶠ n : ℕ in atTop, 2-(threshold n)^2 < simplexDiam n := by
  filter_upwards [eventually_ge_atTop 1,
    comparison_limit.eventually_const_lt (show (1:ℝ)/2 < 67/130 by norm_num)] with n hn h
  have lt := lt_of_le_of_lt (benchmark_deficit hn) (lt_of_lt_of_le h (comparison_le n))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  linarith only [lt]

theorem eventual_ball :
    ∀ᶠ n : ℕ in atTop, ∃ C : Fin (n+1) → Set (Euc n),
      IsBallCover n (n+1) C ∧ PartsDiamLt C (simplexDiam n) := by
  filter_upwards [eventual_improvement] with n h
  obtain ⟨C,hC,hd⟩ := ballCover_repeat n
  exact ⟨C,hC,_,h,hd⟩

theorem eventual_sphere :
    ∀ᶠ n : ℕ in atTop, ∃ C : Fin (n+1) → Set (Euc n),
      IsSphereCover n (n+1) C ∧ PartsDiamLt C (simplexDiam n) := by
  filter_upwards [eventual_improvement] with n h
  obtain ⟨C,hC,hd⟩ := sphereCover_repeat n
  exact ⟨C,hC,_,h,hd⟩

end
end SimplexSphereCover
