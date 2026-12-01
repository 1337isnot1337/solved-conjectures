import Conjectures.NemethSeberryShuAlternativePairing
import Conjectures.NemethSeberryShuRookCoefficients
import Conjectures.NemethSeberryShuRookRateBounds

/-! Summing the rook coefficient estimates in the normalized permanent. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

private theorem abs_tsum_geometric_tail_le {f : ℕ → ℝ}
    (h : ∀ m, ‖f m‖ ≤ (1 / 2 : ℝ) ^ m) (L : ℕ) :
    |∑' m : ℕ, f (m + (L + 1))| ≤ 1 / ((L : ℝ) + 1) := by
  have hgeometric : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + (L + 1))) :=
    (summable_nat_add_iff (L + 1)).mpr summable_geometric_two
  have hnorm : Summable (fun m : ℕ => ‖f (m + (L + 1))‖) :=
    hgeometric.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => h (m + (L + 1)))
  have hpow : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L))
  calc
    _ ≤ ∑' m : ℕ, ‖f (m + (L + 1))‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + (L + 1)) :=
      hnorm.tsum_le_tsum (fun m => h (m + (L + 1))) hgeometric
    _ = 1 / (2 : ℝ) ^ L := by
      simp_rw [pow_add (1 / 2 : ℝ) _ (L + 1)]
      rw [tsum_mul_right, tsum_geometric_two, pow_succ, div_pow]
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow

/-- A uniform low-degree comparison and a geometric pairing bound give a
reciprocal-order estimate for the normalized permanent. -/
theorem normalized_permanent_sub_pairing_tsum_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ),
        let n := Fintype.card α
        0 < n →
        (∀ i, ∑ j, |B i j| ≤ 1 / 4096) →
        (∀ m ≤ n / 64, |rookCoefficient B m - pairingRookCoefficient B m| ≤
          ((m : ℝ) + 1) ^ 2 * (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m)) →
        (∀ m, |pairingRookCoefficient B m| ≤ (1 / 16 : ℝ) ^ m) →
        |(n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent /
          (n.factorial : ℝ) - ∑' m, pairingRookCoefficient B m| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hlow⟩ := normalized_rook_low_error_sum_le
  refine ⟨C + 128, by positivity, ?_⟩
  intro α _ _ B n hn hrow hcompare hlead
  let L := n / 64
  let a : ℕ → ℝ := fun m => rookNormalization n m * rookCoefficient B m
  let b : ℕ → ℝ := pairingRookCoefficient B
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hLle : L ≤ n := Nat.div_le_self _ _
  have hcut : n < (L + 1) * 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp (Nat.lt_succ_self L)
  have hcutR : (n : ℝ) < ((L : ℝ) + 1) * 64 := by exact_mod_cast hcut
  have hlo :
      |(∑ m ∈ range (L + 1), a m) - ∑ m ∈ range (L + 1), b m| ≤ C / (n : ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine hlow n hn (range (L + 1)) (rookCoefficient B) b
      (fun m hm => Nat.lt_succ_iff.mp (mem_range.mp hm))
      (fun m hm => hcompare m (Nat.lt_succ_iff.mp (mem_range.mp hm))) ?_
    intro m _
    refine (hlead m).trans ?_
    have hsq : 1 ≤ ((m : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsq (show 0 ≤ (1 / 16 : ℝ) ^ m by positivity)
  have hahi : |∑ m ∈ Ioc L n, a m| ≤ 64 / (n : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (normalized_rook_tail_le B hn hrow)
  have hbhalf (m : ℕ) : ‖b m‖ ≤ (1 / 2 : ℝ) ^ m := by
    rw [Real.norm_eq_abs]
    exact (hlead m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  have hbs : Summable b :=
    (summable_geometric_two.of_nonneg_of_le (fun m => norm_nonneg (b m)) hbhalf).of_norm
  have hbhi : |∑' m : ℕ, b (m + (L + 1))| ≤ 64 / (n : ℝ) := by
    refine (abs_tsum_geometric_tail_le hbhalf L).trans ?_
    exact (div_le_div_iff₀ (by positivity) hnR).mpr (by linarith)
  have hsplit :
      (∑ m ∈ range (L + 1), a m) + (∑ m ∈ Ioc L n, a m) = ∑ m ∈ range (n + 1), a m := by
    have hIco : Ioc L n = Ico (L + 1) (n + 1) := by
      ext m
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hIco, sum_range_add_sum_Ico _ (Nat.succ_le_succ hLle)]
  have hp :
      (n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent /
        (n.factorial : ℝ) = ∑ m ∈ range (n + 1), a m :=
    normalized_permanent_eq_sum_rookCoefficient B hn
  change |(n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent /
    (n.factorial : ℝ) - ∑' m, b m| ≤ _
  rw [hp, ← hsplit, ← hbs.sum_add_tsum_nat_add (L + 1)]
  let u := (∑ m ∈ range (L + 1), a m) - ∑ m ∈ range (L + 1), b m
  let v := ∑ m ∈ Ioc L n, a m
  let w := ∑' m : ℕ, b (m + (L + 1))
  have hparts : |u + v - w| ≤ |u| + |v| + |w| := by
    have h := abs_sub_le (u + v) 0 w
    rw [sub_zero, zero_sub, abs_neg] at h
    exact h.trans (add_le_add (abs_add_le u v) le_rfl)
  calc
    _ = |u + v - w| := by
      dsimp [u, v, w]
      congr 1
      ring
    _ ≤ |u| + |v| + |w| := hparts
    _ ≤ C / (n : ℝ) + 64 / (n : ℝ) + 64 / (n : ℝ) :=
      add_le_add (add_le_add hlo hahi) hbhi
    _ = _ := by ring

end NemethSeberryShu
