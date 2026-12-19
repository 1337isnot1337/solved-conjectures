import Conjectures.CompoundTraceGrid

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

theorem Supports.nearby {s y r : ℝ} (h : Supports E k s) (hs : 0 < s)
    (h1 : 1 ≤ r) (hl : s ≤ y) (hu : y ≤ r * s) :
    peak (stretch E y) ≤ r ^ Fintype.card I * (y ^ k.val * rho E k) := by
  refine peak_upper E (hs.trans_le hl) fun j => ?_
  calc
    _ ≤ (r*s)^j.val * rho E j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs.le.trans hl) hu _) (rho_nn _ _)
    _ = r^j.val * (s^j.val * rho E j) := by rw [mul_pow,mul_assoc]
    _ ≤ r^j.val * (s^k.val * rho E k) :=
      mul_le_mul_of_nonneg_left (h j) (pow_nonneg (zero_le_one.trans h1) _)
    _ ≤ _ :=
      mul_le_mul (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ j.isLt))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hl _) (rho_nn _ _))
        (mul_nonneg (pow_nonneg hs.le _) (rho_nn _ _)) (pow_nonneg (zero_le_one.trans h1) _)

theorem near_peak (h : Binary E b) (hk : 0 < rho E k) (hk0 : 0 < k.val) (ht : 0 < t) :
    ∃ i : Grid (Fintype.card I) b t, let y := point (Fintype.card I) b t i; peak (stretch E y) ≤
                                      ratio t ^ Fintype.card I * (y ^ k.val * rho E k) := by
  obtain ⟨s,hl,hu,hs⟩ := supporting h hk hk0
  obtain ⟨i,hl',hu'⟩ := grid_close ht hl hu
  exact ⟨i,hs.nearby ((inv_pos.mpr (pow_pos (budget_pos _ _) _)).trans_le hl)
    (ratio_one _) hl' hu'⟩

theorem trace_nonneg (hE : Positive E) (t : ℕ) (k : Degree I) :
    0 ≤ (compound E k ^ t).trace :=
  sum_nonneg fun _ _ => Matrix.pow_apply_nonneg (compound_nn hE k) _ _ _

theorem grand_nn (hE : Positive E) (t : ℕ) : 0 ≤ grand E t :=
  sum_nonneg fun _ _ => trace_nonneg hE _ _

theorem two_sided (hE : Positive E) (ht : 0 < t) :
    peak E ^ t ≤ 2 ^ Fintype.card I * grand E t ∧
    grand E t ≤ 2 ^ Fintype.card I * peak E ^ t := by
  rw [peak_eq,grand_eq]
  exact uniform hE ht

end
end CompoundTrace
