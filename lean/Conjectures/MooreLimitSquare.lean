import Conjectures.MooreLimitCount

/-! The distance from the uniform vector decays with the reciprocal
degree of the factor and the relative error in the logarithmic estimates. -/

namespace MooreGap.Limit
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {S : Finset ℝ} {bin : ℝ → Fin k} {L ε : ℝ}

theorem Clustered.variance (h : Clustered S bin L ε) (valid : Factor.Valid S) :
    ∑ i, ((k:ℝ) * count S bin i - S.card)^2 ≤
      k * ε * (S.card:ℝ)^2 + (k:ℝ)^2 * S.card := by
  have eq (i) : ((k:ℝ) * count S bin i - S.card)^2 =
      (k:ℝ)^2 * count S bin i^2 - (2*k*S.card)*count S bin i + (S.card:ℝ)^2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,total,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (h.budget valid) (Nat.cast_nonneg k)]

theorem Clustered.distance (h : Clustered S bin L ε) (valid : Factor.Valid S) (i : Fin k) :
    ((k:ℝ) * (count S bin i / S.card) - 1)^2 ≤ k*ε + (k:ℝ)^2 / S.card := by
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr valid.nonempty)
  have b : ((k:ℝ) * count S bin i - S.card)^2 ≤
      k * ε * (S.card:ℝ)^2 + (k:ℝ)^2 * S.card :=
    (single_le_sum (s:=univ) (f:=fun j => ((k:ℝ) * count S bin j - S.card)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.variance valid)
  field_simp
  nlinarith only [b]

end
end MooreGap.Limit
