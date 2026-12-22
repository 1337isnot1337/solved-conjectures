import Conjectures.PCFSlots

/-! The same schedule control holds for every prefix and suffix
by adding the errors for the corresponding slots. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} {R n : ℕ} [NeZero R] {f : V → Option C} {σ : V → Fin R}
  {S : Finset V} {δ : ℝ}

theorem Scheduled.past (h : Scheduled f σ S n δ) (i : ℕ) (hi : i ≤ R) :
    |((PCF.past f σ i S).card:ℝ) - (i:ℝ)/R*(holes f S).card| ≤ δ*n := by
  have hR : 0 < (R:ℝ) := by exact_mod_cast (NeZero.pos R)
  have hn : 0 ≤ δ*n/(R:ℝ) := le_trans (abs_nonneg _) (h 0 (NeZero.pos R))
  have ht : (i:ℝ) ≤ R := by exact_mod_cast hi
  have he : ((PCF.past f σ i S).card:ℝ) - (i:ℝ)/R*(holes f S).card =
      ∑ j ∈ range i, (((slot f σ j S).card:ℝ) - (holes f S).card/(R:ℝ)) := by
    rw [past_sum,Nat.cast_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ∑ j ∈ range i, |((slot f σ j S).card:ℝ) - (holes f S).card/(R:ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range i, δ*n/(R:ℝ) :=
      sum_le_sum fun j hj => h j ((mem_range.mp hj).trans_le hi)
    _ = (i:ℝ) * (δ*n/R) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (R:ℝ) * (δ*n/R) := mul_le_mul_of_nonneg_right ht hn
    _ = _ := by field_simp

theorem Scheduled.left (h : Scheduled f σ S n δ) (i : ℕ) (hi : i ≤ R) :
    |((PCF.left f σ i S).card:ℝ) - (1 - (i:ℝ)/R)*(holes f S).card| ≤ δ*n := by
  have eq : ((PCF.past f σ i S).card:ℝ) + (PCF.left f σ i S).card = (holes f S).card :=
    by exact_mod_cast past_left f σ i S
  rw [show ((PCF.left f σ i S).card:ℝ) - (1 - (i:ℝ)/R)*(holes f S).card =
    -(((PCF.past f σ i S).card:ℝ) - (i:ℝ)/R*(holes f S).card) by linarith only [eq],
    abs_neg]
  exact h.past i hi

theorem Scheduled.left_upper (h : Scheduled f σ S n δ) (hs : S.card ≤ n)
    (i : ℕ) (hi : i ≤ R) :
    ((PCF.left f σ i S).card:ℝ) ≤ (1 - (i:ℝ)/R + δ)*n := by
  have ht : (i:ℝ) ≤ R := by exact_mod_cast hi
  have hn : (1:ℝ) - i/(R:ℝ) ≥ 0 := sub_nonneg.mpr
    (div_le_one_of_le₀ ht (by positivity))
  have hc : ((holes f S).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_card (filter_subset _ S)).trans hs
  linarith only [(abs_le.mp (h.left i hi)).2,mul_le_mul_of_nonneg_left hc hn]

end
end PCF
