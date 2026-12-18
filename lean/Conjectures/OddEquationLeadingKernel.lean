import Conjectures.OddEquationKernel
import Conjectures.OddEquationLead

/-! The leading coefficient is a truncated power. -/
namespace OddEquation
open Finset
noncomputable section

variable {M : ℤ} {d : ℕ}

def cutPow (d : ℕ) (x : ℝ) : ℝ := (max 0 x)^d

theorem positive_kernel (hM : 0 < M) (hd : 0 < d) {s : ℤ} (hs : M ∣ s) :
    kernel M d s = (denom M d)⁻¹ *
      ∏ i ∈ range d, max 0 (-(s:ℝ) + ((i:ℝ)+1)*M) := by
  by_cases h : s ≤ 0
  · rw [kernel,ite_eq_left ⟨hs,h⟩,div_eq_inv_mul]
    congr 1
    refine prod_congr rfl fun i _ => (max_eq_right ?_).symm
    exact add_nonneg (neg_nonneg.mpr (by exact_mod_cast h)) (by positivity)
  · rw [kernel,ite_eq_right (fun e => h e.2)]
    have he : (M:ℝ) ≤ s := by exact_mod_cast (Int.le_of_dvd (by omega) hs)
    symm
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_range.mpr hd) ?_)
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact max_eq_left (by linarith)

theorem shift_lead {f : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, |f n - a*n| ≤ C) (b : ℝ) :
    Lead 1 (fun n => max 0 (-f n+b)) (max 0 (-a)) := by
  refine Lead.linear (C:=C+|b|) (by positivity) fun n => ?_
  have h := abs_le.mp (hf n)
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg n), zero_mul]
  have hl := neg_le_abs b
  have hu := le_abs_self b
  rw [neg_mul]
  apply abs_le.mpr
  constructor
  · rcases le_total 0 (-(a*(n:ℝ))) with hp|hp
    · rw [max_eq_right hp]
      linarith [le_max_right (0:ℝ) (-f n+b)]
    · rw [max_eq_left hp]
      linarith [le_max_left (0:ℝ) (-f n+b)]
  · apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [le_max_left (0:ℝ) (-(a*(n:ℝ)))]
    · linarith [le_max_right (0:ℝ) (-(a*(n:ℝ)))]

theorem kernel_lead (hM : 0 < M) (hd : 0 < d) {f : ℕ → ℤ} {a C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, |(f n:ℝ) - a*n| ≤ C) {Q : Prop} [Decidable Q] (hq : ∀ n, M ∣ f n ↔ Q) :
    Lead d (fun n => kernel M d (f n)) (if Q then (denom M d)⁻¹ * cutPow d (-a) else 0) := by
  by_cases h : Q
  · simp only [ite_eq_left h,positive_kernel hM hd ((hq _).mpr h)]
    have ht := (Lead.prod (range d)
      (f:=fun i n => max 0 (-(f n:ℝ)+((i:ℝ)+1)*M)) (a:=fun _ => max 0 (-a))
        (fun i => shift_lead (f:=fun n => f n) hC hf _)).smul (denom M d)⁻¹
    simpa only [prod_const,card_range,cutPow] using ht
  · have he (n : ℕ) : kernel M d (f n) = 0 := by
      rw [kernel,ite_eq_right (fun e => h ((hq n).mp e.1))]
    simp only [he, ite_eq_right h]
    exact Lead.zero _

end
end OddEquation
