import Conjectures.CostelloCrossing
import Conjectures.CostelloMoment

namespace Costello
open Finset
noncomputable section

variable {q p : ℕ} [NeZero q] [NeZero p] {s : Finset (ZMod q)} (F : s → ZMod p)
  {δ c ε : ℝ}

def leakage (D : ℕ) (y : ZMod p) :=
  avg fun x => kernel F x y * |mask D x-mask D y|

theorem leakage_nonneg (D : ℕ) (y : ZMod p) : 0 ≤ leakage F D y :=
  avg_nonneg fun _ => mul_nonneg (kernel_nonneg _ _ _) (abs_nonneg _)

theorem mismatch {I : Type} {a : I → ℤ} (D : ℕ)
    (hs : s.Nonempty) (hF : Preserves a s F) (he : 1-ε ≤ corr s 1)
    (hd : 0 < δ) (hc : 0 < c) (ha : Apart δ c) :
    avg (leakage F D) ≤ 6*δ + 3/(q:ℝ) + c⁻¹*(2*ε) := by
  unfold leakage
  rw [avg_comm]
  have hu (x : ZMod q) : avg (fun y => kernel F x y * |mask D x-mask D y|) ≤
      band D δ x + c⁻¹ * avg (fun y => kernel F x y * ‖chi 1 x - chi 1 y‖^2) := by
    apply le_trans (avg_mono fun y =>
      mul_le_mul_of_nonneg_left (crossing D hd hc ha x y) (kernel_nonneg F x y))
    simp only [mul_add,mul_comm (kernel F x _) (band D δ x),mul_left_comm (kernel F x _) c⁻¹,
      avg_add,avg_mul,kernel_out F hs hF.injective,mul_one]
    exact le_rfl
  apply (avg_mono hu).trans
  rw [avg_add,avg_mul,distance_mean F hs hF]
  exact add_le_add (band_avg D hd)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem leak_bounds (D : ℕ) (hs : s.Nonempty) (y : ZMod p) :
    |transport F (mask D) y - mask D y| ≤ leakage F D y := by
  have he : mask D y = avg (fun x => mask D y * kernel F x y) := by
    rw [avg_mul,kernel_in F hs,mul_one]
  rw [transport,he,← avg_sub]
  unfold leakage avg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [← sub_mul,abs_mul,abs_of_nonneg (kernel_nonneg _ _ _),mul_comm]

end
end Costello
