import HookWindowKernel

/-!
# Five divisors suffice for the weighted convolution

Keep the terms where at least one divisor is the full index and
the other has complementary divisor at most five. Subtract the
double count when both divisors are the full indices.
-/

namespace HookAudit.Forms.Window
open Finset

variable {i p d : ℕ}

theorem five_square (p d i : ℕ) :
    let r := slice p d 1
    conv r r i + 2*conv (slice p d 2) r i + 2*conv (slice p d 3) r i +
      2*conv (slice p d 4) r i + 2*conv (slice p d 5) r i ≤ conv (rich p d) (rich p d) i := by
  intro r
  have list : Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  have expand : firstFive p d = r + (slice p d 2 + (slice p d 3 + (slice p d 4 + slice p d 5))) := by
    ext j
    simp [firstFive,list,r]
  have le : r ≤ rich p d := by
    refine le_trans ?_ (five_le p d)
    rw [expand]
    apply le_add_of_nonneg_right
    exact add_nonneg (slice_nonneg _ _ _) (add_nonneg (slice_nonneg _ _ _)
      (add_nonneg (slice_nonneg _ _ _) (slice_nonneg _ _ _)))
  have a := conv_mono (sub_nonneg.mpr le) le i
  have b := conv_mono (slice_nonneg p d 1) (five_le p d) i
  change conv r (firstFive p d) i ≤ conv r (rich p d) i at b
  rw [conv_sub,conv_sub,conv_comm r (rich p d)] at a
  rw [conv_comm r (firstFive p d),expand,conv_add,conv_add,conv_add,conv_add,
    conv_comm r (rich p d)] at b
  simp only [Pi.add_apply,Pi.sub_apply] at a b
  omega

private theorem five_arithmetic {x y z s t v a b c : ℤ}
    (lo : 71 ≤ a) (more : a ≤ b) (fee : c = 0 ∨ c = b^2 ∧ 142 ≤ a)
    (base : 4*a*b^2 ≤ 6*v)
    (e₁ : v ≤ x + b^2+8*b+2*c)
    (e₂ : v ≤ 4*y + 2*(b^2+12*b+2*c))
    (e₃ : v ≤ 9*z + 3*(b^2+16*b+2*c))
    (e₄ : v ≤ 16*s + 4*(b^2+20*b+2*c))
    (e₅ : v ≤ 25*t + 5*(b^2+24*b+2*c)) :
    6*a*b^2 ≤ 5*(x + 2*y + 2*z + 2*s + 2*t) := by
  rcases fee with rfl|⟨rfl,cap⟩
  · linarith only [base,e₁,e₂,e₃,e₄,e₅,mul_le_mul_of_nonneg_right lo (sq_nonneg b),
      mul_le_mul_of_nonneg_right (lo.trans more) (show 0 ≤ b by omega),show 0 ≤ b by omega]
  linarith only [base,e₁,e₂,e₃,e₄,e₅,mul_le_mul_of_nonneg_right cap (sq_nonneg b),
    mul_le_mul_of_nonneg_right (cap.trans more) (show 0 ≤ b by omega),show 0 ≤ b by omega]

theorem rich_square (big : 71 ≤ p) (side : d = 0 ∨ 142 ≤ p) (lt : p < i) :
    6*(p:ℤ)*i^2 ≤ 5*conv (rich p d) (rich p d) i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (five_square p d i) (show (0:ℤ) ≤ 5 by decide))
  have fee : debit i d = 0 ∨ debit i d = (i:ℤ)^2 ∧ 142 ≤ (p:ℤ) := by
    unfold debit
    split <;> omega
  refine five_arithmetic (by omega) (by omega) fee (total_bound lt) ?_ ?_ ?_ ?_ ?_
  · have a := slice_lower p i d (h := 1) (by decide)
    push_cast at a
    linarith only [a]
  · have a := slice_lower p i d (h := 2) (by decide)
    push_cast at a
    linarith only [a]
  · have a := slice_lower p i d (h := 3) (by decide)
    push_cast at a
    linarith only [a]
  · have a := slice_lower p i d (h := 4) (by decide)
    push_cast at a
    linarith only [a]
  · have a := slice_lower p i d (h := 5) (by decide)
    push_cast at a
    linarith only [a]

end HookAudit.Forms.Window
