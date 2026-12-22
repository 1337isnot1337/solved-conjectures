import Conjectures.CliqueFreePackingSharpTiming
import Conjectures.CliqueFreePackingSharpCutoff

/-! A fixed slack in the leading constant. All auxiliary choices
precede the choice of the degree bound. -/

namespace CliqueFreePacking.Sharp
open Real Filter Asymptotics
noncomputable section

structure Constants (C η α : ℝ) (B : ℕ) : Prop where
  main : 1 < C
  pos : 0 < η
  small : η ≤ 1/30
  gap : (1+η)^2 ≤ (1-5*η)*C*(1-η)
  alpha : 0 < α
  fee : α ≤ η^4/100000
  depth : 9+400/α ≤ (B:ℝ)

variable {C η α : ℝ} {B : ℕ}

theorem select_constants (hC : 1 < C) : ∃ η α : ℝ, ∃ B : ℕ, Constants C η α B := by
  let η := min (1/30) ((C-1)/(12*C))
  have hp : 0 < C := by linarith
  have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hC) (by positivity))
  have hs : η ≤ 1/30 := min_le_left _ _
  have hb : η*(12*C) ≤ C-1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let α := η^4/100000
  refine ⟨η,α,⌈9+400/α⌉₊,hC,hη,hs,?_,by unfold α;positivity,le_rfl,Nat.le_ceil _⟩
  have h1 : η ≤ η*C := le_mul_of_one_le_right hη.le hC.le
  nlinarith only [hb,h1,hη,mul_le_mul_of_nonneg_left hs hη.le,
    mul_nonneg (sq_nonneg η) hp.le]

namespace Constants
variable (c : Constants C η α B)
include c

theorem positive : 0 < C := zero_lt_one.trans c.main
theorem rem : 0 < 1-η := by linarith only [c.small]
theorem tiny : α < 1/10 := by
  have h : η^4 ≤ 1 := pow_le_one₀ c.pos.le (by linarith only [c.small])
  linarith only [h,c.fee]

theorem exponent : 9 ≤ B := by
  have hi : (9:ℝ) ≤ B := (le_add_of_nonneg_right
    (div_nonneg (by norm_num : (0:ℝ) ≤ 400) c.alpha.le)).trans c.depth
  exact_mod_cast hi

theorem load {R₀ r : ℝ} (hr : 0 < r) (hu : C*R₀ ≤ r) :
    (1+η)/(1-η)*((1+η)*R₀) ≤ (1-5*η)*r := by
  have hb : (1+η)^2 ≤ (1-5*η)*C*(1-η) := c.gap
  have hC := c.positive
  have hη := c.pos
  have ht := c.rem
  have hm := mul_le_mul_of_nonneg_right hb hr.le
  have ha := mul_le_mul_of_nonneg_left hu (sq_nonneg (1+η))
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  apply le_of_mul_le_mul_left _ hC
  linarith only [hm,ha]

theorem load_le {R₀ r : ℝ} (hr : 0 < r) (h0 : 0 ≤ R₀) (hu : C*R₀ ≤ r) :
    (1+η)*R₀ ≤ r := by
  have h := c.pos
  have h1 : 1 ≤ (1+η)/(1-η) := (le_div_iff₀ c.rem).mpr (by linarith)
  exact (le_mul_of_one_le_left (by positivity) h1).trans
    ((c.load hr hu).trans (mul_le_of_le_one_left hr.le (by linarith)))

theorem asymptotic :
    ∀ᶠ r : ℝ in atTop, Cutoff α (r^8) (r^B) (r^100)⁻¹ (levels α r) ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ r → GroupScale r R := by
  simpa only [one_mul] using group_scales 1 α B c.alpha c.tiny c.depth

end Constants
end
end CliqueFreePacking.Sharp
