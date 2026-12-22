import Conjectures.CliqueFreePackingSharpScales

/-! A finite substitute for the stopped Pareto distribution. Space the
positive multipliers dyadically starting at 2L. Each level retains an
α/4 fraction of the remaining size-biased mass. The larger power B
ensures that the mass at the last level is at most r^(-100). -/

namespace CliqueFreePacking.Sharp
open Real Filter
noncomputable section

def levels (α r : ℝ) := ⌈(400/α)*log r⌉₊

structure Cutoff (α L U ε : ℝ) (m : ℕ) : Prop where
  alpha : 0 < α
  small : α < 1/10
  low : 1 ≤ L
  reciprocal : 1/L ≤ α
  high : 2^(m+1)*L ≤ U
  atom : (1-α/4)^m ≤ ε

theorem cutoff {α r : ℝ} {B : ℕ} (ha : 0 < α) (hs : α < 1/10)
    (hb : 9+400/α ≤ (B:ℝ)) (hr : 2 ≤ log r) (hp : 1 ≤ r) (hl : 1/α ≤ r) :
    Cutoff α (r^8) (r^B) (r^100)⁻¹ (levels α r) := by
  have h0 := zero_lt_one.trans_le hp
  have hv : 0 < log r := by linarith
  let m := levels α r
  have hm : (400/α)*log r ≤ m := Nat.le_ceil _
  have hu : (m:ℝ) < (400/α)*log r+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨ha,hs,one_le_pow₀ hp,?_,?_,?_⟩
  · have ht := hl.trans (le_self_pow₀ hp (by decide : (8:ℕ) ≠ 0))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ ha).mp ht
  · change (2:ℝ)^(m+1)*r^8 ≤ r^B
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_pow,log_pow,log_pow]
    push_cast
    have h2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have ht := mul_le_mul_of_nonneg_right hb hv.le
    linarith only [hu,hr,ht,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m:ℝ)+1)]
  change (1-α/4)^m ≤ (r^100)⁻¹
  have hu' : 1-α/4 ≤ exp (-(α/4)) := by linarith only [add_one_le_exp (-(α/4))]
  apply (pow_le_pow_left₀ (by linarith) hu' m).trans
  rw [← exp_nat_mul,← exp_log (by positivity : 0 < r^100),← exp_neg,log_pow,exp_le_exp]
  have hcalc := mul_le_mul_of_nonneg_right hm (show 0 ≤ α/4 by positivity)
  have he : 400/α*log r*(α/4) = 100*log r := by field_simp; ring
  push_cast
  linarith only [hcalc,he]

theorem group_scales (C α : ℝ) (B : ℕ) (ha : 0 < α) (hs : α < 1/10)
    (hb : 9+400/α ≤ (B:ℝ)) :
    ∀ᶠ r : ℝ in atTop, Cutoff α (r^8) (r^B) (r^100)⁻¹ (levels α r) ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ C*r → GroupScale r R := by
  filter_upwards [group_scale C,tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/α)] with r h hr hp hl
  exact ⟨cutoff ha hs hb hr hp hl,h⟩

end
end CliqueFreePacking.Sharp
