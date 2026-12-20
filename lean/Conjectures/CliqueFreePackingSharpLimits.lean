import Conjectures.CliqueFreePackingSharpFeasible
import Conjectures.CliqueFreePackingSharpAbsorb

/-! The conflict, proposal and local lemma thresholds at the
sharp parameters, including the rounded neighborhood degree. -/

namespace CliqueFreePacking.Sharp
open Real Finset Sampling Drift Iteration
noncomputable section

def fan (d : ℝ) := ⌈1+d^3⌉₊

namespace Level
variable {C η α d r X U μ θ : ℝ} {B k T : ℕ} (s : Level C η α B d r X U μ θ k)
include s

theorem mean (c : Clock X r θ T) :
    MeanScale (design d r X η α θ k) U r μ (r^100)⁻¹ :=
  ⟨s.scale,s.log_pos,s.multiplier,s.counter_cap c,s.load_upper,rfl,rfl,rfl,rfl,rfl⟩

theorem small_cell : 5*μ ≤ θ := by
  have hm : PowerBound U (-6000) μ := ⟨s.base,s.scale.weight.le,s.cap_le⟩
  have hv : PowerBound U 1 5 := .constant s.base (by norm_num) (by norm_num)
  exact (hv.mul hm).lower s.step.ge (by decide)

theorem small_load : 5*θ*((1+η)*(d/k)) ≤ η/10 := by
  have hx : X ≤ U := by
    have h : 1 ≤ X := by linarith only [s.size]
    exact (show X ≤ X^(64:ℤ) by
      simpa only [zpow_one] using zpow_le_zpow_right₀ h (by decide : (1:ℤ) ≤ 64)).trans
        (s.root_pow.le.trans s.multiplier)
  have hη : U^(-1:ℤ) ≤ η := by
    rw [zpow_neg_one,← one_div]
    apply le_trans (one_div_le_one_div_of_le s.positive hx)
    rw [one_div,← zpow_neg_one]
    exact s.reciprocal
  have h : PowerBound U 1 ((1+η)*(d/k)) :=
    ⟨s.base,s.load_positive.le,by rw [zpow_one];exact s.scale.load_le⟩
  have hv : PowerBound U 1 5 := .constant s.base (by norm_num) (by norm_num)
  exact ((hv.mul s.scale.theta).mul h).lower (lower_div s.base hη
    (.constant s.base (by norm_num) (by norm_num)) (by norm_num)) (by decide)

theorem board_error :
    4*((fan d:ℝ)^6+1)*boardMiss k U μ (θ/r^12) ≤ 1 := by
  have hd := s.degree
  have h : PowerBound d 1 d := ⟨s.high,hd.le,by rw [zpow_one]⟩
  have u : PowerBound d 1 1 := .constant s.high (by norm_num) (by norm_num)
  have le := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1+d^3)).le
  have b : PowerBound d 5 (fan d) :=
    ⟨s.high,Nat.cast_nonneg _,le.trans (((u.add (h.pow 3)).add u).raise (by decide)).le⟩
  exact s.rarity.rare s.scale (by positivity)
    ((b.pow 6).lower (zpow_natCast d 100).le (by decide))

theorem cardinal {I V : Type} [Fintype I] [Fintype V] {G : SimpleGraph V}
    {D : I → Board k V} (parts : ∀ v, ∃! b, v ∈ (D b).part) (degree : Degree G d) (b : I) :
    (closed G D b).card ≤ fan d := by
  have hd : 1 ≤ d := by linarith only [s.high]
  have hk := s.order_le.trans (le_self_pow₀ hd (by decide : (2:ℕ) ≠ 0))
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (closed_card parts degree b).trans (le_trans ?_ (Nat.le_ceil _))
  rw [pow_succ]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hk s.degree.le) _

end Level
end
end CliqueFreePacking.Sharp
