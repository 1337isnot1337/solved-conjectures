import Conjectures.MooreEvenRank

/-! At girths eight and twelve, a positive gap is eventually larger
than the logarithmic threshold. The same holds for bipartite defect. -/

namespace MooreGap.Even
open Filter EvenWalk Real
noncomputable section

theorem eight_twelve {m : ℕ} (hm : m = 3 ∨ m = 5) : NoSmall m := by
  filter_upwards [eventually_ge_atTop 4,upper hm,
    (tendsto_log_atTop.comp growth).eventually_ge_atTop 256,
    growth.eventually Kernel.principal_small,
    growth.eventually (Kernel.error_small (by norm_num : (0:ℝ) < 1/100) (by norm_num : (0:ℝ) ≤ 2))]
    with d hd up large pcost err
  intro V ft dec ne G adj c σ hs h size allow near
  let a := Joint.gap V d m
  let z := (d:ℝ) - 1
  have one : 1 ≤ d := by omega
  have hz : 1 < z := by unfold z; linarith [show (4:ℝ) ≤ d by exact_mod_cast hd]
  have lp := log_pos hz
  have neq : Fintype.card V ≠ 2*T d m := allow.resolve_left (by omega)
  have ha : 0 < a := by
    apply half_pos
    exact abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast neq))
  have cap : a ≤ (log z)^(1/8:ℝ)/8 := by
    unfold a Joint.gap z
    unfold logBound at near
    linarith
  have cap' : a ≤ (log z)^(1/8:ℝ) := by linarith
  have herm := Joint.hermitian one h
  have int := Joint.integral one hs h
  have a1 : 1 ≤ a := Kernel.at_least_one herm int h.nonneg h.error ha
  have rank := Kernel.rank_lower herm int h.nonneg h.error ha
  have n : z^3 ≤ (Fintype.card V:ℝ) := by
    apply le_trans (pow_le_pow_right₀ hz.le (show 3 ≤ m by omega))
    have cast : z = ((d-1:ℕ):ℝ) := by rw [Nat.cast_sub one,Nat.cast_one]
    rw [cast]
    exact_mod_cast (by omega : (d-1)^m ≤ Fintype.card V)
  have cost := rank_cost hz.le ha pcost cap' n rank
  obtain ⟨U⟩ := Joint.graph one hs h (small_gap hd (by omega) near)
  obtain ⟨L,lo,hi⟩ := Kernel.length_exists (z:=z) large a1 (by linarith)
  have small : a*(2/z)*(1+2^L) ≤ 1/100 := by
    have zp : 0 < z := zero_lt_one.trans hz
    refine le_trans ?_ (err L hi)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [cap']) (by positivity)) (by positivity)
  exact conflict lp cost (up hs h U L a1 cap') (Test.lower hm (by omega) hs h U a1 lo small)

end
end MooreGap.Even
