import Conjectures.Asides.Xkcd2529Lowest

/-! # From sub-ballisticity to a sub-square-root correction

We use the reflection encoding of Hammersley and Welsh. An unfolded bridge
whose height is linear is exponentially unlikely. A shorter one needs only
a set of spans of small total weight.
-/

namespace MarbleWalk
open Filter Topology Finset
noncomputable section

namespace Bridges

private theorem half_product {a C : ℝ} (ha : 0 < a)
    (H : ∀ n : ℕ, volume n Half ≤ Real.exp (n * Real.log μ + a*Real.sqrt n + C))
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n) :
    volume (n-m+1) Half * volume (m+1) Half ≤
      Real.exp (((n:ℝ)+2)*Real.log μ + 4*a*Real.sqrt n + 2*C) := by
  have bound (i : ℕ) (hi : i ≤ n) : Real.sqrt (↑(i+1:ℕ):ℝ) ≤ 2*Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast (show i+1 ≤ 2^2*n by omega)
  apply (mul_le_mul (H _) (H _) (volume_nonneg _ _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have e := mul_le_mul_of_nonneg_left (bound m hm) ha.le
  have e' := mul_le_mul_of_nonneg_left (bound _ (Nat.sub_le n m)) ha.le
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hm] at e e' ⊢
  linarith

theorem walk_bound (sb : SubBallistic) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      logCount n - n*Real.log μ ≤ 4*a*Real.sqrt n + 2*Real.log (Real.sqrt n) + C := by
  obtain ⟨C,H⟩ := half_bound sb ha
  refine ⟨Real.log 2 + 2*Real.log μ + 2*C,?_⟩
  intro n hn
  have h := (split_lowest n).trans (sum_le_card_nsmul _ _ _ fun m hm =>
    half_product ha H hn (Nat.le_of_lt_succ (mem_range.mp hm)))
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  have he : ((n:ℝ)+1) ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  have h₁ := Real.log_le_log (count_pos n) (h.trans
    (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by norm_num) (by positivity)] at h₁
  unfold logCount
  rw [Real.log_sqrt (Nat.cast_nonneg _)]
  linarith

end Bridges

theorem SubBallistic.walkExcess (sb : SubBallistic) : WalkExcess := by
  intro δ hd
  obtain ⟨C,H⟩ := Bridges.walk_bound sb (show 0 < δ/8 by positivity)
  have h₁ : Tendsto (fun n : ℕ => Real.log (Real.sqrt n) / Real.sqrt n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp sqrt_top
  have h₂ : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_top
  filter_upwards [h₁.eventually_lt_const (show 0 < δ/8 by positivity),
    h₂.eventually_lt_const (show 0 < δ/4 by positivity),eventually_ge_atTop 1]
    with n h h' hn
  have hpos : 0 < Real.sqrt n := by positivity
  rw [div_lt_iff₀ hpos] at h h'
  apply (H n hn).trans
  linarith

end
end MarbleWalk
