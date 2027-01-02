import Conjectures.ErdosBarrierHeights.Tail
import Conjectures.ErdosBarrierHeights.Defs

/-!
# The upper bound for the divisor height

Summing the one-point tail over all shifts gives inequality (4) of the divisor proof. The powers
of `L` cancel at the scale `T = e^{κ L} L^{-β}`.
-/

namespace ErdosBarrierHeights

open Finset Filter
open scoped Topology Classical

variable {b C : ℝ} {f : ℕ → ℝ}

/-- The scale `T = (log X) ^ κ (log log X) ^ (-β)`, as a function of `L = log log X`. -/
noncomputable def divisorScale (b L : ℝ) : ℝ := Real.exp (kappa b * L) * L ^ (-betaExp b)

theorem divisorScale_pos {b L : ℝ} (hL : 0 < L) : 0 < divisorScale b L := by
  unfold divisorScale; positivity

theorem divisorScale_rpow {b L : ℝ} (hb : 1 < b) (hL : 0 < L) :
    divisorScale b L ^ (1 - tailExp b) = Real.exp (-((alphaRoot b - 1) * L)) * √L := by
  have hr := one_lt_tailExp hb
  have h0 : tailExp b - 1 ≠ 0 := by linarith
  unfold divisorScale
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← Real.rpow_mul hL.le,
    Real.sqrt_eq_rpow, alpha_sub_one hb]
  congr 2
  · ring
  · unfold betaExp; field_simp; ring

theorem sum_shift_rpow_le {r y : ℝ} (hr : 1 < r) (hy : 0 < y) (N : ℕ) :
    ∑ h ∈ Icc 1 N, (y + h) ^ (-r) ≤ y ^ (1 - r) / (r - 1) := by
  have hr1 : 0 < r - 1 := by linarith
  rw [le_div_iff₀ hr1]
  have h : (∑ h ∈ Icc 1 N, (y + h) ^ (-r)) * (r - 1) ≤ y ^ (1 - r) - (y + N) ^ (1 - r) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega), add_mul]
      have h1 := Erdos301Density.rpow_step hr (show 0 < y + N by positivity)
      push_cast
      rw [← add_assoc]
      linarith
  have : 0 ≤ (y + N) ^ (1 - r) := by positivity
  linarith

/-- **Inequality (4).** The proportion of `n` with `H_f(n) ≥ A T` is at most a constant multiple
of `A ^ (1 - r)`, uniformly for `A ≥ 1`. -/
theorem divisor_upper_rate (hb : 1 < b) (hf : DivisorLike b C f) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (((Icc 2 X).filter fun n =>
      A * divisorScale b (Real.log (Real.log X)) ≤ barrierHeight f n).card : ℝ) ≤
        K * A ^ (1 - tailExp b) * ((X : ℝ) - 1) := by
  obtain ⟨K, hK, htail⟩ := divisor_tail hb hf
  have hr := one_lt_tailExp hb
  have hα : 1 < alphaRoot b := hb.trans (alphaRoot_spec hb).1
  set r := tailExp b with hrd
  have hr1 : 0 < r - 1 := by linarith
  refine ⟨2 * (K / (r - 1)), by positivity, ?_⟩
  filter_upwards [htail, eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0]
    with X hX hX2 hL A hA1
  simp only [Function.comp] at hL
  set L := Real.log (Real.log X)
  have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hT := divisorScale_pos (b := b) hL
  set T := divisorScale b L with hTd
  have hy : 0 < A * T := by positivity
  have hsub : (Icc 2 X).filter (fun n => A * T ≤ barrierHeight f n) ⊆
      (Icc 1 X).biUnion fun h => (Icc 2 X).filter fun n => h < n ∧ A * T + h ≤ f (n - h) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_biUnion] at hn ⊢
    obtain ⟨h1, h2, h3⟩ := barrierLoc_spec f hn.1.1
    exact ⟨barrierLoc f n, ⟨h1, by omega⟩, hn.1, h2, by linarith⟩
  have h1 : (((Icc 2 X).filter fun n => A * T ≤ barrierHeight f n).card : ℝ) ≤
      ∑ h ∈ Icc 1 X, (((Icc 1 X).filter fun m => A * T + h ≤ f m).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun h _ => shift_card_le 2 X h fun m => A * T + h ≤ f m))
  refine h1.trans ?_
  calc _ ≤ ∑ h ∈ Icc 1 X, K * (X * Real.exp ((alphaRoot b - 1) * L) / √L) *
        (A * T + h) ^ (-r) := by
        refine sum_le_sum fun h hh => ?_
        have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (mem_Icc.1 hh).1
        refine (hX (A * T + h) (by linarith)).trans (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity)]; field_simp
    _ ≤ K * (X * Real.exp ((alphaRoot b - 1) * L) / √L) * ((A * T) ^ (1 - r) / (r - 1)) := by
        rw [← mul_sum]
        have := sum_shift_rpow_le hr hy X
        gcongr
    _ = K / (r - 1) * A ^ (1 - r) * X := by
        rw [Real.mul_rpow (by linarith) hT.le, hTd, divisorScale_rpow hb hL, Real.exp_neg]
        have : 0 < √L := Real.sqrt_pos.2 hL
        field_simp
    _ ≤ K / (r - 1) * A ^ (1 - r) * (2 * ((X : ℝ) - 1)) := by gcongr; linarith
    _ = _ := by ring

/-- The upper half of (2): with probability at least `1 - ε` the height is at most a constant
multiple of `T`. -/
theorem divisor_upper (hb : 1 < b) (hf : DivisorLike b C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, (((Icc 2 X).filter fun n =>
      A * divisorScale b (Real.log (Real.log X)) < barrierHeight f n).card : ℝ) ≤
        ε * ((X : ℝ) - 1) := by
  obtain ⟨K, hK, h⟩ := divisor_upper_rate hb hf
  have hr1 : 0 < tailExp b - 1 := by linarith [one_lt_tailExp hb]
  have hlim : Tendsto (fun A : ℝ => K * A ^ (1 - tailExp b)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hr1).const_mul K
    rw [mul_zero] at h
    exact h.congr fun A => by rw [neg_sub]
  obtain ⟨A, hA1, hA⟩ := ((eventually_ge_atTop 1).and (hlim.eventually_le_const hε)).exists
  refine ⟨A, by linarith, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with X hX hX1
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  refine le_trans ?_ ((hX A hA1).trans (mul_le_mul_of_nonneg_right hA (by linarith)))
  exact Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun n _ hn => hn.le))

end ErdosBarrierHeights
