import Conjectures.TutteGrowth.Seq.Axis
import Conjectures.TutteGrowth.Seq.High

/-!
# The Tutte growth rate of regular graphs with few short cycles

The limits of `T_G(x, y) ^ (1 / n)` for `d ≥ 3`, with their values for `y ≤ 1` and for
`(x - 1) (y - 1) ≤ 2`.
-/

namespace TutteGrowth

open Filter Topology RandomClusterRegular

universe u

variable {x y w r : ℝ} {d k : ℕ}

/-- The growth rate for `0 ≤ y ≤ 1` and `d ≥ 3`. -/
noncomputable def lowRate (d : ℕ) (x : ℝ) : ℝ :=
  if x ≤ d - 1 then (d - 1) * ((d - 1) ^ 2 / ((d - 1) ^ 2 - x)) ^ ((d : ℝ) / 2 - 1)
  else x * (1 + 1 / (x - 1)) ^ ((d : ℝ) / 2 - 1)

theorem exp_lowLog (hd : 3 ≤ d) (hx : 0 ≤ x) : Real.exp (lowLog (d - 1) x) = lowRate d x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have h₁ : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  have h₂ : ((k + 1 : ℕ) : ℝ) / 2 - 1 = ((k : ℝ) - 1) / 2 := by push_cast; ring
  rw [Nat.add_sub_cancel, lowRate, h₁, h₂, lowLog]
  have e₁ : ∀ X Y : ℝ, 0 < X → 0 < Y → Real.exp ((k + 1) / 2 * Real.log X - (k - 1) / 2 * Real.log Y) =
      X * (X / Y) ^ (((k : ℝ) - 1) / 2) := fun X Y hX hY => by
    rw [Real.rpow_def_of_pos (div_pos hX hY), Real.log_div hX.ne' hY.ne']
    conv_rhs => rw [← Real.exp_log hX]
    rw [Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  rcases lt_trichotomy x k with h | rfl | h
  · have h₃ : 0 < (k : ℝ) ^ 2 - x := by nlinarith
    rw [ite_eq_left h, ite_eq_left h.le, e₁ _ _ hk0 (by positivity)]
    congr 2
    field_simp
  · have h₃ : 0 < (k : ℝ) - 1 := by linarith
    rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, e₁ _ _ hk0 h₃]
    congr 2
    have : (k : ℝ) ^ 2 - k ≠ 0 := by nlinarith
    field_simp
  · have h₃ : 0 < x - 1 := by linarith
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_le.2 h), e₁ _ _ (by linarith) h₃]
    congr 2
    field_simp
    ring

namespace RegularSeq

variable (S : RegularSeq.{u} d)

/-- The sequence `T_G(x, y) ^ (1 / n)`. -/
noncomputable def growth (x y : ℝ) (n : ℕ) : ℝ :=
  tuttePoly (S.G n) x y ^ (1 / (Fintype.card (S.V n) : ℝ))

theorem tendsto_growth {L : ℝ} (hT : ∀ n, 0 < tuttePoly (S.G n) x y)
    (h : Tendsto (S.lg x y) atTop (𝓝 L)) : Tendsto (S.growth x y) atTop (𝓝 (Real.exp L)) := by
  refine ((Real.continuous_exp.tendsto _).comp h).congr fun n => ?_
  rw [Function.comp_apply, growth, Real.rpow_def_of_pos (hT n), lg, N]
  congr 1
  ring

theorem Bridgeless.pos (h : S.Bridgeless) (hy : 0 < y) (n : ℕ) : 0 < tuttePoly (S.G n) 0 y := by
  classical
  exact (tp_tuttePoly_dual (S.G n) (h n)).pos hy le_rfl

/-- At the origin the polynomial vanishes. -/
theorem tendsto_growth_origin (hd : 1 ≤ d) : Tendsto (S.growth 0 0) atTop (𝓝 0) := by
  classical
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.eventually_N] with n hn
  have h₁ : (S.G n).edgeFinset.Nonempty := by
    rw [← Finset.card_pos]
    have h₂ := S.card_edges n
    have h₃ : (0 : ℝ) < d / 2 * S.N n := by positivity
    rw [← h₂] at h₃
    exact_mod_cast h₃
  have h₄ : (1 / (Fintype.card (S.V n) : ℝ)) ≠ 0 := (one_div_pos.2 hn).ne'
  rw [growth, tutte_at_origin_eq_zero _ h₁, Real.zero_rpow h₄]

/-- **The value for `0 ≤ y ≤ 1`.** -/
theorem tendsto_growth_low (hd : 3 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hxy : 0 < x ∨ 0 < y) (hS : x = 0 → S.Bridgeless) :
    Tendsto (S.growth x y) atTop (𝓝 (lowRate d x)) := by
  rw [← exp_lowLog hd hx]
  rcases hx.eq_or_lt with rfl | hx
  · have hy : 0 < y := hxy.resolve_left (lt_irrefl _)
    exact S.tendsto_growth ((hS rfl).pos S hy) (S.tendsto_lg_axis_low (hS rfl) hd hy hy1)
  · exact S.tendsto_growth (fun n => S.T_pos n hx hy) (S.tendsto_lg_low hx hd hy hy1)

/-- **The value for `y = 1 + w`, `x > 0` and `(x - 1) w ≤ 2`.** -/
theorem tendsto_growth_high (hd : 3 ≤ d) (hw : 0 < w) (hx : 0 < x) (hq : (x - 1) * w ≤ 2)
    (h : IsRoot w ((x - 1) * w - 1) (d - 1) r) :
    Tendsto (S.growth x (1 + w)) atTop (𝓝 (rate d w ((x - 1) * w - 1) r)) :=
  S.tendsto_tutte hw hx hq hd h

/-- **The value for `y = 1 + w` and `x = 0`.** -/
theorem tendsto_growth_axis (hd : 3 ≤ d) (hw : 0 < w) (hS : S.Bridgeless) :
    Tendsto (S.growth 0 (1 + w)) atTop (𝓝 (rate d w (-1 - w) ((1 / (1 + w)) ^ (d - 1)))) := by
  have h := S.tendsto_growth (hS.pos S (show 0 < 1 + w by linarith)) (S.tendsto_lg_axis_high hS hd hw)
  have hpos : 0 < rate d w (-1 - w) ((1 / (1 + w)) ^ (d - 1)) := by
    obtain ⟨h₀, h₁⟩ := root₀_mem hw (show 1 ≤ d - 1 by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    exact rate_zero_pos hw (by omega) h₀ h₁
  rwa [show root₀ w (d - 1) = (1 / (1 + w)) ^ (d - 1) from rfl, Real.exp_log hpos] at h

end RegularSeq

/-- **The Tutte growth rate for `d ≥ 3`.**  The limit exists and depends only on `d`, `x` and `y`. -/
theorem growth_of_three (hd : 3 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t : ℝ, ∀ S : RegularSeq.{u} d, (x = 0 → 0 < y → S.Bridgeless) →
      Tendsto (S.growth x y) atTop (𝓝 t) := by
  by_cases h0 : 0 < x ∨ 0 < y
  · rcases le_or_gt y 1 with hy1 | hy1
    · refine ⟨_, fun S hS => S.tendsto_growth_low hd hx hy hy1 h0 fun hx0 => hS hx0 ?_⟩
      exact h0.resolve_left (hx0 ▸ lt_irrefl _)
    · obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ y = 1 + w := ⟨y - 1, by linarith, by ring⟩
      rcases hx.eq_or_lt with rfl | hx
      · exact ⟨_, fun S hS => S.tendsto_growth_axis hd hw (hS rfl (by linarith))⟩
      rcases le_total ((x - 1) * w) 2 with hq | hq
      · obtain ⟨r, hr⟩ := exists_isRoot hw (lt_cx hw hx) (show 1 ≤ d - 1 by omega)
        exact ⟨_, fun S _ => S.tendsto_growth_high hd hw hx hq hr⟩
      · obtain ⟨L, hL⟩ := RegularSeq.exists_lg_high.{u} hd hw hq
        exact ⟨_, fun S _ => S.tendsto_growth (fun n => S.T_pos n hx hy) (hL S)⟩
  · push Not at h0
    obtain rfl := le_antisymm h0.1 hx
    obtain rfl := le_antisymm h0.2 hy
    exact ⟨0, fun S _ => S.tendsto_growth_origin (by omega)⟩

end TutteGrowth
