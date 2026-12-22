import Conjectures.TutteGrowth.Seq.Cycles
import Conjectures.TutteGrowth.Seq.Endpoint

/-!
# The growth rate for `y > 1`, `x > 0` and `(x - 1) (y - 1) ≤ 2`

The limit of `T_G(x, y) ^ (1 / n)` is `(A ^ d + c B ^ d) / (w J ^ (d / 2))` at the least fixed point.
-/

namespace TutteGrowth

open Filter Topology RandomClusterRegular

universe u

variable {w c x r : ℝ} {d k : ℕ}

/-- The growth rate as a function of the fixed point. -/
noncomputable def rate (d : ℕ) (w c r : ℝ) : ℝ :=
  (fA w c r ^ d + c * fB w c r ^ d) / (w * fJ w c r ^ ((d : ℝ) / 2))

theorem IsRoot.exp_phi (h : IsRoot w c k r) (hw : 0 < w) (hc : -1 - w < c) (hJ : 0 < fJ w c r) :
    Real.exp (phi w c k r - Real.log w) = rate (k + 1) w c r := by
  have hA := fA_pos hw hc h.pos.le h.le_one
  have h₁ : fB w c r ^ k = r * fA w c r ^ k := by
    have := h.eq
    rwa [ff, div_pow, div_eq_iff (pow_pos hA k).ne'] at this
  have h₂ : fA w c r ^ (k + 1) + c * fB w c r ^ (k + 1) = fA w c r ^ k * fJ w c r := by
    rw [pow_succ, pow_succ, h₁, fJ]; ring
  have h₃ : phi w c k r - Real.log w =
      Real.log (fA w c r ^ k) + Real.log (fJ w c r) + -Real.log w +
        -(((k + 1 : ℕ) : ℝ) / 2 * Real.log (fJ w c r)) := by
    rw [phi, Real.log_pow]; push_cast; ring
  rw [rate, h₂, h₃, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (pow_pos hA k),
    Real.exp_log hJ, Real.exp_neg, Real.exp_log hw, Real.exp_neg, mul_comm (_ / 2) (Real.log _),
    ← Real.rpow_def_of_pos hJ]
  field_simp

namespace RegularSeq

variable (S : RegularSeq.{u} d)

theorem tendsto_log_Z_all (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (hd : 3 ≤ d)
    (h : IsRoot w c (d - 1) r) : Tendsto (fun n => Real.log (Z w c ⊥ (S.toGSeq.E n)
      (pw 1 (S.toGSeq.P n))) / S.toGSeq.N n) atTop (𝓝 (phi w c (d - 1) r)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [S.toGSeq.eventually_N_pos] with n hn
    have h₂ : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Z_c_zero, Real.log_pow, S.toGSeq.card_E, phi, fJ, fA, h₂]
    simp only [zero_mul, add_zero]
    field_simp
    ring
  · exact S.toGSeq.tendsto_log_Z_one hw hc hc0 hc1 hd h

/-- **The growth rate for `(x - 1) w ≤ 2`.** -/
theorem tendsto_tutte (hw : 0 < w) (hx : 0 < x) (hq : (x - 1) * w ≤ 2) (hd : 3 ≤ d)
    (h : IsRoot w ((x - 1) * w - 1) (d - 1) r) :
    Tendsto (fun n => tuttePoly (S.G n) x (1 + w) ^ (1 / (Fintype.card (S.V n) : ℝ))) atTop
      (𝓝 (rate d w ((x - 1) * w - 1) r)) := by
  classical
  set c := (x - 1) * w - 1 with hcdef
  have hc : -1 - w < c := by rw [hcdef]; nlinarith [mul_pos hx hw]
  have hc1 : c ≤ 1 := by rw [hcdef]; linarith
  have hJ := h.fJ_pos hw hc hc1 (by omega)
  have h₁ := S.tendsto_log_Z_all hw hc hc1 hd h
  have h₂ := (S.toGSeq.pins_tendsto hd).mul_const (Real.log w)
  rw [zero_mul] at h₂
  have h₃ := (h₁.sub_const (Real.log w)).add h₂
  rw [add_zero] at h₃
  have h₄ := (Real.continuous_exp.tendsto _).comp h₃
  rw [h.exp_phi hw hc hJ, Nat.sub_add_cancel (by omega)] at h₄
  refine h₄.congr' ?_
  filter_upwards [S.toGSeq.eventually_N_pos] with n hn
  have h₅ : Z w c ⊥ (S.toGSeq.E n) (pw 1 (S.toGSeq.P n)) =
      w ^ (Fintype.card (S.V n) - (S.toGSeq.P n).card) * tuttePoly (S.G n) x (1 + w) :=
    Z_pw_one (S.G n) (S.toGSeq.pinned n) (S.toGSeq.one n) w x
  have hZ : 0 < Z w c ⊥ (S.toGSeq.E n) (pw 1 (S.toGSeq.P n)) := by
    rcases eq_or_ne c 0 with h0 | hc0
    · rw [h0, Z_c_zero]; positivity
    · exact (box_pw zero_le_one le_rfl (S.toGSeq.pinned n)).Z_pos hw hc hc0
  have hT : 0 < tuttePoly (S.G n) x (1 + w) := by
    rw [h₅] at hZ
    exact pos_of_mul_pos_right hZ (by positivity)
  have hle : (S.toGSeq.P n).card ≤ Fintype.card (S.V n) := Finset.card_le_univ _
  have hN : S.toGSeq.N n = (Fintype.card (S.V n) : ℝ) := rfl
  rw [hN] at hn
  rw [Function.comp_apply, h₅, hN, Real.log_mul (by positivity) hT.ne', Real.log_pow,
    Nat.cast_sub hle, Real.rpow_def_of_pos hT]
  congr 1
  field_simp
  ring

theorem _root_.TutteGrowth.IsRoot.rate_pos (h : IsRoot w c k r) (hw : 0 < w) (hc : -1 - w < c)
    (hJ : 0 < fJ w c r) : 0 < rate (k + 1) w c r :=
  h.exp_phi hw hc hJ ▸ Real.exp_pos _

end RegularSeq

end TutteGrowth
