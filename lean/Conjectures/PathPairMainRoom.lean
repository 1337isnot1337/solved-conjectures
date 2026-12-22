import Conjectures.PathPairMainFactors

/-! The switch groups, entrance groups, and exit groups fit on the n
vertices. The additional radix slack pays for the latter groups. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

private theorem margin (ps : 0 < σ) (ss : σ ≤ 1/100) :
    (1+2*σ)*(1+3*σ)*(1+σ) ≤ (1-σ)^2*(1+10*σ) := by
  linarith only [ps,mul_le_mul_of_nonneg_right ss ps.le,pow_pos ps 3]

variable (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ) (g : Net n b Q d m W σ)
include h c g

omit c in
theorem words : (b:ℝ)^2*W ≤ n := by
  have factor : (1+3*σ)*(1+σ) ≤ 2 := by
    have := h.slack
    nlinarith [h.small]
  linarith only [g.cap,mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg n)]

private theorem ports : 3*(W:ℝ)*b ≤ σ*n := by
  have bp := pb h c
  have ps := h.slack
  have large : 3 ≤ σ*b :=
    (show 3 ≤ (100:ℝ) by norm_num).trans
      (h.width.trans (mul_le_mul_of_nonneg_left (group_min h c) ps.le))
  apply le_of_mul_le_mul_right _ bp
  linarith only [mul_le_mul_of_nonneg_left (words h g) (show 0 ≤ σ*b by positivity),
    mul_le_mul_of_nonneg_right large (show 0 ≤ (b:ℝ)^2*W by positivity)]

private theorem stages : (d:ℝ)*(↑(W/m):ℝ)*b ≤ (1-σ)*n := by
  have ps := h.slack
  have pD := h.pD
  have bp := pb h c
  have mp := g.mult
  have one : 0 < 1-σ := by linarith [h.small]
  have lower : (1-σ)*(1+10*σ)*D n ≤ 2*b*(m:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left c.lower one.le,
      mul_le_mul_of_nonneg_left g.min bp.le]
  have count : (↑(W/m):ℝ)*m ≤ W := by exact_mod_cast Nat.div_mul_le_self W m
  apply le_of_mul_le_mul_right _ (show 0 < 2*(b:ℝ)*m by positivity)
  calc
    _ = (d:ℝ)*(2*(b:ℝ)^2*((↑(W/m):ℝ)*m)) := by ring
    _ ≤ (d:ℝ)*(2*(b:ℝ)^2*W) := by gcongr
    _ ≤ ((1+2*σ)*D n)*((1+3*σ)*(1+σ)*n) :=
      mul_le_mul g.height g.cap (by positivity) (by positivity)
    _ = ((1+2*σ)*(1+3*σ)*(1+σ))*(D n*n) := by ring
    _ ≤ ((1-σ)^2*(1+10*σ))*(D n*n) :=
      mul_le_mul_of_nonneg_right (margin ps h.small) (by positivity)
    _ = ((1-σ)*n)*((1-σ)*(1+10*σ)*D n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

theorem room : (3*W+d*(W/m))*b ≤ n := by
  have bound : (3*(W:ℝ)+d*(↑(W/m):ℝ))*b ≤ n := by
    linarith only [ports h c g,stages h c g]
  exact_mod_cast bound

end
end PathPair.Tuning
