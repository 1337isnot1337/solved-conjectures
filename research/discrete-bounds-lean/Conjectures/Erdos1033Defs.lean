import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Triangle degree sums and the defining root
-/

namespace Erdos1033
open scoped Classical

open Finset SimpleGraph Set

noncomputable section

/-- Wouter CvB's defining degree-7 polynomial for the sharp constant `y`. -/
def P (Y : ℝ) : ℝ :=
  384 * Y ^ 7 + 1744 * Y ^ 6 - 832 * Y ^ 5 - 86712 * Y ^ 4 +
    379016 * Y ^ 3 - 697963 * Y ^ 2 + 617212 * Y - 215708

/-- First derivative of `P`. -/
def dP (Y : ℝ) : ℝ :=
  2688 * Y ^ 6 + 10464 * Y ^ 5 - 4160 * Y ^ 4 - 346848 * Y ^ 3 +
    1137048 * Y ^ 2 - 1395926 * Y + 617212

/-- Second derivative of `P`. -/
def d2P (Y : ℝ) : ℝ :=
  16128 * Y ^ 5 + 52320 * Y ^ 4 - 16640 * Y ^ 3 - 1040544 * Y ^ 2 +
    2274096 * Y - 1395926

/-- Third derivative of `P`. -/
def d3P (Y : ℝ) : ℝ :=
  80640 * Y ^ 4 + 209280 * Y ^ 3 - 49920 * Y ^ 2 - 2081088 * Y + 2274096

/-- Fourth derivative of `P`. -/
def d4P (Y : ℝ) : ℝ :=
  322560 * Y ^ 3 + 627840 * Y ^ 2 - 99840 * Y - 2081088

/-- Fifth derivative of `P`. -/
def d5P (Y : ℝ) : ℝ :=
  967680 * Y ^ 2 + 1255680 * Y - 99840

/-- Sixth derivative of `P`. -/
def d6P (Y : ℝ) : ℝ :=
  1935360 * Y + 1255680

/-- Lower isolating rational endpoint `1.46387722696`. -/
def yLo : ℝ := 146387722696 / 10 ^ 11

/-- Upper isolating rational endpoint `1.46387722697`. -/
def yHi : ℝ := 146387722697 / 10 ^ 11

lemma yLo_lt_yHi : yLo < yHi := by
  norm_num [yLo, yHi]

lemma hasDerivAt_P (Y : ℝ) : HasDerivAt P (dP Y) Y := by
  unfold P dP
  have h :
      HasDerivAt
        (fun x : ℝ =>
          384 * x ^ 7 + 1744 * x ^ 6 - 832 * x ^ 5 - 86712 * x ^ 4 +
            379016 * x ^ 3 - 697963 * x ^ 2 + 617212 * x - 215708)
        (((((((384 * (7 * Y ^ 6) + 1744 * (6 * Y ^ 5)) - 832 * (5 * Y ^ 4)) -
          86712 * (4 * Y ^ 3)) + 379016 * (3 * Y ^ 2)) - 697963 * (2 * Y ^ 1)) +
            617212 * 1) - 0) Y := by
    have h7 : HasDerivAt (fun x : ℝ => 384 * x ^ 7) (384 * (7 * Y ^ 6)) Y :=
      (hasDerivAt_pow 7 Y).const_mul 384
    have h6 : HasDerivAt (fun x : ℝ => 1744 * x ^ 6) (1744 * (6 * Y ^ 5)) Y :=
      (hasDerivAt_pow 6 Y).const_mul 1744
    have h5 : HasDerivAt (fun x : ℝ => 832 * x ^ 5) (832 * (5 * Y ^ 4)) Y :=
      (hasDerivAt_pow 5 Y).const_mul 832
    have h4 : HasDerivAt (fun x : ℝ => 86712 * x ^ 4) (86712 * (4 * Y ^ 3)) Y :=
      (hasDerivAt_pow 4 Y).const_mul 86712
    have h3 : HasDerivAt (fun x : ℝ => 379016 * x ^ 3) (379016 * (3 * Y ^ 2)) Y :=
      (hasDerivAt_pow 3 Y).const_mul 379016
    have h2 : HasDerivAt (fun x : ℝ => 697963 * x ^ 2) (697963 * (2 * Y ^ 1)) Y :=
      (hasDerivAt_pow 2 Y).const_mul 697963
    have h1 : HasDerivAt (fun x : ℝ => 617212 * x) (617212 * 1) Y :=
      (hasDerivAt_id Y).const_mul 617212
    have h0 : HasDerivAt (fun _ : ℝ => (215708 : ℝ)) 0 Y := hasDerivAt_const Y _
    exact ((((((h7.add h6).sub h5).sub h4).add h3).sub h2).add h1).sub h0
  convert h using 1
  ring

lemma continuous_P : Continuous P :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_P x).continuousAt

lemma P_yLo_neg : P yLo < 0 := by
  norm_num [P, yLo]

lemma P_yHi_pos : 0 < P yHi := by
  norm_num [P, yHi]

lemma dP_taylor (a t : ℝ) :
    dP (a + t) =
      dP a + d2P a * t + (d3P a / 2) * t ^ 2 + (d4P a / 6) * t ^ 3 +
        (d5P a / 24) * t ^ 4 + (d6P a / 120) * t ^ 5 + 2688 * t ^ 6 := by
  unfold dP d2P d3P d4P d5P d6P
  ring

lemma dP_pos_on_Icc {Y : ℝ} (hlo : yLo ≤ Y) (hhi : Y ≤ yHi) : 0 < dP Y := by
  set t : ℝ := Y - yLo
  have ht0 : 0 ≤ t := sub_nonneg.mpr hlo
  have ht1 : t ≤ 1 / 10 ^ 11 := by
    have : yHi - yLo = 1 / 10 ^ 11 := by norm_num [yLo, yHi]
    linarith
  have hY : Y = yLo + t := by ring
  rw [hY, dP_taylor]
  have hc0 : (1 / 10 : ℝ) < dP yLo := by norm_num [dP, yLo]
  have hc1 : (-270 : ℝ) < d2P yLo := by norm_num [d2P, yLo]
  have hc2 : (0 : ℝ) < d3P yLo / 2 := by norm_num [d3P, yLo]
  have hc3 : (0 : ℝ) < d4P yLo / 6 := by norm_num [d4P, yLo]
  have hc4 : (0 : ℝ) < d5P yLo / 24 := by norm_num [d5P, yLo]
  have hc5 : (0 : ℝ) < d6P yLo / 120 := by norm_num [d6P, yLo]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
  have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
  have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
  nlinarith

lemma strictMonoOn_P : StrictMonoOn P (Icc yLo yHi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc yLo yHi) continuous_P.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_P x).deriv]
  exact dP_pos_on_Icc (le_of_lt hx.1) (le_of_lt hx.2)

/-- Existence and uniqueness of Wouter CvB's algebraic constant `y` in `(yLo, yHi)`. -/
theorem existsUnique_yConst : ∃! y : ℝ, yLo < y ∧ y < yHi ∧ P y = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (P yLo) (P yHi) := ⟨le_of_lt P_yLo_neg, le_of_lt P_yHi_pos⟩
  obtain ⟨y, hy_mem, hy_zero⟩ :=
    intermediate_value_Icc (le_of_lt yLo_lt_yHi) continuous_P.continuousOn h0
  have hy_gt : yLo < y := by
    rcases eq_or_lt_of_le hy_mem.1 with rfl | h
    · exact absurd hy_zero (ne_of_lt P_yLo_neg)
    · exact h
  have hy_lt : y < yHi := by
    rcases eq_or_lt_of_le hy_mem.2 with rfl | h
    · exact absurd hy_zero (ne_of_gt P_yHi_pos)
    · exact h
  refine ⟨y, ⟨hy_gt, hy_lt, hy_zero⟩, ?_⟩
  intro y' ⟨hy'_gt, hy'_lt, hy'_zero⟩
  have hy'_mem : y' ∈ Icc yLo yHi := ⟨le_of_lt hy'_gt, le_of_lt hy'_lt⟩
  exact strictMonoOn_P.injOn hy'_mem hy_mem (hy'_zero.trans hy_zero.symm)

/-- Wouter CvB's sharp constant `y ≈ 1.463877226961...`. -/
def yConst : ℝ := Classical.choose existsUnique_yConst.exists

lemma yConst_spec : yLo < yConst ∧ yConst < yHi ∧ P yConst = 0 :=
  Classical.choose_spec existsUnique_yConst.exists

lemma yConst_gt : (146387722696 / 10 ^ 11 : ℝ) < yConst := yConst_spec.1
lemma yConst_lt : yConst < (146387722697 / 10 ^ 11 : ℝ) := yConst_spec.2.1
lemma P_yConst : P yConst = 0 := yConst_spec.2.2

/-- The parameter `γ = 1 - 2 y / 3` used in the equal and unequal endpoint arguments. -/
def gammaConst : ℝ := 1 - 2 * yConst / 3

lemma gammaConst_bounds :
    (2408184 / 10 ^ 8 : ℝ) < gammaConst ∧ gammaConst < (2408185 / 10 ^ 8 : ℝ) := by
  unfold gammaConst
  have h1 := yConst_gt
  have h2 := yConst_lt
  constructor <;> linarith

/-- The parameter `δ = (3/2 - y) / 2` used in the boundary and two-block arguments. -/
def deltaConst : ℝ := (3 / 2 - yConst) / 2

lemma deltaConst_bounds :
    (1806138 / 10 ^ 8 : ℝ) < deltaConst ∧ deltaConst < (1806139 / 10 ^ 8 : ℝ) := by
  unfold deltaConst
  have h1 := yConst_gt
  have h2 := yConst_lt
  constructor <;> linarith

/-- An ordered triple `(a, b, c)` forms a triangle in a simple graph `G`. -/
def IsTriangle {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

/-- Total degree sum of three vertices in `G`. -/
def triangleDegreeSum {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) : ℕ :=
  G.degree a + G.degree b + G.degree c

/-- Maximum triangle degree sum in `G` (as a `ℕ`, taking `0` if `G` is triangle-free). -/
def maxTriangleDegSum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {s : ℕ | ∃ a b c : Fin n, IsTriangle G a b c ∧ triangleDegreeSum G a b c = s}

/-- Extremal function `h(n)`: minimum over all `n`-vertex graphs with `> n^2 / 4` edges of
the maximum triangle degree sum. -/
def h (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n),
    (n : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ) ∧ maxTriangleDegSum G = m}

end

end Erdos1033
