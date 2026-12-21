import Conjectures.MooreNormPower
import Conjectures.MoorePriceResult
import Conjectures.MooreRouteResult
import Conjectures.MooreRectResult

/-! The four-fifths lower bound on defect for diameter at most three. -/

namespace MooreGap
open Filter Finset Walk
noncomputable section

theorem diameter_three :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → G.ediam ≤ ↑(3:ℕ) →
        (Fintype.card V:ℝ) + η * (d:ℝ)^(4/5:ℝ) ≤ M d 3 := by
  obtain ⟨c,hc,lower⟩ := Price.lower
  let a := min c 1 / 100
  have ha : 0 < a := by unfold a; positivity
  have la : a ≤ 1/100 := by unfold a; gcongr; exact min_le_right _ _
  have l : a ≤ 1 := by linarith
  have cmp : 10*a < c := by unfold a; linarith [min_le_left c 1]
  refine ⟨a^2,by positivity,?_⟩
  filter_upwards [lower,Norm.large ha] with d price hd
  intro V ft de ne G adj maxd diam
  obtain ⟨d4,hq,large⟩ := hd
  obtain ⟨sq,fo,_⟩ := Norm.powers d
  rw [← fo]
  by_contra! fail
  have small : (M d 3:ℝ) - Fintype.card V ≤ a^2 * Norm.scale d ^ 8 := by linarith
  have near := Norm.near d4 hq ha la small
  obtain ⟨card,data⟩ := of_diam (by omega) (by decide : 2 ≤ 3) maxd diam near
  have herm : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have low := price data.regular herm
  rw [← sq] at low
  obtain ⟨t,t1,lt,ut⟩ := Norm.threshold hq
  have one : 1 ≤ d := by omega
  obtain ⟨L,R,forbid,left,right,err⟩ := Route.lists one data.regular diam near t t1
  have high := Rect.upper herm ((d:ℝ)-1) L R forbid
  rw [← polynomial one data.regular 2] at high
  exact Norm.contradiction ha l cmp hq large lt ut
    (sub_nonneg.mpr (Nat.cast_le.mpr card)) small L R left right err low high

end
end MooreGap
