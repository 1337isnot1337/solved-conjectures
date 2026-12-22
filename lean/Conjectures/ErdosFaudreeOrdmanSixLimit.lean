import Conjectures.ErdosFaudreeOrdmanSixCertificate
import Conjectures.ErdosFaudreeOrdmanSmallCovers

/-! A strict gap at six labels leaves three fixed cover numbers. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
noncomputable section

theorem gap_six : Gap 6 (857/8000) := by
  intro x h Y d
  exact Allocation.Six.six_gap Allocation.Six.Design.certificate d h.1 h.2

theorem six_strict :
    ∃ z < (1:ℝ)/56, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), cc G = 6 → rate G < z :=
  strict_of_gap (by decide) (by norm_num) (by norm_num) gap_six

theorem upper_six {q : ℕ} (hq : 6 ≤ q) : FixedUpper q := by
  rcases hq.eq_or_lt with eq|gt
  · subst q
    obtain ⟨z,hz,h⟩ := six_strict
    intro ε he
    filter_upwards [h] with n hn
    intro G _ eq
    exact ((hn G eq).trans hz).le.trans (le_add_of_nonneg_right he.le)
  exact upper_seven gt

theorem three_remaining : Tendsto R atTop (nhds (1/56)) ↔ ∀ q ∈ Icc 3 5, FixedUpper q := by
  rw [four_remaining]
  constructor
  · intro all q h
    exact all q (mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (by decide)⟩)
  intro cases q h
  by_cases big : 6 ≤ q
  · exact upper_six big
  exact cases q (mem_Icc.mpr ⟨(mem_Icc.mp h).1,by omega⟩)

end
end ErdosFaudreeOrdmanCliqueRatio
