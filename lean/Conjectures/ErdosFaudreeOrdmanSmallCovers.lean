import Conjectures.ErdosFaudreeOrdmanTwo
import Conjectures.ErdosFaudreeOrdmanPackEnd
import Conjectures.ErdosFaudreeOrdmanPackSeven
import Conjectures.ErdosFaudreeOrdmanPackEight

/-! Seven and eight covering cliques have strict asymptotic gaps. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
open ErdosFaudreeOrdmanRectangle.Lift ErdosFaudreeOrdmanRectangle.Profiles
noncomputable section

def Gap (q : ℕ) (F : ℝ) :=
  ∀ x ∈ laws (Finset (Fin q)), ∀ Y, Dual (masks q) Y → bilinear x Y x / 2 ≤ F

theorem strict_of_gap {q : ℕ} (hq : 0 < q) {F : ℝ} (pos : 0 < F) (lt : F < q / (56:ℝ))
    (ok : Gap q F) :
    ∃ z < (1:ℝ)/56, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), cc G = q → rate G < z := by
  let z := (F/(q:ℝ) + 1/56)/2
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have lt' : F / q < (1:ℝ)/56 := (div_lt_iff₀ qpos).mpr (by linarith)
  have bound : F < z*q := (div_lt_iff₀ qpos).mp (by unfold z; linarith)
  have plans : ∀ x ∈ laws (Finset (Fin q)), Template (meet (masks q)) (z*q) x := by
    intro x h
    obtain ⟨A,fa,p,b,good,cost,exact'⟩ := nonnegative_bound (masks q)
      pos bound (ok x h) h.1 h.2
    exact template h.1 h.2 (fun a => (good a).1.le) exact' cost
  refine ⟨z,by unfold z; linarith,?_⟩
  filter_upwards [cost_of_plans plans,eventually_gt_atTop 0] with n h hn
  exact fun G eq => rate_bound G hn hq eq (h G eq)

theorem gap_seven : Gap 7 (12499/100000) := by
  intro x h Y d
  exact Packing.data_seven.seven_gap d (Fintype.card_fin _) h.1 h.2

theorem gap_eight : Gap 8 (14/100) := by
  intro x h Y d
  exact Packing.data_eight.eight_gap d (Fintype.card_fin _) h.1 h.2

theorem seven_eight {q : ℕ} (hq : q = 7 ∨ q = 8) :
    ∃ z < (1:ℝ)/56, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), cc G = q → rate G < z := by
  rcases hq with rfl|rfl
  · exact strict_of_gap (by decide) (by norm_num) (by norm_num) gap_seven
  exact strict_of_gap (by decide) (by norm_num) (by norm_num) gap_eight

theorem upper_seven {q : ℕ} (hq : 7 ≤ q) : FixedUpper q := by
  by_cases big : 9 ≤ q
  · exact upper_nine big
  obtain ⟨z,hz,h⟩ := seven_eight (q:=q) (by omega)
  intro ε he
  filter_upwards [h] with n hn
  intro G _ eq
  exact ((hn G eq).trans hz).le.trans (le_add_of_nonneg_right he.le)

theorem four_remaining : Tendsto R atTop (nhds (1/56)) ↔ ∀ q ∈ Icc 3 6, FixedUpper q := by
  rw [six_remaining]
  constructor
  · intro all q h
    exact all q (mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (by decide)⟩)
  intro cases q h
  by_cases big : 7 ≤ q
  · exact upper_seven big
  exact cases q (mem_Icc.mpr ⟨(mem_Icc.mp h).1,by omega⟩)

end
end ErdosFaudreeOrdmanCliqueRatio
