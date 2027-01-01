import WildSupportApply
import WildRedrawSelect

/-!
# Winning partitions after redrawing nine or ten matchings

All square counts in the hypotheses refer to the old factorization.
The two inequalities in Estimate refer to the new one.
-/

namespace WildExchange.Double.Density.Support
open Finset WildFour WildFour.Factorization.Rooted.Design
open WildFour.Factorization.Rooted.Design.Redraw

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (F : Factorization V C) (P : Layout V) (G : Factorization V C) (S : Finset C)

theorem nine_changes (h : Estimate G P) (a : FromSteiner F G (P none) S)
    (r : S.card = 9) (few : nonroot F (P none) S ≤ 1060) :
    69883679501417 ≤ wins G P ∧ 158826544322 ≤ starts G P := by
  have b := a.refined
  rw [r] at b
  have c := a.nine r
  obtain ⟨x,y⟩ := via_squares G P h (q := 160) (by omega)
  omega

theorem ten_changes (h : Estimate G P) (a : FromSteiner F G (P none) S)
    (r : S.card = 10) (few : 2 * nonroot F (P none) S + Redraw.cross F (P none) S ≤ 443) :
    58964354579321 ≤ wins G P ∧ 134009896772 ≤ starts G P := by
  have b := a.refined
  rw [r] at b
  have c := a.ten r
  obtain ⟨x,y⟩ := via_squares G P h (q := 135) (by omega)
  omega

theorem ordinary_cost :
    2 * nonroot F (P none) S + Redraw.cross F (P none) S ≤ 2 * nonroot F (P none) ∅ := by
  have b := Redraw.cost F (P none) ∅
  rw [sdiff_empty,Redraw.cross,sum_empty,add_zero] at b
  rw [← Redraw.cost,← b]
  exact sum_le_sum_of_subset (subset_univ _)

theorem ten_without_ordinary (h : Estimate G P) (a : FromSteiner F G (P none) S)
    (r : S.card = 10) (noneFirst : nonroot F (P none) ∅ = 0) :
    31984886561804522 ≤ wins G P ∧ 72692924004102 ≤ starts G P := by
  have b := a.refined
  rw [r] at b
  have c := a.ten r
  have d := ordinary_cost F P S
  obtain ⟨x,y⟩ := via_squares G P h (q := 73230) (by omega)
  omega

/-- Choose once, then allow every redraw with those colours. -/
theorem choose_nine (nv : Fintype.card V = 34) (few : nonroot F (P none) ∅ ≤ 2029) :
    ∃ S : Finset C, S.card = 9 ∧ ∀ G : Factorization V C, Estimate G P →
      FromSteiner F G (P none) S → 69883679501417 ≤ wins G P ∧ 158826544322 ≤ starts G P := by
  obtain ⟨S,r,h⟩ := select_nonroot F (P none) nv 9 1060 (by decide) (by omega)
  exact ⟨S,r,fun G e a => nine_changes F P G S e a r h⟩

theorem choose_ten (nv : Fintype.card V = 34) (few : nonroot F (P none) ∅ ≤ 321) :
    ∃ S : Finset C, S.card = 10 ∧ ∀ G : Factorization V C, Estimate G P →
      FromSteiner F G (P none) S → 58964354579321 ≤ wins G P ∧ 134009896772 ≤ starts G P := by
  obtain ⟨S,r,h⟩ := Redraw.select F (P none) nv 10 443 20 (by decide) (by omega) (by decide)
  exact ⟨S,r,fun G e a => ten_changes F P G S e a r h⟩

end WildExchange.Double.Density.Support
