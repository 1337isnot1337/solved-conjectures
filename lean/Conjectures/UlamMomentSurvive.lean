import Conjectures.UlamMomentSecond
import Conjectures.UlamMomentFresh
import Conjectures.PCFPickCard

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {Y X I Ω : Type} {S U : Finset Y} {P : Y → (I → X) → Prop}
  {f : Y → I → X} {c C : ℝ}

variable [DecidableEq Y] [DecidableEq X] [Nonempty X] [Fintype I]
    [Fintype X] [Fintype Ω] [Nonempty Ω]

/-- Choose one alignment and consistent row witnesses of large total weight. -/
theorem survive (hc : 0 < c) (hC : 0 < C) (U : Finset Y) (d : Y → ℝ)
    (hd : ∀ y ∈ U, 0 ≤ d y) (P : Ω → Y → (I → X) → Prop)
    (T : Ω → Y → ℝ) (W : Ω → Y → I → X → ℝ)
    (first : ∀ y ∈ U, c ≤ avg (fun w => T w y))
    (second : ∀ y ∈ U, avg (fun w => T w y ^ 2) ≤ C)
    (small : ∀ y ∈ U, ∀ i, 4*(Fintype.card I:ℝ)^2*U.card *
      avg (fun w => ∑ u, W w y i u ^ 2) ≤ c^2)
    (give : ∀ w, ∀ y ∈ U, ∀ B : I → Finset X,
      (∑ i, ∑ u ∈ B i, W w y i u) < T w y → ∃ v, P w y v ∧ ∀ i, v i ∉ B i) :
    ∃ w, ∃ S ⊆ U, ∃ f, Consistent (P w) S f ∧
      c^2 * (∑ y ∈ U, d y) ≤ 4*C * (∑ y ∈ S, d y) := by
  choose S sub f ok h using fun w => maximal U (P w)
  have mass (y : Y) (hy : y ∈ U) : c^2 ≤ 4*C*prob (fun w => y ∈ S w) := by
    refine survival_mass hc hC (fun w => T w y) (fun w => W w y) _
      (first y hy) (second y hy) (small y hy) ?_
    intro w n
    refine ⟨fun i => (S w).image (fun z => f w z i),
      fun _ => card_image_le.trans (card_le_card (sub w)),le_of_not_gt ?_⟩
    exact fun g => h w y hy n (give w y hy _ g)
  let D (w : Ω) := ∑ y ∈ S w, d y
  have score : c^2 * (∑ y ∈ U, d y) ≤ 4*C*avg D := by
    let B (y : Y) (w : Ω) := d y * (if y ∈ S w then (1:ℝ) else 0)
    have e : D = fun w => ∑ y ∈ U, B y w := by
      funext w
      have a : (U.filter (· ∈ S w)) = S w := by
        ext y
        exact mem_filter.trans ⟨And.right,fun t => ⟨sub w t,t⟩⟩
      simp only [D,B,mul_ite,mul_one,mul_zero,← sum_filter,a]
    rw [e,avg_sum U B,mul_sum,mul_sum]
    refine sum_le_sum fun y hy => ?_
    have r : avg (B y) = d y * prob (fun w => y ∈ S w) := by
      unfold B
      rw [avg_mul]
      unfold prob
      congr 2
      funext w
      by_cases m : y ∈ S w <;> simp [m]
    rw [r]
    linarith only [mul_le_mul_of_nonneg_left (mass _ hy) (hd _ hy)]
  obtain ⟨w,_,top⟩ := exists_max_image univ D univ_nonempty
  have a : avg D ≤ D w := (avg_mono (fun z => top z (mem_univ _))).trans_eq (avg_const _)
  exact ⟨w,S w,sub w,f w,ok w,score.trans (mul_le_mul_of_nonneg_left a (by positivity))⟩
end
end Ulam.Moment
