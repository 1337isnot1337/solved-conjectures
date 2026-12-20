import Conjectures.UlamOddAlignDelete
import Conjectures.UlamEmbedCut

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem weighted_choice {Ω : Type} [Fintype Ω] [Nonempty Ω] {Y : Finset (Fin n)}
    (u : Fin n → ℝ) (h : ∀ y ∈ Y, 0 ≤ u y)
    (B : Fin n → Ω → Prop) (b : ∀ y ∈ Y, 1/2 ≤ prob (B y)) :
    ∃ f J, J ⊆ Y ∧ (∀ y ∈ J, B y f) ∧ ∑ y ∈ Y, u y ≤ 2*∑ y ∈ J, u y := by
  obtain ⟨f,hf⟩ := Embed.at_least (fun f => ∑ y ∈ Y, u y * (if B y f then 1 else 0))
  refine ⟨f,Y.filter (fun y => B y f),filter_subset _ _,fun _ m => (mem_filter.mp m).2,?_⟩
  rw [avg_sum] at hf
  have cost := sum_le_sum (s:=Y) (fun y m => mul_le_mul_of_nonneg_left (b y m) (h y m))
  simp only [avg_mul] at hf
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at hf
  rw [← sum_mul] at cost
  unfold prob at cost
  linarith only [cost,hf]

theorem good_rows [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N)
    {Q : System (Fin n)} {Y T : Finset (Fin n)} {F : Fin n → System (Fin n)}
    (a : Rows d n C t N Q Y F T) :
    ∃ f J, J ⊆ Y ∧ (∀ y ∈ J, Good T (F y) R l U (quota d n C t z (F y).card) N f) ∧
      t^(d+1) ≤ 8*C * ∑ y ∈ J, ((F y).card:ℝ) := by
  obtain ⟨f,J,sub,good,mass⟩ := weighted_choice (Y:=Y)
    (fun y => ((F y).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun y => Good T (F y) R l U (quota d n C t z (F y).card) N)
    (fun y m => good_chance r s (a.row y m) a.small rfl)
  refine ⟨f,J,sub,good,a.mass.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left mass s.cpos.le]

end
end Ulam.Odd.Align
