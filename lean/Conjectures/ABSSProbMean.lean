import Conjectures.ABSSProbLaw

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem nonempty_of_sum_one (hs : ∑ s, p s = 1) : Nonempty Ω := by
  by_contra h
  have := not_nonempty_iff.mp h
  simp at hs

theorem avg_const (hs : ∑ s, p s = 1) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg,← sum_mul,hs,one_mul]

theorem avg_mono (hp : ∀ i, 0 ≤ p i) {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    avg p f ≤ avg p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

theorem avg_add (p f g : Ω → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (p f g : Ω → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (p : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    avg p (fun i => c * f i) = c * avg p f := by
  simp only [avg,mul_left_comm (p _) c,← mul_sum]

theorem avg_mul_right (p f : Ω → ℝ) (c : ℝ) :
    avg p (fun i => f i * c) = avg p f * c := by
  simp only [avg,← mul_assoc,← sum_mul]

theorem avg_sum {I : Type} (p : Ω → ℝ) (T : Finset I) (f : I → Ω → ℝ) :
    avg p (fun ω => ∑ i ∈ T, f i ω) = ∑ i ∈ T, avg p (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_indicator (p : Ω → ℝ) (E : Ω → Prop) (c : ℝ) :
    avg p (fun i => if E i then c else 0) = c * chance p E := by
  rw [chance_eq,← avg_mul]
  simp only [mul_ite,mul_one,mul_zero]

end
end ABSS
