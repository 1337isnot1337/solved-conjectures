import Conjectures.UlamMomentWeights

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {Y X I Ω : Type} {S U : Finset Y} {P : Y → (I → X) → Prop}
  {f : Y → I → X} {c C : ℝ}

variable [Fintype I] [Fintype X] [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem marginal {d : ℕ} (W : Ω → I → X → ℝ)
    (small : ∀ i, 4*(Fintype.card I:ℝ)^2*d * avg (fun w => ∑ u, W w i u ^ 2) ≤ c^2) :
    4*(Fintype.card I:ℝ)*d * avg (fun w => ∑ i, ∑ u, W w i u ^ 2) ≤ c^2 := by
  by_cases hI : Fintype.card I = 0
  · rw [hI]
    simp [sq_nonneg]
  have hp : (0:ℝ) < Fintype.card I := by positivity
  have h := sum_le_sum (s := univ) (fun i _ => small i)
  rw [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  rw [avg_sum univ (fun i w => ∑ u, W w i u ^ 2)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

/-- A missing row must charge a used row in some system. A selected row
can instead be charged against its second moment and its indicator. -/
theorem survival_mass {d : ℕ} (hc : 0 < c) (hC : 0 < C)
    (T : Ω → ℝ) (W : Ω → I → X → ℝ) (E : Ω → Prop) (first : c ≤ avg T)
    (second : avg (fun w => T w ^ 2) ≤ C)
    (small : ∀ i, 4*(Fintype.card I:ℝ)^2*d * avg (fun w => ∑ u, W w i u ^ 2) ≤ c^2)
    (blocked : ∀ w, ¬ E w → ∃ B : I → Finset X, (∀ i, (B i).card ≤ d) ∧
      T w ≤ ∑ i, ∑ u ∈ B i, W w i u) :
    c^2 ≤ 4*C*prob E := by
  let A (w : Ω) : ℝ := if E w then 1 else 0
  let Z (w : Ω) := ∑ i, ∑ u, W w i u ^ 2
  let K := 4*(Fintype.card I:ℝ)*d
  have pt (w : Ω) : (4*c*C)*T w ≤
      c^2*C + (K*C)*Z w + c^2*(T w)^2 + (4*C^2)*A w := by
    by_cases h : E w
    · have a : A w = 1 := ite_eq_left h
      have k : 0 ≤ K := by unfold K; positivity
      have z : 0 ≤ Z w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      rw [a]
      linarith only [sq_nonneg (c*T w-2*C),show 0 ≤ c^2*C by positivity,
          show 0 ≤ K*C*Z w by positivity]
    · have a : A w = 0 := ite_eq_right h
      obtain ⟨B,b,s⟩ := blocked w h
      have h' : 4*c*T w ≤ c^2 + K*Z w := rejection hc B (W w) b s
      rw [a]
      linarith only [mul_le_mul_of_nonneg_right h' hC.le,
        show 0 ≤ c^2*T w^2 by positivity]
  have m : K * avg Z ≤ c^2 := marginal W small
  have a := avg_mono pt
  rw [avg_mul,avg_add,avg_add,avg_add,avg_const,avg_mul,avg_mul,avg_mul] at a
  change c^2 ≤ 4*C*avg A
  apply le_of_mul_le_mul_left _ hC
  linarith only [a, mul_le_mul_of_nonneg_left first (show 0 ≤ 4*c*C by positivity),
    mul_le_mul_of_nonneg_left second (sq_nonneg c),mul_le_mul_of_nonneg_left m hC.le]
end
end Ulam.Moment
