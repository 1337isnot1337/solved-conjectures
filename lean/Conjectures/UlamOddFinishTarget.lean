import Conjectures.UlamOddFinishDefs

namespace Ulam.Odd.Low
open Finset Real Duo
open scoped Classical
noncomputable section

variable {d n : ℕ}

theorem finish_target {A R : System (Fin n)} {W : Finset (Fin n)}
    {t : ℝ} {b z : ℕ} {l : Finset (Fin n) → Finset (Fin n)}
    (half : (n:ℝ)^d*t^(d+1) ≤ 2*A.card)
    (light : (b:ℝ) ≤ (log n)^(budget d)) (labels : (d:ℝ)*b ≤ (log n)^(budget d))
    (zb : z ≤ b) (u : Uniform (d+1) R) (mass : A.card ≤ price d*z^2*R.card)
    (ok : ∀ e ∈ R, e ⊆ W ∧ Disjoint (l e) W ∧ (l e).card ≤ d*z ∧
      z ≤ ((around A e).filter (fun f => f ⊆ l e)).card)
    (small : ∀ s : Finset (Fin n), ∀ i, s.card = d →
      (R.filter fun e => s ⊆ e ∧ i ∈ l e).card ≤ b) :
    Align.Target d (budget d) (coeff d) t z R l := by
  refine ⟨u,half.trans ?_,?_,?_⟩
  · have v : 2*(price d:ℝ) ≤ coeff d := by
      unfold coeff
      exact le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ 2*((price d:ℝ)*(z:ℝ)^2*R.card) := by exact_mod_cast Nat.mul_le_mul_left 2 mass
      _ = (2*(price d:ℝ))*(z:ℝ)^2*R.card := by ring
      _ ≤ _ := by gcongr
  · intro e he
    refine le_trans ?_ labels
    exact_mod_cast (ok _ he).2.2.1.trans (Nat.mul_le_mul_left d zb)
  exact fun s i h => (Nat.cast_le.mpr (small s i h)).trans light

end
end Ulam.Odd.Low
