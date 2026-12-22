import Conjectures.UlamOddFinishTarget
import Conjectures.UlamOddLiftPiece

namespace Ulam.Odd.Low
open Finset Real Duo
open scoped Classical
noncomputable section

variable {d n : ℕ}

/-- Align the selected projection and restore its disjoint labeled completions. -/
theorem finish {A B Q : System (Fin n)} {T : Finset (Fin n)}
    {t c x : ℝ} {b h : ℕ} (hd : 2 ≤ d)
    (a : Uniform (arity d) A) (bB : Uniform (arity d) B) (pos : 0 < A.card)
    (half : (n:ℝ)^d*t^(d+1) ≤ 2*A.card)
    (cap : ∀ s : Finset (Fin n), s.card = d+1 → codegree A s ≤ b)
    (light : (b:ℝ) ≤ (log n)^(budget d)) (labels : (d:ℝ)*b ≤ (log n)^(budget d))
    (src : Align.Source d (coeff d) t Q)
    (inside : ∀ e ∈ Q, e ⊆ T)
    (big : ∀ e ∈ Q, (d*b + arity d*h)*n^(d-1) < (outside B T e).card)
    (cost : x*(1+2*(d:ℝ)^2) ≤ c*t*log n) (height : h = ⌈x/denom d n t⌉₊)
    (align : ∀ {z : ℝ}, 1 ≤ z → z ≤ (log n)^(budget d) →
      ∀ {R : System (Fin n)} {l : Finset (Fin n) → Finset (Fin n)},
      Align.Target d (budget d) (coeff d) t z R l →
        Embed.Found Q R l (c*t*log n/(denom d n t + 2*log z))) :
    Hit B A h := by
  obtain ⟨z,W,R,l,pz,zb,u,mass,ok,small⟩ := view a pos cap
  have g := finish_target half light labels zb u mass ok small
  have found := align (z := (z:ℝ)) (by exact_mod_cast pz) ((Nat.cast_le.mpr zb).trans light) g
  refine lift (by omega) a bB src.uniform inside ?_ u pz ok (denom_one _ _ _) cost height found
  intro e he
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left d zb) _)) (big _ he)

end
end Ulam.Odd.Low
