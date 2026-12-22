import Conjectures.CageEnergySeries

namespace MooreGap.Cage.Energy
open Finset
open scoped ComplexConjugate
noncomputable section

variable {X : Type} [Fintype X]

def pairs (w : X → ℝ) (f : X → X → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * f i j

theorem pairs_mono {w : X → ℝ} {f g : X → X → ℝ} (hw : ∀ i, 0 ≤ w i)
    (fg : ∀ i j, f i j ≤ g i j) : pairs w f ≤ pairs w g := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (fg i j) (mul_nonneg (hw i) (hw j))

theorem pairs_const (w : X → ℝ) (c : ℝ) :
    pairs w (fun _ _ => c) = (∑ i, w i)^2 * c := by
  simp only [pairs,sq,sum_mul,mul_sum]
  rw [sum_comm]

theorem pairs_sub (w : X → ℝ) (f g : X → X → ℝ) :
    pairs w (fun i j => f i j - g i j) = pairs w f - pairs w g := by
  simp only [pairs,mul_sub,sum_sub_distrib]

theorem pairs_sum (w : X → ℝ) (n : ℕ) (f : ℕ → X → X → ℝ) :
    pairs w (fun i j => ∑ k ∈ range n, f k i j) =
      ∑ k ∈ range n, pairs w (f k) := by
  simp only [pairs,mul_sum]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem pairs_square (w f : X → ℝ) (c : ℝ) :
    pairs w (fun i j => c*f i*f j) = c*(∑ i, w i*f i)^2 := by
  simp only [pairs,sq,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem fourier_upper {w : X → ℝ} {u : X → ℂ} {r : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, ‖u i‖ = 1) (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    pairs w (fun i j => damped r (u i) (u j)) ≤
      (∑ i, w i)^2 * (2 * remainder r n) -
      ∑ k ∈ range n, coeff r k * (∑ i, w i*((u i)^(k+1)).re)^2 := by
  refine (pairs_mono hw fun i j => damped_upper hr hr' (hu i) (hu j) n).trans_eq ?_
  rw [pairs_sub,pairs_const,
    pairs_sum w n (fun k i j => coeff r k * (u i ^ (k+1)).re * (u j ^ (k+1)).re)]
  congr 1
  exact sum_congr rfl fun k _ => pairs_square w (fun i => (u i ^ (k+1)).re) (coeff r k)

end
end MooreGap.Cage.Energy
