import Conjectures.NemethSeberryShuAlternativePairContraction
import Conjectures.NemethSeberryShuProfile
import Mathlib.LinearAlgebra.Matrix.Circulant

/-! Entry bounds for chains of degree-two vertices in the circulant rook expansion. -/

open Finset
open scoped ComplexConjugate Matrix

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

private def fourierKernel (f : ZMod p → ℂ) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i j => (p : ℂ)⁻¹ * ∑ l, f l * ZMod.stdAddChar (l * i) *
    ZMod.stdAddChar (-(l * j))

private theorem fourierKernel_mul (f g : ZMod p → ℂ) :
    fourierKernel f * fourierKernel g = fourierKernel (fun l => f l * g l) := by
  ext i j
  change (∑ k : ZMod p, fourierKernel f i k * fourierKernel g k j) = _
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [fourierKernel]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  have hsum (l : ZMod p) :
      (∑ k : ZMod p,
        (p : ℂ)⁻¹ * (f l * ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * k))) *
          ((p : ℂ)⁻¹ * (g m * ZMod.stdAddChar (m * k) * ZMod.stdAddChar (-(m * j))))) =
      if l = m then (p : ℂ)⁻¹ * (f m * g m * ZMod.stdAddChar (m * i) *
        ZMod.stdAddChar (-(m * j))) else 0 := by
    simp_rw [show ∀ k : ZMod p,
      (p : ℂ)⁻¹ * (f l * ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * k))) *
        ((p : ℂ)⁻¹ * (g m * ZMod.stdAddChar (m * k) * ZMod.stdAddChar (-(m * j)))) =
      ((p : ℂ)⁻¹ ^ 2 * f l * g m * ZMod.stdAddChar (l * i) *
        ZMod.stdAddChar (-(m * j))) * ZMod.stdAddChar ((m - l) * k) by
      intro k
      rw [sub_mul, sub_eq_neg_add, AddChar.map_add_eq_mul]
      ring]
    rw [← mul_sum]
    rw [standardCharacter_sum]
    simp only [sub_eq_zero, show m = l ↔ l = m from eq_comm]
    split_ifs with h
    · subst l
      field_simp
    · simp
  simp [hsum]

private theorem centeredCirculant_map_eq_kernel (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (centeredCirculant S).map Complex.ofRealHom = fourierKernel (centeredFourier S) := by
  ext i j
  exact centeredCirculant_fourier_entry S hS i j

private theorem centeredCirculant_transpose_map_eq_kernel
    (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (centeredCirculant S)ᵀ.map Complex.ofRealHom =
      fourierKernel (fun l => centeredFourier S (-l)) := by
  ext i j
  change (centeredCirculant S j i : ℂ) = _
  rw [centeredCirculant_fourier_entry S hS]
  change (p : ℂ)⁻¹ * _ = (p : ℂ)⁻¹ * _
  congr 1
  apply Fintype.sum_equiv (Equiv.neg (ZMod p))
  intro l
  simp only [Equiv.neg_apply, neg_neg, neg_mul]
  ring

private theorem fourierKernel_one :
    fourierKernel (fun _ : ZMod p => (1 : ℂ)) = 1 := by
  ext i j
  change (p : ℂ)⁻¹ * (∑ l : ZMod p,
    1 * ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * j))) =
    (1 : Matrix (ZMod p) (ZMod p) ℂ) i j
  simp_rw [one_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub,
    mul_comm _ (i - j)]
  rw [standardCharacter_sum, Matrix.one_apply]
  simp only [sub_eq_zero]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne p)
  · simp

private theorem fourierKernel_pow (f : ZMod p → ℂ) (n : ℕ) :
    (fourierKernel f) ^ n = fourierKernel (fun l => f l ^ n) := by
  induction n with
  | zero => simpa using (fourierKernel_one (p := p)).symm
  | succ n ih => simp only [pow_succ, ih, fourierKernel_mul]

theorem centeredCirculant_commute_transpose (S : Finset (ZMod p)) :
    Commute (centeredCirculant S) (centeredCirculant S)ᵀ := by
  let f : ZMod p → ℝ := fun x =>
    (if -x ∈ S then (S.card : ℝ)⁻¹ else 0) - (p : ℝ)⁻¹
  have h : centeredCirculant S = Matrix.circulant f := by
    ext i j
    simp [centeredCirculant, normalizedCirculant, binaryCirculant, f, mul_ite]
  show centeredCirculant S * (centeredCirculant S)ᵀ =
    (centeredCirculant S)ᵀ * centeredCirculant S
  rw [h, Matrix.transpose_circulant]
  exact Matrix.circulant_mul_comm _ _

/-- A path with at least two edges has maximum entry bounded by the Fourier
second moment times the spectral bound raised to the remaining length. -/
theorem abs_centeredCirculant_path_le (S : Finset (ZMod p)) (hS : S.Nonempty)
    (a b : ℕ) (hab : 2 ≤ a + b) {ρ : ℝ}
    (hρ : ∀ l, ‖centeredFourier S l‖ ≤ ρ) (i j : ZMod p) :
    |(((centeredCirculant S)ᵀ) ^ a * centeredCirculant S ^ b) i j| ≤
      ((p : ℝ) / S.card - 1) * ρ ^ (a + b - 2) / p := by
  classical
  have hkernel :
      ((((centeredCirculant S)ᵀ) ^ a * centeredCirculant S ^ b).map Complex.ofRealHom) =
        fourierKernel (fun l => centeredFourier S (-l) ^ a * centeredFourier S l ^ b) := by
      rw [Matrix.map_mul, Matrix.map_pow, Matrix.map_pow,
      centeredCirculant_transpose_map_eq_kernel S hS, centeredCirculant_map_eq_kernel S hS,
      fourierKernel_pow, fourierKernel_pow, fourierKernel_mul]
  have hentry := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ => M i j) hkernel
  rw [Matrix.map_apply] at hentry
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  change ‖Complex.ofRealHom _‖ ≤ _
  rw [hentry]
  change ‖(p : ℂ)⁻¹ * ∑ l : ZMod p, _‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ l : ZMod p, ‖centeredFourier S (-l) ^ a * centeredFourier S l ^ b *
        ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * j))‖ := norm_sum_le _ _
    _ ≤ ∑ l : ZMod p, ‖centeredFourier S l‖ ^ 2 * ρ ^ (a + b - 2) := by
      apply sum_le_sum
      intro l _
      have hchar (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := by
        simp [ZMod.stdAddChar_apply]
      simp only [norm_mul, norm_pow, centeredFourier_neg, Complex.norm_conj,
        hchar, mul_one, ← pow_add]
      conv_lhs => rw [show a + b = 2 + (a + b - 2) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ l) _) (by positivity)
    _ = _ := by rw [← sum_mul, centeredFourier_parseval hS]

end

end NemethSeberryShu
