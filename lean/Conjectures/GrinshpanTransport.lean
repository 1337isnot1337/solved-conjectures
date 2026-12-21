import Conjectures.GrinshpanSourceBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Compare the reciprocal coefficients along a radial chain with the
coefficients for the constant driving direction. The integral form of
the transport equations and the two endpoint identities are inputs. -/

namespace Grinshpan.Flow
open Finset PowerSeries MeasureTheory
noncomputable section

/-- Right hand side of the reciprocal coefficient equation in Section 1.
The first term comes from the pole, and the constant term of the
reciprocal drops out on differentiation. -/
def reciprocalRate (q : ℕ → ℝ → ℂ) (d : ℝ → ℂ) (j : ℕ) (x : ℝ) :=
  ((2 * (1-x)^(j-1) : ℝ) : ℂ) * d x ^ j +
    ∑ i ∈ Ico 2 j, ((2 * ((i-1:ℕ):ℝ) * (1-x)^(j-i-1) : ℝ) : ℂ) * d x ^ (j-i) * q i x

def koebeRate (Q : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  2 * (1-x)^(j-1) +
    ∑ i ∈ Ico 2 j, 2 * ((i-1:ℕ):ℝ) * (1-x)^(j-i-1) * Q i x

variable {d : ℝ → ℂ} {q : ℕ → ℝ → ℂ} {Q : ℕ → ℝ → ℝ} {j : ℕ} {x : ℝ}

theorem reciprocalRate_bound (hx : x ≤ 1) (hd : ‖d x‖ = 1)
    (hi : ∀ i ∈ Ico 2 j, ‖q i x‖ ≤ Q i x) :
    ‖reciprocalRate q d j x‖ ≤ koebeRate Q j x := by
  have hs := sub_nonneg.mpr hx
  rw [reciprocalRate,koebeRate]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),norm_pow,hd,one_pow,mul_one]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i h => ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_pow,hd,one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left (hi i h) (by positivity)

/-- Positive-index coefficients, integrated from the initial map at x=0. -/
structure Transport (q : ℕ → ℝ → ℂ) (d : ℝ → ℂ) (Q : ℕ → ℝ → ℝ) : Prop where
  unit : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 → ‖d t‖ = 1
  actual : ∀ j, 0 < j → ∀ x ∈ Set.Icc (0:ℝ) 1, q j x = ∫ t in (0:ℝ)..x, reciprocalRate q d j t
  reference : ∀ j, 0 < j → ∀ x ∈ Set.Icc (0:ℝ) 1, Q j x = ∫ t in (0:ℝ)..x, koebeRate Q j t
  integrable : ∀ j, 0 < j → IntervalIntegrable (koebeRate Q j) volume 0 1

theorem Transport.compare (h : Transport q d Q) (hj : 0 < j) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖q j x‖ ≤ Q j x := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    rw [h.actual j hj x hx,h.reference j hj x hx]
    apply intervalIntegral.norm_integral_le_of_norm_le hx.1
    · filter_upwards [h.unit] with t ht htx
      have ht1 := htx.2.trans hx.2
      apply reciprocalRate_bound ht1 (ht ⟨htx.1,ht1⟩)
      intro i hi
      obtain ⟨ha,hb⟩ := mem_Ico.mp hi
      exact ih i hb (by omega) ⟨htx.1.le,ht1⟩
    · exact (h.integrable j hj).mono_set (by
        rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl hx.2)

variable {A l : ℂ} {H E : PowerSeries ℂ}

/-- Here the two reciprocal series are X(2A + E) and X(2 + Hᴷ).
The missing constant coefficient of E is separated from the linear term. -/
theorem Transport.reciprocal (h : Transport q d Q) (hE : constantCoeff E = 0)
    (he : ∀ n, q (n+1) 1 = coeff n (C (2*A) + E))
    (hk : ∀ n, Q (n+1) 1 = coeff n (C 2 + positiveInverse)) :
    ‖A‖ ≤ 1 ∧ Major E positiveInverse := by
  have hi (n : ℕ) := h.compare (Nat.succ_pos n) (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  simp_rw [he,hk,map_add,coeff_C] at hi
  constructor
  · have ha := hi 0
    simp [hE, positiveInverse] at ha
    linarith
  · intro n
    cases n with
    | zero => simp [hE,positiveInverse]
    | succ n => simpa using hi (n+1)

theorem Transport.source {p : ℕ} (h : Transport q d Q) (hp : 3 ≤ p) (hl : ‖l‖ = 1)
    (hr : H = X + X * (C (2*A) + E) * H) (hE : constantCoeff E = 0)
    (he : ∀ n, q (n+1) 1 = coeff n (C (2*A) + E))
    (hk : ∀ n, Q (n+1) 1 = coeff n (C 2 + positiveInverse)) :
    Source p l (sourceCoeff l H p) A := by
  obtain ⟨ha,hm⟩ := h.reciprocal hE he hk
  exact source_bound hp ha hl hr hm

end
end Grinshpan.Flow
