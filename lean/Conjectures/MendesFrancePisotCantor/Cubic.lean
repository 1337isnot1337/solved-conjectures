import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The cubic Pisot bases

This file contains the definitions of the target statement and the first section of the
arithmetic note `ANGLES.md` of `results/mendes-france-pisot-cantor`: for integers `a, b, p`
satisfying a few explicit inequalities, the polynomial `X^3 - a X^2 + b X - p` is irreducible
over `ℚ`, has exactly one real root `α`, this root satisfies `max p (a - 1) < α < a`, and the
two other complex roots have modulus `√(p / α) < 1`.  Thus `α` is a cubic Pisot number.
-/

namespace MendesFrancePisotCantor

open Polynomial

noncomputable section

/-- A cubic Pisot number: a real algebraic integer `α > 1` whose minimal polynomial over `ℚ`
has degree three and whose other complex roots have modulus less than one.  (Same definition
as `Prove2MePisotCantor.CubicPisot`.) -/
def CubicPisot (a : ℝ) : Prop :=
  1 < a ∧ IsIntegral ℤ a ∧ (minpoly ℚ a).natDegree = 3 ∧
  ∀ z : ℂ, (minpoly ℚ a).eval₂ (algebraMap ℚ ℂ) z = 0 → z ≠ (a : ℂ) → ‖z‖ < 1

/-- `x` lies in the two-digit Cantor set of ratio `1/a`:
`x = (a - 1) * ∑_{i ≥ 0} e_i a^{-(i+1)}` with digits `e_i ∈ {0, 1}`. -/
def TwoDigit (a x : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ i, e i = 0 ∨ e i = 1) ∧
    x = (a - 1) * ∑' i : ℕ, e i / a ^ (i + 1)

/-- The cubic `X^3 - a X^2 + b X - p` over `ℤ`. -/
def cubicPoly (a b p : ℤ) : ℤ[X] := X ^ 3 - C a * X ^ 2 + C b * X - C p

/-- The real cubic function `x ↦ x^3 - a x^2 + b x - p`. -/
def cubicFun (a b p : ℤ) (x : ℝ) : ℝ := x ^ 3 - a * x ^ 2 + b * x - p

/-- The explicit inequalities on `(a, b, p)` used for the cubic family. -/
structure Admissible (a b p : ℤ) : Prop where
  one_le_b : 1 ≤ b
  b_add_one_lt : b + 1 < a
  two_le_p : 2 ≤ p
  sq_add_lt : p ^ 2 + b < a * p + 1
  lt_four_mul : a < 4 * p

variable {a b p : ℤ}

lemma cubicPoly_monic (a b p : ℤ) : (cubicPoly a b p).Monic := by
  unfold cubicPoly; monicity!

lemma cubicPoly_natDegree (a b p : ℤ) : (cubicPoly a b p).natDegree = 3 := by
  unfold cubicPoly; compute_degree!

lemma aeval_cubicPoly {A : Type*} [CommRing A] (x : A) :
    aeval x (cubicPoly a b p) = x ^ 3 - (a : A) * x ^ 2 + (b : A) * x - (p : A) := by
  simp [cubicPoly]

lemma Admissible.p_lt_a (h : Admissible a b p) : p < a := by
  have := h.sq_add_lt; have := h.one_le_b; have := h.two_le_p
  by_contra hc; push Not at hc; nlinarith

/-- The real root of the cubic and its location. -/
lemma Admissible.exists_root (h : Admissible a b p) :
    ∃ α : ℝ, cubicFun a b p α = 0 ∧ (p : ℝ) < α ∧ (a : ℝ) - 1 < α ∧ α < a := by
  have hpa := h.p_lt_a
  set lo : ℝ := max (p : ℝ) ((a : ℝ) - 1)
  have hlo : lo < a := max_lt (by exact_mod_cast hpa) (by linarith)
  have hcont : ContinuousOn (cubicFun a b p) (Set.Icc lo a) := by
    unfold cubicFun; fun_prop
  have hneg : cubicFun a b p lo < 0 := by
    rcases max_choice (p : ℝ) ((a : ℝ) - 1) with hm | hm <;> simp only [lo, hm] <;>
      unfold cubicFun
    · have h1 : (p : ℝ) ^ 2 + b < a * p + 1 := by exact_mod_cast h.sq_add_lt
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
      nlinarith
    · have h1 : (b : ℝ) + 1 < a := by exact_mod_cast h.b_add_one_lt
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
      have h3 : (1 : ℝ) ≤ b := by exact_mod_cast h.one_le_b
      nlinarith
  have hpos : 0 < cubicFun a b p a := by
    unfold cubicFun
    have h1 : (p : ℝ) < a := by exact_mod_cast hpa
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast h.one_le_b
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
    nlinarith
  obtain ⟨α, ⟨hα1, hα2⟩, hα⟩ := intermediate_value_Ioo hlo.le hcont ⟨hneg, hpos⟩
  exact ⟨α, hα, lt_of_le_of_lt (le_max_left _ _) hα1, lt_of_le_of_lt (le_max_right _ _) hα1, hα2⟩

/-- Factorization of the cubic over `ℂ` at a real root `α`. -/
lemma factor {α : ℝ} (hα0 : α ≠ 0) (hα : cubicFun a b p α = 0) (z : ℂ) :
    z ^ 3 - (a : ℂ) * z ^ 2 + (b : ℂ) * z - (p : ℂ) =
      (z - α) * (z ^ 2 + ((α : ℂ) - a) * z + (p : ℂ) / α) := by
  have hα0' : (α : ℂ) ≠ 0 := by exact_mod_cast hα0
  have hαc : (α : ℂ) ^ 3 - a * α ^ 2 + b * α - p = 0 := by
    unfold cubicFun at hα; exact_mod_cast hα
  have hd : (p : ℂ) / α = α ^ 2 - a * α + b := by
    rw [div_eq_iff hα0']; linear_combination -hαc
  rw [hd]; linear_combination hαc

/-- A real quadratic with negative discriminant has no real roots. -/
lemma quad_ne_zero {c d x : ℝ} (hcd : c ^ 2 < 4 * d) : x ^ 2 + c * x + d ≠ 0 := by
  nlinarith [sq_nonneg (2 * x + c)]

/-- At the real root `α` of an admissible cubic the quadratic cofactor
`X^2 + (α - a) X + p / α` has negative discriminant. -/
lemma Admissible.disc {α : ℝ} (h : Admissible a b p) (hp : (p : ℝ) < α) (ha1 : (a : ℝ) - 1 < α)
    (ha : α < a) : ((α : ℝ) - a) ^ 2 < 4 * (p / α) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
  have h4 : (a : ℝ) < 4 * p := by exact_mod_cast h.lt_four_mul
  have hα0 : 0 < α := by linarith
  have : (1 : ℝ) < 4 * (p / α) := by
    rw [← mul_div_assoc]; exact (one_lt_div hα0).mpr (by linarith)
  nlinarith

lemma Admissible.real_root_unique {α x : ℝ} (h : Admissible a b p) (hα : cubicFun a b p α = 0)
    (hp : (p : ℝ) < α) (ha1 : (a : ℝ) - 1 < α) (ha : α < a) (hx : cubicFun a b p x = 0) :
    x = α := by
  have hα0 : α ≠ 0 := by have : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
                         linarith
  by_contra hne
  have hf := factor hα0 hα (x : ℂ)
  have hx' : (x : ℂ) ^ 3 - (a : ℂ) * x ^ 2 + (b : ℂ) * x - (p : ℂ) = 0 := by
    unfold cubicFun at hx; exact_mod_cast hx
  rw [hx'] at hf
  have h1 : (x : ℂ) - α ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have h2 := (mul_eq_zero.mp hf.symm).resolve_left h1
  have h3 : x ^ 2 + (α - a) * x + p / α = 0 := by exact_mod_cast h2
  exact quad_ne_zero (h.disc hp ha1 ha) h3

lemma Admissible.complex_root_norm {α : ℝ} (h : Admissible a b p) (hα : cubicFun a b p α = 0)
    (hp : (p : ℝ) < α) (ha1 : (a : ℝ) - 1 < α) (ha : α < a) (z : ℂ)
    (hz : z ^ 3 - (a : ℂ) * z ^ 2 + (b : ℂ) * z - (p : ℂ) = 0) (hzα : z ≠ α) :
    ‖z‖ ^ 2 = p / α := by
  have hα0 : α ≠ 0 := by have : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
                         linarith
  have hf := factor hα0 hα z
  rw [hz] at hf
  have h2 := (mul_eq_zero.mp hf.symm).resolve_left (sub_ne_zero.mpr hzα)
  set c : ℝ := α - a
  set d : ℝ := p / α
  have hd := h.disc hp ha1 ha
  have h2' : z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 := by
    simp only [c, d]; push_cast; exact h2
  have hre := congrArg Complex.re h2'
  have him := congrArg Complex.im h2'
  simp [sq] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hy : z.im ≠ 0 := by
    intro hy0
    rw [hy0] at hre
    exact quad_ne_zero (x := z.re) hd (by nlinarith)
  have hx : z.re = -c / 2 := by
    have : z.im * (2 * z.re + c) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hy
    linarith
  rw [hx] at hre
  nlinarith

/-- The cubic `X^3 - a X^2 + b X - p` with admissible coefficients is irreducible over `ℚ`, and
its real root is a cubic Pisot number in `(max p (a-1), a)`, with minimal polynomial the cubic. -/
theorem Admissible.cubicPisot (h : Admissible a b p) :
    ∃ α : ℝ, cubicFun a b p α = 0 ∧ (p : ℝ) < α ∧ (a : ℝ) - 1 < α ∧ α < a ∧
      minpoly ℚ α = (cubicPoly a b p).map (Int.castRingHom ℚ) ∧ CubicPisot α := by
  obtain ⟨α, hα, hp, ha1, ha⟩ := h.exists_root
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le_p
  have hirr : Irreducible ((cubicPoly a b p).map (Int.castRingHom ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _), cubicPoly_natDegree]
      decide
    · intro q hq
      have hq' : aeval q (cubicPoly a b p) = 0 := by
        rw [aeval_cubicPoly]
        have : eval q ((cubicPoly a b p).map (Int.castRingHom ℚ)) =
            q ^ 3 - (a : ℚ) * q ^ 2 + (b : ℚ) * q - (p : ℚ) := by simp [cubicPoly]
        rw [← this]; exact hq
      obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic (cubicPoly_monic a b p) hq'
      rw [aeval_cubicPoly] at hq'
      have hmR : cubicFun a b p (m : ℝ) = 0 := by
        have hm' : q = (m : ℚ) := by rw [← hm]; simp
        rw [hm'] at hq'
        unfold cubicFun; exact_mod_cast hq'
      have := h.real_root_unique hα hp ha1 ha hmR
      have h5 : (a : ℝ) - 1 < m := this ▸ ha1
      have h6 : (m : ℝ) < a := this ▸ ha
      have h5' : a - 1 < m := by exact_mod_cast h5
      have h6' : m < a := by exact_mod_cast h6
      omega
  have haeval : aeval α ((cubicPoly a b p).map (Int.castRingHom ℚ)) = 0 := by
    unfold cubicFun at hα; simpa [cubicPoly] using hα
  have hmin : minpoly ℚ α = (cubicPoly a b p).map (Int.castRingHom ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval ((cubicPoly_monic a b p).map _)).symm
  refine ⟨α, hα, hp, ha1, ha, hmin, by linarith, ?_, ?_, ?_⟩
  · exact ⟨cubicPoly a b p, cubicPoly_monic a b p, by
      rw [← aeval_def, aeval_cubicPoly]; unfold cubicFun at hα; exact_mod_cast hα⟩
  · rw [hmin, natDegree_map_eq_of_injective (RingHom.injective_int _), cubicPoly_natDegree]
  · intro z hz hzα
    have hz' : z ^ 3 - (a : ℂ) * z ^ 2 + (b : ℂ) * z - (p : ℂ) = 0 := by
      rw [hmin, eval₂_map,
        show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ from
          Subsingleton.elim _ _, ← aeval_def, aeval_cubicPoly] at hz
      exact hz
    have hn := h.complex_root_norm hα hp ha1 ha z hz' hzα
    have hlt : (p : ℝ) / α < 1 := (div_lt_one (by linarith)).mpr hp
    nlinarith [norm_nonneg z]

end

end MendesFrancePisotCantor
