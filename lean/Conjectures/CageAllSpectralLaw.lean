import Conjectures.MooreRootsBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Kesten–McKay spectral density `g(θ)`, its algebraic form `G(x)`, strict monotonicity
in `x^2` (Section 4 conjugacy), and exact tridiagonal interpolation norm and orthogonality
identities (Section 3 of `results/bermond-bollobas-cages/all-girths/PROOF.md`). -/

namespace MooreGap.Cage.All
open Finset Real
noncomputable section

/-- Kesten–McKay angular spectral density `g(θ) = 2 d z sin²θ / ((z - 1)² + 4 z sin²θ)`. -/
def kmDensity (d : ℕ) (θ : ℝ) : ℝ :=
  let z : ℝ := (d : ℝ) - 1
  2 * (d : ℝ) * z * (Real.sin θ) ^ 2 / ((z - 1) ^ 2 + 4 * z * (Real.sin θ) ^ 2)

/-- Algebraic form `G(x) = d (4 z - x²) / (2 (d² - x²))` satisfying `G(2√z cos θ) = g(θ)`. -/
def kmAlg (d : ℕ) (x : ℝ) : ℝ :=
  let z : ℝ := (d : ℝ) - 1
  (d : ℝ) * (4 * z - x ^ 2) / (2 * ((d : ℝ) ^ 2 - x ^ 2))

theorem kmAlg_eq_kmDensity {d : ℕ} (hd : 3 ≤ d) (θ : ℝ) :
    kmAlg d (2 * Real.sqrt ((d : ℝ) - 1) * Real.cos θ) = kmDensity d θ := by
  have hz : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hz.le
  simp only [kmAlg, kmDensity]
  have hcos : (2 * Real.sqrt ((d : ℝ) - 1) * Real.cos θ) ^ 2 =
      4 * ((d : ℝ) - 1) * (1 - Real.sin θ ^ 2) := by
    rw [mul_pow, mul_pow, hsq, Real.cos_sq']
    ring
  rw [hcos]
  have hden : ((d : ℝ) - 1 - 1) ^ 2 + 4 * ((d : ℝ) - 1) * Real.sin θ ^ 2 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg (Real.sin θ)]
  have hden2 : 2 * ((d : ℝ) ^ 2 - 4 * ((d : ℝ) - 1) * (1 - Real.sin θ ^ 2)) =
      2 * (((d : ℝ) - 1 - 1) ^ 2 + 4 * ((d : ℝ) - 1) * Real.sin θ ^ 2) := by ring
  rw [hden2]
  field_simp [hden]
  ring

theorem kmDensity_nonneg {d : ℕ} (hd : 3 ≤ d) (θ : ℝ) : 0 ≤ kmDensity d θ := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hz : 0 < (d : ℝ) - 1 := by linarith
  unfold kmDensity
  apply div_nonneg
  · positivity
  · nlinarith [sq_nonneg (Real.sin θ)]

theorem kmDensity_pos {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    0 < kmDensity d θ := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hz : 0 < (d : ℝ) - 1 := by linarith
  unfold kmDensity
  apply div_pos
  · have : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hs
    positivity
  · nlinarith [sq_nonneg (Real.sin θ)]

/-- `G(x)` as a function of `u = x²` is strictly decreasing on `[0, 4(d-1)]` for `d ≥ 3`
(Section 4 conjugacy: `G(x) - G(x') → 0` implies `x² - (x')² → 0`). -/
theorem kmAlg_strictAnti_sq {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hx : x ^ 2 ≤ 4 * ((d : ℝ) - 1)) (hy : y ^ 2 ≤ 4 * ((d : ℝ) - 1))
    (hlt : x ^ 2 < y ^ 2) : kmAlg d y < kmAlg d x := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdx : 0 < (d : ℝ) ^ 2 - x ^ 2 := by nlinarith
  have hdy : 0 < (d : ℝ) ^ 2 - y ^ 2 := by nlinarith
  simp only [kmAlg]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hpos : 0 < 2 * (d : ℝ) * ((d : ℝ) - 2)^2 * (y^2 - x^2) :=
    mul_pos (mul_pos (by positivity) (sq_pos_of_pos (by linarith))) (by linarith)
  linarith only [hpos]

/-- Explicit quantitative Lipschitz inverse of `kmAlg` in `x²`:
for `x², y² ≤ 4(d-1)`, `|x² - y²| ≤ 2 d⁴ / (d (d - 2)²) * |G(x) - G(y)|`. -/
theorem sq_sub_le_kmAlg_sub {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hx : x ^ 2 ≤ 4 * ((d : ℝ) - 1)) (hy : y ^ 2 ≤ 4 * ((d : ℝ) - 1)) :
    (d : ℝ) * ((d : ℝ) - 2) ^ 2 * |x ^ 2 - y ^ 2| ≤
      2 * (d : ℝ) ^ 4 * |kmAlg d x - kmAlg d y| := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdx : 0 < (d : ℝ) ^ 2 - x ^ 2 := by nlinarith
  have hdy : 0 < (d : ℝ) ^ 2 - y ^ 2 := by nlinarith
  have hdiff : kmAlg d x - kmAlg d y =
      (d : ℝ) * ((d : ℝ) - 2) ^ 2 * (y ^ 2 - x ^ 2) /
        (2 * ((d : ℝ) ^ 2 - x ^ 2) * ((d : ℝ) ^ 2 - y ^ 2)) := by
    simp only [kmAlg]
    field_simp [hdx.ne', hdy.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < d),
    abs_of_pos (by nlinarith : (0 : ℝ) < ((d : ℝ) - 2) ^ 2),
    abs_of_pos (by nlinarith : (0 : ℝ) < 2 * ((d : ℝ) ^ 2 - x ^ 2) * ((d : ℝ) ^ 2 - y ^ 2)),
    abs_sub_comm (y ^ 2) (x ^ 2)]
  have hprod : 2 * ((d : ℝ) ^ 2 - x ^ 2) * ((d : ℝ) ^ 2 - y ^ 2) ≤ 2 * (d : ℝ) ^ 4 := by
    have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy0 : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ (by nlinarith)]
  calc
    (d : ℝ) * ((d : ℝ) - 2) ^ 2 * |x ^ 2 - y ^ 2| *
        (2 * ((d : ℝ) ^ 2 - x ^ 2) * ((d : ℝ) ^ 2 - y ^ 2))
      ≤ (d : ℝ) * ((d : ℝ) - 2) ^ 2 * |x ^ 2 - y ^ 2| * (2 * (d : ℝ) ^ 4) := by
        apply mul_le_mul_of_nonneg_left hprod
        positivity
    _ = 2 * (d : ℝ) ^ 4 * ((d : ℝ) * ((d : ℝ) - 2) ^ 2 * |x ^ 2 - y ^ 2|) := by ring

/-- Exact trigonometric sum for the Section 3 interpolation normalization `D_i sin² θ_i`:
`∑_{j=0}^{s-1} sin²((j+1) θ) = s/2 - sin(s θ) cos((s+1) θ) / (2 sin θ)`. -/
theorem sum_sin_sq_eq {θ : ℝ} (hs : Real.sin θ ≠ 0) (s : ℕ) :
    ∑ j ∈ range s, Real.sin (((j : ℝ) + 1) * θ) ^ 2 =
      (s : ℝ) / 2 - Real.sin ((s : ℝ) * θ) * Real.cos (((s : ℝ) + 1) * θ) / (2 * Real.sin θ) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hs
    rw [Nat.cast_succ]
    field_simp [h2]
    -- Reduce to elementary trig identity:
    -- `sin((n+1)θ) * (2 sin((n+1)θ) sin θ) = sin θ + sin(nθ) cos((n+1)θ) - sin((n+1)θ) cos((n+2)θ)`
    have hstep1 : Real.sin (((n : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1 + 1) * θ) -
        Real.sin ((n : ℝ) * θ) * Real.cos (((n : ℝ) + 1) * θ) =
        Real.sin θ * (1 - 2 * Real.sin (((n : ℝ) + 1) * θ) ^ 2) := by
      have hA : ((n : ℝ) + 1 + 1) * θ = ((n : ℝ) + 1) * θ + θ := by ring
      have hB : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
      rw [hA, hB, Real.cos_add, Real.sin_sub]
      linear_combination Real.sin θ * Real.sin_sq_add_cos_sq (((n : ℝ) + 1) * θ)
    rw [mul_comm ((n : ℝ) + 1) θ, mul_comm ((n : ℝ) + 1 + 1) θ] at hstep1
    linarith only [hstep1]

/-- Christoffel–Darboux identity for the path polynomials `p_j(x) = P_j(1, x)`:
`(x - y) * ∑_{j=0}^{s-1} p_j(x) p_j(y) = p_s(x) p_{s-1}(y) - p_{s-1}(x) p_s(y)` for `s ≥ 1`. -/
theorem christoffel_darboux (x y : ℝ) (s : ℕ) :
    (x - y) * ∑ j ∈ range (s + 1), Roots.p j x * Roots.p j y =
      Roots.p (s + 1) x * Roots.p s y - Roots.p s x * Roots.p (s + 1) y := by
  induction s with
  | zero =>
    simp [Roots.p_zero, Roots.p_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Roots.p_step n x, Roots.p_step n y]
    ring

/-- Orthogonality of the Section 3 tridiagonal eigenvectors at any two distinct roots `x ≠ y`
of `p_s(t) + c * p_{s-1}(t) = 0` (`s ≥ 1`, `c = b / √z`). -/
theorem tridiag_orthog {x y c : ℝ} {s : ℕ} (hs : 1 ≤ s) (hne : x ≠ y)
    (hx : Roots.p s x + c * Roots.p (s - 1) x = 0)
    (hy : Roots.p s y + c * Roots.p (s - 1) y = 0) :
    ∑ j ∈ range s, Roots.p j x * Roots.p j y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hcd := christoffel_darboux x y m
  change Roots.p (m+1) x + c * Roots.p m x = 0 at hx
  change Roots.p (m+1) y + c * Roots.p m y = 0 at hy
  have hpx : Roots.p (m + 1) x = -c * Roots.p m x := by linarith
  have hpy : Roots.p (m + 1) y = -c * Roots.p m y := by linarith
  rw [hpx, hpy] at hcd
  have hzero : (x - y) * ∑ j ∈ range (m + 1), Roots.p j x * Roots.p j y = 0 := by
    linarith
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end
end MooreGap.Cage.All
