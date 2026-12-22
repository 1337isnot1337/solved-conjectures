import Conjectures.CagePrimeProduct
import Conjectures.MooreRootsTerms

/-! Transfer the residual inequality, moments and absolute product
to eigenvalues divided by the square root of the branching degree. -/

namespace MooreGap.Cage.Prime
open Finset Spectrum
noncomputable section

variable {t z : ℝ}

theorem scaled (ht : 0 < t) (sq : t^2 = z) (j : ℕ) (x : ℝ) :
    Roots.P z j x = t^j * Roots.p j (x/t) := by
  have h := Roots.scale t (x/t) j
  rwa [mul_div_cancel₀ _ ht.ne',sq] at h

theorem scaled_residual (ht : 0 < t) (sq : t^2 = z) {d x b : ℝ} {m : ℕ}
    (h : |(d+x) * Roots.P z m x| ≤ b) :
    |(d/t+x/t) * Roots.p m (x/t)| ≤ b / t^(m+1) := by
  rw [le_div_iff₀ (pow_pos ht _),← abs_of_pos (pow_pos ht (m+1)),← abs_mul]
  rw [scaled ht sq m x] at h
  rw [← add_div,pow_succ]
  convert h using 2
  field_simp

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d m : ℕ}

theorem scaled_moment (hg : Graph.Data G d m) (h : (G.adjMatrix ℝ).IsHermitian)
    (ht : 0 < t) (sq : t^2 = (d:ℝ)-1) (j : ℕ) (le : j ≤ m) :
    ∑ i, Roots.p j (h.eigenvalues i/t) =
      (Fintype.card V:ℝ) * (if Even j then (t⁻¹)^j else 0) := by
  have hm := moment hg h j le
  simp only [scaled ht sq,← mul_sum] at hm
  apply mul_left_cancel₀ (pow_pos ht j).ne'
  rw [hm]
  by_cases e : Even j
  · rw [ite_eq_left e,ite_eq_left e,inv_pow,mul_left_comm, mul_inv_cancel₀ (pow_pos ht j).ne']
  · simp [e]

theorem scaled_product (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (h : (G.adjMatrix ℝ).IsHermitian) (ht : 0 < t) (sq : t^2 = (d:ℝ)-1) :
    1 ≤ ∏ v ∈ univ.filter (fun v => Roots.p 256 (h.eigenvalues v/t) ≠ 0),
      |((d:ℝ)-1)^128 * Roots.p 256 (h.eigenvalues v/t)| := by
  have hp : t^256 = ((d:ℝ)-1)^128 := by rw [← sq,← pow_mul]
  have nz : ((d:ℝ)-1)^128 ≠ 0 := hp ▸ (pow_pos ht 256).ne'
  have hq := raw_product hd reg h 256
  simpa only [scaled ht sq,hp,ne_eq,mul_eq_zero,nz,false_or] using hq

end
end MooreGap.Cage.Prime
