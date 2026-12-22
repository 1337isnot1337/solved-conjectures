import Conjectures.CageAllBasic
import Conjectures.CageLogBound
import Conjectures.MooreJointMatrix
import Conjectures.MooreKernelTrace
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Spectral integrality products and outlier bounds for the all-girths proof
(`results/bermond-bollobas-cages/all-girths/PROOF.md`, Sections 2, 4, 5).

The products include every index, with multiplicities. In the bivariate result the
second matrix must act diagonally on the specified eigenvectors of the first matrix.
The pair products omit zero differences. For the squared version this also omits
pairs of opposite eigenvalues. -/

namespace MooreGap.Cage.All
open Finset Matrix Spectrum Polynomial
open scoped Kronecker
noncomputable section

section Integrality

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Evaluating a finite integer linear combination of monomials `A^a * E^b` on two
integral matrices `(A, E)` produces an integral matrix whose eigenvalues in a joint
orthonormal eigenbasis are the corresponding polynomial values `F(x i, y i)`. -/
def evalBivarMatrix (A E : Matrix V V ℝ) (coeffs : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) :
    Matrix V V ℝ :=
  ∑ ab ∈ coeffs, (c ab : ℝ) • (A ^ ab.1 * E ^ ab.2)

def evalBivarScalar (x y : ℝ) (coeffs : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) : ℝ :=
  ∑ ab ∈ coeffs, (c ab : ℝ) * (x ^ ab.1 * y ^ ab.2)

private theorem mat_pow_integ {B : Matrix V V ℝ}
    (hB : ∀ u v, ∃ k : ℤ, B u v = (k : ℝ)) (n : ℕ) :
    ∀ u v, ∃ k : ℤ, (B ^ n) u v = (k : ℝ) := by
  choose g hg using hB
  let Bz : Matrix V V ℤ := Matrix.of g
  have hmap : Bz.map (Int.castRingHom ℝ) = B := by
    ext u v; exact (hg u v).symm
  intro u v
  refine ⟨(Bz ^ n) u v, ?_⟩
  have := congrArg (fun M : Matrix V V ℝ => M u v) (Matrix.map_pow Bz (Int.castRingHom ℝ) n)
  rw [hmap] at this
  exact this.symm

omit [DecidableEq V] in
private theorem mat_mul_integ {B C : Matrix V V ℝ}
    (hB : ∀ u v, ∃ k : ℤ, B u v = (k : ℝ))
    (hC : ∀ u v, ∃ k : ℤ, C u v = (k : ℝ)) :
    ∀ u v, ∃ k : ℤ, (B * C) u v = (k : ℝ) := by
  choose g hg using hB
  choose f hf using hC
  intro u v
  refine ⟨∑ w, g u w * f w v, ?_⟩
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hg, hf]

theorem evalBivarMatrix_integ {A E : Matrix V V ℝ}
    (hA : ∀ u v, ∃ k : ℤ, A u v = (k : ℝ))
    (hE : ∀ u v, ∃ k : ℤ, E u v = (k : ℝ))
    (coeffs : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (u v : V) :
    ∃ k : ℤ, evalBivarMatrix A E coeffs c u v = (k : ℝ) := by
  have hterm : ∀ ab ∈ coeffs, ∃ k : ℤ, ((c ab : ℝ) • (A ^ ab.1 * E ^ ab.2)) u v = (k : ℝ) := by
    intro ab _
    obtain ⟨m, hm⟩ := mat_mul_integ (mat_pow_integ hA ab.1) (mat_pow_integ hE ab.2) u v
    refine ⟨c ab * m, ?_⟩
    simp [Matrix.smul_apply, smul_eq_mul, hm]
  classical
  choose k hk using hterm
  refine ⟨∑ ab ∈ coeffs.attach, k ab.1 ab.2, ?_⟩
  simp only [evalBivarMatrix, Matrix.sum_apply, Int.cast_sum]
  rw [← Finset.sum_attach coeffs]
  exact Finset.sum_congr rfl fun ab _ => hk ab.1 ab.2

private theorem mulVec_pow {B : Matrix V V ℝ} {v : V → ℝ} {eig : ℝ}
    (hv : B *ᵥ v = eig • v) (n : ℕ) : (B ^ n) *ᵥ v = (eig ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]

/-- Section 4 exact-incidence integer product: if `(A, E)` are integral real symmetric
matrices simultaneously diagonalized in the eigenbasis of `A` with eigenvalue pairs
`(x i, y i)`, then for any bivariate integer polynomial `F`, the product of `|F(x i, y i)|`
over all indices where `F(x i, y i) ≠ 0` is at least `1`. -/
theorem bivar_nonzero_product {A E : Matrix V V ℝ}
    (hA_herm : A.IsHermitian)
    (hA_int : ∀ u v, ∃ k : ℤ, A u v = (k : ℝ))
    (hE_int : ∀ u v, ∃ k : ℤ, E u v = (k : ℝ))
    {y : V → ℝ}
    (hE_ev : ∀ i, E *ᵥ column hA_herm i = y i • column hA_herm i)
    (coeffs : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) :
    let f := fun i => evalBivarScalar (hA_herm.eigenvalues i) (y i) coeffs c
    1 ≤ ∏ i ∈ univ.filter (fun i => f i ≠ 0), |f i| := by
  let B := evalBivarMatrix A E coeffs c
  have ev : ∀ i, B *ᵥ column hA_herm i =
      evalBivarScalar (hA_herm.eigenvalues i) (y i) coeffs c • column hA_herm i := by
    intro i
    simp only [B, evalBivarMatrix, evalBivarScalar, Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mulVec_pow (hE_ev i) ab.2,
      Matrix.mulVec_smul, mulVec_pow (eigen hA_herm i) ab.1, smul_smul, smul_smul,
      mul_comm ((hA_herm.eigenvalues i) ^ ab.1), mul_assoc]
  obtain ⟨U, he, _, u⟩ := Joint.conjugate hA_herm ev
  obtain ⟨q, hq⟩ := Kernel.map_charpoly (evalBivarMatrix_integ hA_int hE_int coeffs c)
  refine Kernel.nonzero_product _ (q := q) ?_
  rw [hq]
  change B.charpoly = _
  rw [he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, u, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- The two tensor factors are diagonal in the product eigenbasis. The nonzero
eigenvalues of the Kronecker difference therefore give an integer product. -/
theorem joint_pair_product {A B : Matrix V V ℝ} {x : V → ℝ}
    (hA : B.IsHermitian) (hA_int : ∀ u v, ∃ k : ℤ, A u v = (k : ℝ))
    (ev : ∀ i, A *ᵥ column hA i = x i • column hA i) :
    1 ≤ ∏ p ∈ univ.filter (fun p : V × V => x p.1 - x p.2 ≠ 0), |x p.1 - x p.2| := by
  let I : Matrix V V ℝ := 1
  let K : Matrix (V × V) (V × V) ℝ := (A ⊗ₖ I) - (I ⊗ₖ A)
  have hK_int : ∀ p q : V × V, ∃ k : ℤ, K p q = (k : ℝ) := by
    intro ⟨u1, u2⟩ ⟨v1, v2⟩
    obtain ⟨a1, ha1⟩ := hA_int u1 v1
    obtain ⟨a2, ha2⟩ := hA_int u2 v2
    refine ⟨a1 * (if u2 = v2 then 1 else 0) - (if u1 = v1 then 1 else 0) * a2, ?_⟩
    simp only [K, I, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ha1, ha2]
    split_ifs <;> push_cast <;> ring
  -- Conjugate `K` by `U ⊗ₖ U` where `U = hA.eigenvectorUnitary`
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hAU : A * U = U * Matrix.diagonal x := by
    ext v i
    rw [Matrix.mul_diagonal, mul_comm (U v i)]
    exact congrFun (ev i) v
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self _
  let W : Matrix (V × V) (V × V) ℝ := U ⊗ₖ U
  let Wstar : Matrix (V × V) (V × V) ℝ := star U ⊗ₖ star U
  have hWstarW : Wstar * W = 1 := by
    simp only [W, Wstar, ← Matrix.mul_kronecker_mul, hUstarU, Matrix.one_kronecker_one]
  let diff : V × V → ℝ := fun p => x p.1 - x p.2
  have hdiag : K = W * Matrix.diagonal diff * Wstar := by
    have h1 : A = U * Matrix.diagonal x * star U := by
      rw [← hAU, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have h2 : I = U * 1 * star U := by simp [I, hUU]
    have hstep1 : A ⊗ₖ I = W * (Matrix.diagonal x ⊗ₖ 1) * Wstar := by
      conv_lhs => rw [h1, h2]
      simp only [W, Wstar, ← Matrix.mul_kronecker_mul]
    have hstep2 : I ⊗ₖ A = W * (1 ⊗ₖ Matrix.diagonal x) * Wstar := by
      conv_lhs => rw [h1, h2]
      simp only [W, Wstar, ← Matrix.mul_kronecker_mul]
    have hsub : (Matrix.diagonal x ⊗ₖ (1 : Matrix V V ℝ)) -
        ((1 : Matrix V V ℝ) ⊗ₖ Matrix.diagonal x) = Matrix.diagonal diff := by
      ext ⟨u1, u2⟩ ⟨v1, v2⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        Matrix.one_apply, diff, Prod.mk.injEq]
      by_cases h12 : u1 = v1 <;> by_cases h22 : u2 = v2 <;> simp [h12, h22]
    change (A ⊗ₖ I) - (I ⊗ₖ A) = _
    rw [hstep1, hstep2, ← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
  obtain ⟨q, hq⟩ := Kernel.map_charpoly hK_int
  refine Kernel.nonzero_product diff (q := q) ?_
  rw [hq, hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWstarW, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- Product over all ordered pairs with different eigenvalues. -/
theorem pair_diff_product_ge_one {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (hA_int : ∀ u v, ∃ k : ℤ, A u v = (k : ℝ)) :
    let x := hA.eigenvalues
    1 ≤ ∏ p ∈ univ.filter (fun p : V × V => x p.1 - x p.2 ≠ 0), |x p.1 - x p.2| := by
  exact joint_pair_product hA hA_int (eigen hA)

/-- Applying the same argument to the square keeps the original eigenvalue indexing. -/
theorem square_pair_diff_product_ge_one {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (hA_int : ∀ u v, ∃ k : ℤ, A u v = (k : ℝ)) :
    let x := hA.eigenvalues
    1 ≤ ∏ p ∈ univ.filter (fun p : V × V => x p.1 ^ 2 - x p.2 ^ 2 ≠ 0),
      |x p.1 ^ 2 - x p.2 ^ 2| := by
  exact joint_pair_product (x := fun i => hA.eigenvalues i ^ 2) hA (mat_pow_integ hA_int 2)
    (fun i => mulVec_pow (eigen hA i) 2)

end Integrality

section Outliers

/-- Scaled outlier lower bound (Section 2): for `|x| ≥ 2√z` with `z > 0`,
`|P_s(z, x)| ≥ (s + 1) * z^(s/2)`. -/
theorem outside_P_lower {z x : ℝ} (hz : 0 < z) (hx : 2 * Real.sqrt z ≤ |x|) (s : ℕ) :
    ((s : ℝ) + 1) * (Real.sqrt z) ^ s ≤ |Roots.P z s x| := by
  let t := Real.sqrt z
  have ht : 0 < t := Real.sqrt_pos.mpr hz
  have hsq : t ^ 2 = z := Real.sq_sqrt hz.le
  have hy : 2 ≤ |x / t| := by
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]
    exact hx
  have hscale : Roots.P z s x = t ^ s * Roots.p s (x / t) := by
    induction s using Nat.twoStepInduction with
    | zero => simp [Roots.P_zero, Roots.p_zero]
    | one =>
      simp only [Roots.P_one, Roots.p_one, pow_one]
      exact (mul_div_cancel₀ x ht.ne').symm
    | more n ih0 ih1 =>
      rw [Roots.P_step, Roots.p_step, ih1, ih0, ← hsq]
      field_simp [ht.ne']
      ring
  have hout := Log.outside hy s
  rw [hscale, abs_mul, abs_of_pos (pow_pos ht s), mul_comm]
  exact mul_le_mul_of_nonneg_left hout (pow_nonneg ht.le s)

/-- Ratio bound outside the spectrum: for `|x| ≥ 2` and `s ≥ 1`, `|p (s-1) x| ≤ |p s x|`. -/
theorem outside_p_mono {x : ℝ} (hx : 2 ≤ |x|) :
    ∀ s : ℕ, |Roots.p s x| ≤ |Roots.p (s + 1) x| := by
  -- Induct on the stronger lower bound for the difference.
  suffices h : ∀ s : ℕ, 1 + |Roots.p s x| ≤ |Roots.p (s + 1) x| by
    intro s; linarith [h s]
  intro s
  induction s with
  | zero =>
    norm_num [Roots.p_zero, Roots.p_one]; exact hx
  | succ n ih =>
    rw [Roots.p_step]
    have htri := abs_sub_abs_le_abs_sub (x * Roots.p (n + 1) x) (Roots.p n x)
    rw [abs_mul] at htri
    have hmul : 2 * |Roots.p (n + 1) x| ≤ |x| * |Roots.p (n + 1) x| :=
      mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    linarith

/-- For `|x| ≥ 2√z` with `z ≥ 2` and `s ≥ 1`, `|P_s(z, x) + b * P_{s-1}(z, x)|`
is bounded below by `(1 - |b| / √z) * (s + 1) * (√z)^s`. -/
theorem outside_F_lower {z x b : ℝ} (hz : 2 ≤ z) (hx : 2 * Real.sqrt z ≤ |x|)
    {s : ℕ} (hs : 1 ≤ s) :
    (1 - |b| / Real.sqrt z) * (((s : ℝ) + 1) * (Real.sqrt z) ^ s) ≤
      |Roots.P z s x + b * Roots.P z (s - 1) x| := by
  let t := Real.sqrt z
  have hz0 : 0 < z := by linarith
  have ht : 0 < t := Real.sqrt_pos.mpr hz0
  have hsq : t ^ 2 = z := Real.sq_sqrt hz0.le
  have hy : 2 ≤ |x / t| := by
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]
    exact hx
  have hscale : ∀ k, Roots.P z k x = t ^ k * Roots.p k (x / t) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [Roots.P_zero, Roots.p_zero]
    | one =>
      simp only [Roots.P_one, Roots.p_one, pow_one]
      exact (mul_div_cancel₀ x ht.ne').symm
    | more n ih0 ih1 =>
      rw [Roots.P_step, Roots.p_step, ih1, ih0, ← hsq]
      field_simp [ht.ne']
      ring
  have hmono : |Roots.p (s - 1) (x / t)| ≤ |Roots.p s (x / t)| := by
    simpa [Nat.sub_add_cancel hs] using outside_p_mono hy (s - 1)
  have hPs : ((s : ℝ) + 1) * t ^ s ≤ |Roots.P z s x| := outside_P_lower hz0 hx s
  have hratio : |Roots.P z (s - 1) x| ≤ |Roots.P z s x| / t := by
    rw [hscale (s - 1), hscale s, abs_mul, abs_mul, abs_of_pos (pow_pos ht _),
      abs_of_pos (pow_pos ht _), le_div_iff₀ ht, mul_assoc, mul_comm _ t, ← mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hs]
    exact mul_le_mul_of_nonneg_left hmono (pow_nonneg ht.le s)
  have htri : |Roots.P z s x| - |b| * |Roots.P z (s - 1) x| ≤
      |Roots.P z s x + b * Roots.P z (s - 1) x| := by
    have h1 := abs_sub_abs_le_abs_sub (Roots.P z s x) (-(b * Roots.P z (s - 1) x))
    simpa [sub_neg_eq_add, abs_neg, abs_mul] using h1
  have h2 : (1 - |b| / t) * |Roots.P z s x| ≤ |Roots.P z s x| - |b| * |Roots.P z (s - 1) x| := by
    rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hratio (abs_nonneg b)]
  by_cases hsign : 0 ≤ 1 - |b| / t
  · exact (mul_le_mul_of_nonneg_left hPs hsign).trans (h2.trans htri)
  · have hneg : (1 - |b| / t) * (((s : ℝ) + 1) * t ^ s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (by positivity)
    exact hneg.trans (abs_nonneg _)

end Outliers

end
end MooreGap.Cage.All
