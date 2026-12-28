import Conjectures.BapatGurvitsStability

/-!
# Determinants of random transversals of a family in balanced position

`sum_sq_det_ge` is inequality (2) of the written proof.  It applies the lower bound for mixed
discriminants (Gurvits's theorem), which `BapatGurvitsStability.exponential_bound` proves in a
slightly stronger form.  `sq_det_le_one` is Hadamard's inequality for unit vectors.
-/

namespace PachSelectionConstant

open Matrix Finset BapatGurvitsStability
open scoped ComplexOrder

/-- Hadamard's inequality for unit row vectors. -/
theorem sq_det_le_one {D : ℕ} (U : Matrix (Fin D) (Fin D) ℝ) (hU : ∀ i, U i ⬝ᵥ U i = 1) :
    U.det ^ 2 ≤ 1 := by
  have hP : (U * Uᴴ).PosSemidef := posSemidef_self_mul_conjTranspose U
  have h1 : U.det ^ 2 = ∏ i, hP.1.eigenvalues i := by
    have := hP.1.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, star_trivial] at this
    rw [sq, this]; simp
  have h2 : ∑ i, hP.1.eigenvalues i = D := by
    have := hP.1.trace_eq_sum_eigenvalues
    have e : (U * Uᴴ).trace = D := by
      have : ∀ i, (U * Uᴴ) i i = 1 := fun i => by
        rw [← hU i, mul_apply]; simp [dotProduct]
      exact (Finset.sum_congr rfl fun i _ => this i).trans (by simp)
    rw [e] at this
    simpa using this.symm
  rw [h1]
  calc ∏ i, hP.1.eigenvalues i ≤ ∏ i, Real.exp (hP.1.eigenvalues i - 1) :=
        Finset.prod_le_prod₀ (fun i _ => hP.eigenvalues_nonneg i) fun i _ => by
          have := Real.add_one_le_exp (hP.1.eigenvalues i - 1); linarith
    _ = 1 := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, h2]; simp

/-- The mixed discriminant of sums of rank-one matrices, up to the scalar `w`. -/
theorem mixed_rankOne {D n : ℕ} (w : ℂ) (u : Fin D → Fin n → Fin D → ℂ) :
    mixed (fun i => ∑ k, w • vecMulVec (u i k) (u i k)) =
      w ^ D * ∑ g : Fin D → Fin n, (Matrix.of fun i => u i (g i)).det ^ 2 := by
  classical
  have h1 : (pencil fun i => ∑ k, w • vecMulVec (u i k) (u i k)) = fun a =>
      ∑ q : Fin D × Fin n, (MvPolynomial.X q.1 * MvPolynomial.C (w * u q.1 q.2 a)) •
        fun b => (MvPolynomial.C (u q.1 q.2 b) : MvPolynomial (Fin D) ℂ) := by
    funext a b
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [pencil, of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, map_sum,
      Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : (pencil fun i => ∑ k, w • vecMulVec (u i k) (u i k)).det =
      ∑ f : Fin D → Fin D × Fin n, MvPolynomial.monomial (∑ a, Finsupp.single (f a).1 1)
        ((∏ a, (w * u (f a).1 (f a).2 a)) * (Matrix.of fun a => u (f a).1 (f a).2).det) := by
    rw [h1]
    change (detRowAlternating : (Fin D → MvPolynomial (Fin D) ℂ) [⋀^Fin D]→ₗ[_] _) _ = _
    rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    have h3 : (detRowAlternating : (Fin D → MvPolynomial (Fin D) ℂ) [⋀^Fin D]→ₗ[_] _)
        (fun a b => (MvPolynomial.C (u (f a).1 (f a).2 b) : MvPolynomial (Fin D) ℂ)) =
        MvPolynomial.C (Matrix.of fun a => u (f a).1 (f a).2).det := by
      rw [RingHom.map_det]; rfl
    have h4 : ∏ a, (MvPolynomial.X (f a).1 * MvPolynomial.C (w * u (f a).1 (f a).2 a)) =
        (MvPolynomial.monomial (∑ a, Finsupp.single (f a).1 1)
          (∏ a, (w * u (f a).1 (f a).2 a)) : MvPolynomial (Fin D) ℂ) := by
      rw [MvPolynomial.monomial_sum_prod]
      exact Finset.prod_congr rfl fun a _ => by
        rw [mul_comm, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rw [AlternatingMap.coe_multilinearMap, h3, h4, mul_comm, MvPolynomial.C_mul_monomial, mul_comm]
  rw [mixed_eq, h2, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, sum_single_eq_ones]
  rw [← Finset.sum_filter]
  have h4 : ∀ g : Fin D → Fin n, w ^ D * (Matrix.of fun i => u i (g i)).det ^ 2 =
      ∑ σ : Equiv.Perm (Fin D), (∏ a, (w * u (σ a) (g (σ a)) a)) *
        (Matrix.of fun a => u (σ a) (g (σ a))).det := by
    intro g
    have h5 : ∀ σ : Equiv.Perm (Fin D), (Matrix.of fun a => u (σ a) (g (σ a))).det =
        Equiv.Perm.sign σ * (Matrix.of fun i => u i (g i)).det := fun σ =>
      det_permute σ (Matrix.of fun i => u i (g i))
    simp_rw [h5, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [sq, ← mul_assoc]
    nth_rewrite 1 [det_apply']
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [of_apply]
    ring
  rw [Finset.mul_sum]
  simp_rw [h4]
  rw [← Fintype.sum_prod_type' (fun (g : Fin D → Fin n) (σ : Equiv.Perm (Fin D)) =>
    (∏ a, (w * u (σ a) (g (σ a)) a)) * (Matrix.of fun a => u (σ a) (g (σ a))).det)]
  symm
  refine Finset.sum_bij (fun q _ => fun a => (q.2 a, q.1 (q.2 a))) (fun q _ => ?_)
    (fun q _ q' _ h => ?_) (fun f hf => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2.bijective⟩
  · have h6 : q.2 = q'.2 := Equiv.ext fun a => congrArg Prod.fst (congrFun h a)
    refine Prod.ext (funext fun i => ?_) h6
    have := congrArg Prod.snd (congrFun h (q.2.symm i))
    simp only [← h6, Equiv.apply_symm_apply] at this
    exact this
  · have hb := (Finset.mem_filter.1 hf).2
    let σ := Equiv.ofBijective _ hb
    refine ⟨(fun i => (f (σ.symm i)).2, σ), Finset.mem_univ _, funext fun a => ?_⟩
    refine Prod.ext rfl ?_
    simp

theorem sum_sq_det_ge {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n) (u : Fin D → Fin n → Fin D → ℝ)
    (hunit : ∀ i k, u i k ⬝ᵥ u i k = 1)
    (hs : ∑ i, ∑ k, vecMulVec (u i k) (u i k) = (n : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) :
    Real.exp (-D) * (n : ℝ) ^ D ≤ ∑ g : Fin D → Fin n, (Matrix.of fun i => u i (g i)).det ^ 2 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let v : Fin D → Fin n → Fin D → ℂ := fun i k a => (u i k a : ℂ)
  let A : Fin D → Matrix (Fin D) (Fin D) ℂ := fun i =>
    ∑ k, ((n : ℂ)⁻¹) • vecMulVec (v i k) (v i k)
  have h := (exponential_bound D hD A (fun i => by
      refine posSemidef_sum _ fun k _ => PosSemidef.smul ?_ ?_
      · have := posSemidef_vecMulVec_self_star (v i k)
        have e : star (v i k) = v i k := by funext a; simp [v]
        rwa [e] at this
      · have : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this]
        exact_mod_cast (inv_pos.2 hnR).le) (fun i => by
      simp only [A, trace_sum, trace_smul, trace_vecMulVec]
      have : ∀ k, v i k ⬝ᵥ v i k = 1 := fun k => by
        have := hunit i k
        simp only [dotProduct, v] at this ⊢
        exact_mod_cast this
      simp [this, hn']) (by
      ext a b
      have := congrFun (congrFun hs a) b
      simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp only [A, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, v,
        ← Finset.mul_sum]
      rw [inv_mul_eq_iff_eq_mul₀ hn']
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) this
      push_cast at h2
      rw [h2]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab])).2
  have e : mixed A = ((((n : ℝ) ^ D)⁻¹ *
      ∑ g : Fin D → Fin n, (Matrix.of fun i => u i (g i)).det ^ 2 : ℝ) : ℂ) := by
    rw [mixed_rankOne]
    push_cast
    rw [inv_pow]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    exact ((Complex.ofRealHom).map_det (Matrix.of fun i => u i (g i))).symm
  rw [e, Complex.ofReal_re] at h
  have h1 : (1 : ℝ) ≤ Real.exp (varianceSum A / 50) := by
    refine Real.one_le_exp (div_nonneg ?_ (by norm_num))
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  have h2 : Real.exp (-D) ≤ (D.factorial : ℝ) / (D : ℝ) ^ D := by
    have h3 := Real.pow_div_factorial_le_exp (D : ℝ) (by positivity) D
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) h3
  have h4 : Real.exp (-D) ≤ ((n : ℝ) ^ D)⁻¹ *
      ∑ g : Fin D → Fin n, (Matrix.of fun i => u i (g i)).det ^ 2 :=
    h2.trans ((le_mul_of_one_le_right (by positivity) h1).trans h)
  rwa [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h4

end PachSelectionConstant
