import Conjectures.GorensteinFourSI.Special
import Conjectures.GorensteinFourSI.Multiplier
import Conjectures.GorensteinFourSI.Locus

/-!
# General linear forms over the ground field

The rank of a general linear form over the ground field on a space of forms is the rank of the
generic linear form. Together with the slow growth under the quadrics of a linear form this gives
many fixed forms that are killed by the generic linear form.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

variable {K : Type*} [Field K] {Φ : Fun (Fin 4) K} {e : ℕ}

theorem X_eq_sum_phi (a : Fin 4) : (X a : Sf K) = ∑ k, (gmat K)⁻¹ a k • phi K (X k) := by
  simp only [phi_X, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_det_gmat K),
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem lift_X_mul (Φ : Fun (Fin 4) K) (c : Fin 4) (a b : MvPolynomial (Fin 4) K) :
    lift Φ (X c * phi K a * phi K b) =
      ∑ k, (gmat K)⁻¹ c k * algebraMap K (Fr K) (Φ (X k * a * b)) := by
  rw [X_eq_sum_phi, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, ← map_mul, ← map_mul, lift_phi, smul_eq_mul]

theorem linForm_mul (Φ : Fun (Fin 4) K) (l : Fin 4 → K) (a b : MvPolynomial (Fin 4) K) :
    Φ (linForm l * a * b) = ∑ k, l k * Φ (X k * a * b) := by
  rw [linForm, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The rank of the generic linear form is at most the rank of a general linear form. -/
theorem exists_rank_le (hΦ : Φ ∈ Form (Fin 4) K e) {n m : ℕ} (h : 1 + n + m = e)
    {M : Submodule K (MvPolynomial (Fin 4) K)} (hM : M ≤ Pol (Fin 4) K n) :
    ∃ Q : MvPolynomial (Fin 4) K, Q ≠ 0 ∧ ∀ l, eval l Q ≠ 0 →
      finrank (Fr K) (((span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))).map
        (LinearMap.mulLeft (Fr K) (X 3))).map (quo (gen Φ))) ≤
      finrank K ((M.map (LinearMap.mulLeft K (linForm l))).map (quo (kerIdeal Φ))) := by
  classical
  have hsp : span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K))) ≤ Pol (Fin 4) (Fr K) n := by
    rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact phi_mem_pol (hM hu)
  have : FiniteDimensional (Fr K) (span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))) :=
    finiteDimensional_of_le hsp
  have : FiniteDimensional K M := finiteDimensional_of_le hM
  obtain ⟨v, u, hv, hu, hdet⟩ := exists_minor_of_rank (lift_mem hΦ) h
    (A := phi K '' (M : Set (MvPolynomial (Fin 4) K))) rfl (Y := X 3)
    (by rintro _ ⟨f, hf, rfl⟩; exact mul_mem_pol (isHomogeneous_X _ 3) (phi_mem_pol (hM hf)))
    (pol_eq_span_phi m).symm
  choose a ha hav using hv
  choose b hb hbu using hu
  let N : Matrix _ _ (MvPolynomial (Fin 4) K) :=
    Matrix.of fun j k => ∑ t, X t * C (Φ (X t * a j * b k))
  refine ⟨N.det, ?_, fun l hl => ?_⟩
  · intro h0
    refine hdet ?_
    have h1 : (Matrix.of fun j k => lift Φ (X 3 * v j * u k)) =
        (aeval ((gmat K)⁻¹ 3) : MvPolynomial (Fin 4) K →ₐ[K] Fr K).toRingHom.mapMatrix N := by
      ext j k
      rw [Matrix.of_apply, ← hav, ← hbu, lift_X_mul]
      change _ = aeval ((gmat K)⁻¹ 3) (∑ t, X t * C (Φ (X t * a j * b k)))
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul (aeval ((gmat K)⁻¹ 3)), aeval_X, aeval_C]
    rw [h1, ← RingHom.map_det, h0, map_zero]
  · refine le_rank_of_minor (v := a) (u := b) ha ?_
    have h1 : (Matrix.of fun j k => Φ (linForm l * a j * b k)) = (eval l).mapMatrix N := by
      ext j k
      rw [Matrix.of_apply, linForm_mul]
      change _ = eval l (∑ t, X t * C (Φ (X t * a j * b k)))
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul (eval l), eval_X, eval_C]
    rw [h1, ← RingHom.map_det]
    exact hl

/-- The rank of a linear form over the ground field is at most the rank of the generic linear
form. -/
theorem rank_le_generic (hΦ : Φ ∈ Form (Fin 4) K e) {n m : ℕ} (h : 1 + n + m = e)
    {M : Submodule K (MvPolynomial (Fin 4) K)} (hM : M ≤ Pol (Fin 4) K n) {l : Fin 4 → K}
    (hl : l 0 ≠ 0) :
    finrank K ((M.map (LinearMap.mulLeft K (linForm l))).map (quo (kerIdeal Φ))) ≤
      finrank (Fr K) (((span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))).map
        (LinearMap.mulLeft (Fr K) (X 3))).map (quo (gen Φ))) := by
  classical
  have hsp : span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K))) ≤ Pol (Fin 4) (Fr K) n := by
    rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact phi_mem_pol (hM hu)
  have : FiniteDimensional (Fr K) (span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))) :=
    finiteDimensional_of_le hsp
  have : FiniteDimensional K M := finiteDimensional_of_le hM
  obtain ⟨a, b, ha, hb, hdet⟩ := exists_minor_of_rank hΦ h
    (A := (M : Set (MvPolynomial (Fin 4) K))) (span_eq M) (Y := linForm l)
    (fun f hf => mul_mem_pol (linForm_mem l) (hM hf)) (span_eq (Pol (Fin 4) K m))
  refine le_rank_of_minor (v := fun j => phi K (a j)) (u := fun j => phi K (b j))
    (fun j => subset_span ⟨_, ha j, rfl⟩) ?_
  -- an invertible matrix whose last row is the given form
  obtain ⟨R, hR, hRl⟩ : ∃ R : Matrix (Fin 4) (Fin 4) K, R.det ≠ 0 ∧ R 3 = l := by
    refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; l 0, l 1, l 2, l 3], ?_, ?_⟩
    · rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, hl]
    · ext k
      fin_cases k <;> rfl
  let G := Matrix.mvPolynomialX (Fin 4) (Fin 4) K
  let N : Matrix (Fin _) (Fin _) (Par K) :=
    Matrix.of fun j k => ∑ t, G.adjugate 3 t * C (Φ (X t * a j * b k))
  have h1 : (eval fun p : Fin 4 × Fin 4 => R.adjugate p.1 p.2).mapMatrix N =
      R.det ^ 2 • Matrix.of fun j k => Φ (linForm l * a j * b k) := by
    ext j k
    rw [Matrix.smul_apply, Matrix.of_apply, linForm_mul]
    change eval (fun p : Fin 4 × Fin 4 => R.adjugate p.1 p.2)
      (∑ t, G.adjugate 3 t * C (Φ (X t * a j * b k))) = _
    rw [map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul (eval _), eval_adjugate, eval_C, hRl]
    ring
  have h2 : N.det ≠ 0 := by
    intro h0
    have h3 := congrArg Matrix.det h1
    rw [← RingHom.map_det, h0, map_zero, Matrix.det_smul] at h3
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hR)) hdet h3.symm
  have h3 : (algebraMap (Par K) (Fr K)).mapMatrix N =
      (gmat K).det • Matrix.of fun j k => lift Φ (X 3 * phi K (a j) * phi K (b k)) := by
    ext j k
    rw [Matrix.smul_apply, Matrix.of_apply, lift_X_mul, smul_eq_mul, Finset.mul_sum]
    change algebraMap (Par K) (Fr K) (∑ t, G.adjugate 3 t * C (Φ (X t * a j * b k))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h4 : algebraMap (Par K) (Fr K) (G.adjugate 3 t) = (gmat K).det * (gmat K)⁻¹ 3 t := by
      have h5 : algebraMap (Par K) (Fr K) (G.adjugate 3 t) = (gmat K).adjugate 3 t := by
        rw [gmat, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
        rfl
      rw [h5, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_det_gmat K), one_mul]
    rw [map_mul (algebraMap (Par K) (Fr K)), h4, mul_assoc]
    rfl
  intro h0
  have h4 := congrArg Matrix.det h3
  rw [← RingHom.map_det, Matrix.det_smul, h0, mul_zero] at h4
  exact h2 ((map_eq_zero_iff _ (IsFractionRing.injective (Par K) (Fr K))).1 h4)

/-- Forms that are independent modulo the ideal stay independent in the generic frame. -/
theorem finrank_quo_le_generic (hΦ : Φ ∈ Form (Fin 4) K e) {n m : ℕ} (h : n + m = e)
    {M : Submodule K (MvPolynomial (Fin 4) K)} (hM : M ≤ Pol (Fin 4) K n) :
    finrank K (M.map (quo (kerIdeal Φ))) ≤
      finrank (Fr K) ((span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))).map
        (quo (gen Φ))) := by
  classical
  have hsp : span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K))) ≤ Pol (Fin 4) (Fr K) n := by
    rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact phi_mem_pol (hM hu)
  have : FiniteDimensional (Fr K) (span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))) :=
    finiteDimensional_of_le hsp
  have : FiniteDimensional K M := finiteDimensional_of_le hM
  have hone : ∀ {F : Type _} [Field F] (W : Submodule F (MvPolynomial (Fin 4) F)),
      W.map (LinearMap.mulLeft F 1) = W := by
    intro F _ W
    rw [LinearMap.mulLeft_one, Submodule.map_id]
  have key : finrank K ((M.map (LinearMap.mulLeft K 1)).map (quo (kerIdeal Φ))) ≤
      finrank (Fr K) (((span (Fr K) (phi K '' (M : Set (MvPolynomial (Fin 4) K)))).map
        (LinearMap.mulLeft (Fr K) 1)).map (quo (gen Φ))) := ?_
  · rwa [hone, hone] at key
  obtain ⟨a, b, ha, hb, hdet⟩ := exists_minor_of_rank hΦ h
    (A := (M : Set (MvPolynomial (Fin 4) K))) (span_eq M) (Y := 1)
    (fun f hf => by rw [one_mul]; exact hM hf) (span_eq (Pol (Fin 4) K m))
  refine le_rank_of_minor (v := fun j => phi K (a j)) (u := fun j => phi K (b j))
    (fun j => subset_span ⟨_, ha j, rfl⟩) ?_
  have h1 : (Matrix.of fun j k => lift Φ (1 * phi K (a j) * phi K (b k))) =
      (algebraMap K (Fr K)).mapMatrix (Matrix.of fun j k => Φ (1 * a j * b k)) := by
    ext j k
    rw [Matrix.of_apply, one_mul, ← map_mul, lift_phi, ← one_mul (a j)]
    rfl
  rw [h1, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (algebraMap K (Fr K)).injective).2 hdet

end GorensteinFourSI
