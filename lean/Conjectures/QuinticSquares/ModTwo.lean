import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The repeated factor

Section 2 of the written proof, the criterion for an even discriminant, and the remark on
square-free reductions.
-/

namespace QuinticSquares

open Polynomial Module

section Charpoly

/-- If a polynomial annihilates a matrix, its characteristic polynomial divides a power of
that polynomial. -/
theorem charpoly_dvd_pow {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (q : R[X]) (hq : aeval M q = 0) : M.charpoly ∣ q ^ Fintype.card n := by
  obtain ⟨Q, hQ⟩ : (X - C X : R[X][X]) ∣ q.map C - C q := by
    have := Polynomial.sub_dvd_eval_sub (X : R[X][X]) (C X) ((q.map C).map C)
    have e1 : ((q.map C).map C).eval (X : R[X][X]) = q.map C := by
      rw [eval_map, eval₂_C_X]
    have e2 : ((q.map C).map C).eval (C X : R[X][X]) = C q := by
      rw [eval_map, eval₂_map, ← hom_eval₂, eval₂_C_X]
    rw [e1, e2] at this
    exact this
  let φ : R[X][X] →ₐ[R[X]] Matrix n n R[X] := aeval (M.map C)
  have h1 : φ (q.map C) = 0 := by
    have : (C : R →+* R[X]).mapMatrix (aeval M q) = aeval (M.map C) (q.map C) := by
      rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      congr 1
      ext r i j
      simp [Matrix.algebraMap_matrix_apply]
      split_ifs <;> simp
    simp only [φ]
    rw [← this, hq, map_zero]
  have h2 : φ (X - C X) = - M.charmatrix := by
    simp only [φ, map_sub, aeval_X, aeval_C, Matrix.charmatrix]
    rw [neg_sub]; rfl
  have h3 : φ (C q) = Matrix.scalar n q := by simp only [φ, aeval_C]; rfl
  have h4 := congrArg φ hQ
  rw [map_sub, h1, h3, map_mul, h2, zero_sub] at h4
  have h5 := congrArg Matrix.det h4
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_neg, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at h5
  have h6 : q ^ Fintype.card n = M.charpoly * (φ Q).det := by
    have hs : ((-1 : R[X]) ^ Fintype.card n) * (-1) ^ Fintype.card n = 1 := by
      rw [← mul_pow]; simp
    calc q ^ Fintype.card n = ((-1 : R[X]) ^ Fintype.card n) *
        ((-1) ^ Fintype.card n * q ^ Fintype.card n) := by rw [← mul_assoc, hs, one_mul]
      _ = _ := by rw [h5, ← mul_assoc, ← mul_assoc, hs, one_mul]; rfl
  exact ⟨_, h6⟩

theorem natDegree_pos_of_monic_irreducible {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f) :
    0 < f.natDegree := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · exact absurd (by rw [eq_one_of_monic_natDegree_zero hf h]; exact isUnit_one) hirr.not_isUnit
  · exact h

/-- An integral matrix of order `kd` annihilated by an irreducible monic polynomial `f` of
degree `d` has characteristic polynomial `f ^ k`. -/
theorem charpoly_eq_pow {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f) {n : Type*}
    [Fintype n] [DecidableEq n] (k : ℕ) (hn : Fintype.card n = k * f.natDegree)
    (M : Matrix n n ℤ) (hM : aeval M f = 0) : M.charpoly = f ^ k := by
  have h1 := charpoly_dvd_pow M f hM
  obtain ⟨l, -, hl⟩ := (dvd_prime_pow hirr.prime _).1 h1
  have h2 : M.charpoly = f ^ l :=
    eq_of_monic_of_associated M.charpoly_monic (hf.pow l) hl
  have h3 := congrArg natDegree h2
  rw [M.charpoly_natDegree_eq_dim, hn, hf.natDegree_pow] at h3
  have hpos := natDegree_pos_of_monic_irreducible hf hirr
  rw [h2, Nat.eq_of_mul_eq_mul_right hpos h3]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem end_charpoly_dvd_pow (T : End K V) (q : K[X]) (hq : aeval T q = 0) :
    T.charpoly ∣ q ^ finrank K V := by
  let b := Module.finBasis K V
  have h := charpoly_dvd_pow (LinearMap.toMatrix b b T) q (by
    have h1 : LinearMap.toMatrix b b T = LinearMap.toMatrixAlgEquiv b T := rfl
    rw [h1, show aeval (LinearMap.toMatrixAlgEquiv b T) q =
      (LinearMap.toMatrixAlgEquiv b) (aeval T q) from
        aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom T q, hq, map_zero])
  rwa [LinearMap.charpoly_toMatrix, Fintype.card_fin] at h

/-- An irreducible factor of the characteristic polynomial has a nonzero kernel. -/
theorem exists_mem_ker (T : End K V) {g : K[X]} (hg : Irreducible g) (h : g ∣ T.charpoly) :
    ∃ v ≠ 0, aeval T g v = 0 := by
  have h1 : g ∣ minpoly K T :=
    hg.prime.dvd_of_dvd_pow (h.trans (end_charpoly_dvd_pow T _ (minpoly.aeval K T)))
  obtain ⟨q, hq⟩ := h1
  by_contra hcon
  push Not at hcon
  have h2 : aeval T q = 0 := by
    ext v
    by_contra hv
    apply hcon _ hv
    rw [← Module.End.mul_apply, ← map_mul, ← hq, minpoly.aeval]; rfl
  have h3 : minpoly K T ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  have h4 := minpoly.dvd K T h2
  have h5 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact h3 hq
  have h6 := natDegree_le_of_dvd h4 h5
  have h7 : g ≠ 0 := hg.ne_zero
  rw [hq, natDegree_mul h7 h5] at h6
  have := hg.natDegree_pos
  omega

theorem dvd_charpoly (T : End K V) {g : K[X]} (hg : Irreducible g) {v : V} (hv : v ≠ 0)
    (h : aeval T g v = 0) : g ∣ T.charpoly := by
  by_contra hcon
  obtain ⟨a, b, hab⟩ := (hg.coprime_iff_not_dvd).2 hcon
  apply hv
  have h1 := congrArg (fun p ↦ aeval T p v) hab
  simpa [h, LinearMap.aeval_self_charpoly] using h1.symm

/-- The characteristic polynomial is multiplicative on an invariant subspace and quotient. -/
theorem charpoly_eq_mul (W : Submodule K V) (e : End K V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  let bW := Module.finBasis K W
  let bQ := Module.finBasis K (V ⧸ W)
  let b := Basis.sumQuot bW bQ
  let A := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix _ _ K := Matrix.of fun i l ↦
    (b.repr (e (b (Sum.inr l)))) (Sum.inl i)
  let D := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, ← LinearMap.charpoly_toMatrix _ bW,
      ← LinearMap.charpoly_toMatrix _ bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply Basis.sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

end Charpoly

section Discriminant

/-- A monic integral polynomial of positive degree has even discriminant exactly when its
reduction modulo two is not square-free. -/
theorem two_dvd_discr_iff {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    (2 : ℤ) ∣ f.discr ↔ ¬ Squarefree (f.map (Int.castRingHom (ZMod 2))) := by
  rw [← PerfectField.separable_iff_squarefree, separable_def, derivative_map]
  have hdeg : (f.map (Int.castRingHom (ZMod 2))).natDegree = f.natDegree :=
    hf.natDegree_map _
  have h1 := resultant_deriv (natDegree_pos_iff_degree_pos.1 hd)
  rw [hf.leadingCoeff, mul_one] at h1
  have h2 := resultant_map_map f (derivative f) f.natDegree (f.natDegree - 1)
    (Int.castRingHom (ZMod 2))
  have hle : ((derivative f).map (Int.castRingHom (ZMod 2))).natDegree ≤ f.natDegree - 1 :=
    natDegree_map_le.trans (natDegree_derivative_le f)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have h3 := resultant_add_right_deg (f.map (Int.castRingHom (ZMod 2)))
    ((derivative f).map (Int.castRingHom (ZMod 2))) f.natDegree _ k le_rfl
  rw [← hk, h2, h1] at h3
  have hc : (f.map (Int.castRingHom (ZMod 2))).coeff f.natDegree = 1 := by
    rw [coeff_map, hf.coeff_natDegree, map_one]
  rw [hc, one_pow, one_mul] at h3
  have h4 : IsCoprime (f.map (Int.castRingHom (ZMod 2)))
      ((derivative f).map (Int.castRingHom (ZMod 2))) ↔
      ((f.discr : ℤ) : ZMod 2) ≠ 0 := by
    rw [← isUnit_resultant_iff_isCoprime (hf.map _), hdeg, ← h3, isUnit_iff_ne_zero]
    simp
  rw [h4, not_not]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm

end Discriminant

section Isotropic

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (T : End (ZMod 2) V)

theorem aeval_selfAdj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R) (T : End R M)
    (hT : ∀ x y, β (T x) y = β x (T y)) (p : R[X]) (x y : M) :
    β (aeval T p x) y = β x (aeval T p y) := by
  induction p using Polynomial.induction_on' generalizing x y with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    have : ∀ n : ℕ, ∀ x y, β ((T ^ n) x) y = β x ((T ^ n) y) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro x y; rw [pow_succ, Module.End.mul_apply, ih, hT,
          ← Module.End.mul_apply, ← pow_succ']; rw [pow_succ]
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.smul_apply, this]

theorem aeval_intertwine {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (π : M →ₗ[R] N) (T : End R M) (S : End R N)
    (h : ∀ x, π (T x) = S (π x)) (p : R[X]) (x : M) :
    π (aeval T p x) = aeval S p (π x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    have : ∀ n : ℕ, ∀ x, π ((T ^ n) x) = (S ^ n) (π x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro x; rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ',
          Module.End.mul_apply]
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, this]

/-- Section 2: a self-adjoint endomorphism over `𝔽₂` whose characteristic polynomial is not
square-free has a nonzero cyclic invariant subspace on which the form vanishes. -/
theorem exists_isotropic (hβ : ∀ x y, β x y = β y x) (hT : ∀ x y, β (T x) y = β x (T y))
    (hsq : ¬ Squarefree T.charpoly) :
    ∃ z ≠ 0, ∀ p : (ZMod 2)[X], β (aeval T p z) z = 0 := by
  have h0 : T.charpoly ≠ 0 := T.charpoly_monic.ne_zero
  obtain ⟨g, hg, hgg⟩ : ∃ g, Irreducible g ∧ g * g ∣ T.charpoly := by
    by_contra hcon
    push Not at hcon
    exact hsq ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero h0).2 hcon)
  by_cases hcase : ∃ u, aeval T g u ≠ 0 ∧ aeval T g (aeval T g u) = 0
  · obtain ⟨u, hu, hgu⟩ := hcase
    refine ⟨_, hu, fun p ↦ ?_⟩
    rw [← aeval_selfAdj β T hT g, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul,
      Module.End.mul_apply, hgu]
    simp
  push Not at hcase
  let U := LinearMap.ker (aeval T g)
  have hU : U ≤ U.comap T := by
    intro x hx
    simp only [U, Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
    have : aeval T g (T x) = T (aeval T g x) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply]
      congr 1
      have := Commute.all g X
      have := congrArg (aeval T) this.eq
      simpa using this
    rw [this, hx, map_zero]
  have hmul := charpoly_eq_mul U T hU
  have hndvd : ¬ g ∣ (U.mapQ U T hU).charpoly := by
    intro hdvd
    obtain ⟨v, hv, hgv⟩ := exists_mem_ker _ hg hdvd
    obtain ⟨x, rfl⟩ := U.mkQ_surjective v
    rw [← aeval_intertwine U.mkQ T _ (fun x ↦ rfl)] at hgv
    have h1 : aeval T g x ∈ U := by simpa using hgv
    have h2 : aeval T g x = 0 := by
      by_contra h; exact hcase x h (LinearMap.mem_ker.1 h1)
    exact hv ((Submodule.Quotient.mk_eq_zero U).2 (LinearMap.mem_ker.2 h2))
  have hsqU : g ^ 2 ∣ (T.restrict hU).charpoly :=
    hg.prime.pow_dvd_of_dvd_mul_right 2 hndvd (by rw [← hmul, pow_two]; exact hgg)
  have hdim : 2 * g.natDegree ≤ finrank (ZMod 2) U := by
    have := natDegree_le_of_dvd hsqU (LinearMap.charpoly_monic _).ne_zero
    rwa [natDegree_pow, LinearMap.charpoly_natDegree] at this
  let Φ : U →ₗ[ZMod 2] Dual (ZMod 2) (degreeLT (ZMod 2) g.natDegree) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun z ↦
          { toFun := fun p ↦ β (aeval T (p : (ZMod 2)[X]) z) z
            map_add' := by intro p q; simp
            map_smul' := by intro c p; simp }
        map_zero' := by ext p; simp
        map_add' := by
          intro z w
          ext p
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
            map_add]
          have h1 : β (aeval T (p : (ZMod 2)[X]) w) z = β (aeval T (p : (ZMod 2)[X]) z) w := by
            rw [aeval_selfAdj β T hT, hβ]
          rw [h1]
          linear_combination CharTwo.add_self_eq_zero (β (aeval T (p : (ZMod 2)[X]) z) w) }
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Subspace.dual_finrank_eq, (degreeLTEquiv (ZMod 2) g.natDegree).finrank_eq,
      finrank_fin_fun]
    have := hg.natDegree_pos
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨z, by simpa using hz0, fun p ↦ ?_⟩
  have h1 : aeval T p (z : V) = aeval T (p % g) (z : V) := by
    conv_lhs => rw [← EuclideanDomain.mod_add_div p g]
    rw [map_add, LinearMap.add_apply, mul_comm, map_mul, Module.End.mul_apply,
      LinearMap.mem_ker.1 z.2, map_zero, add_zero]
  have h2 : p % g ∈ degreeLT (ZMod 2) g.natDegree := by
    rw [mem_degreeLT, ← degree_eq_natDegree hg.ne_zero]
    exact EuclideanDomain.mod_lt p hg.ne_zero
  rw [h1]
  exact LinearMap.congr_fun (LinearMap.mem_ker.1 hz) ⟨_, h2⟩

/-- The lemma of Section 2: under the same hypotheses there is a nonzero invariant subspace
without proper nonzero invariant subspaces on which the form vanishes. -/
theorem exists_simple_isotropic (hβ : ∀ x y, β x y = β y x)
    (hT : ∀ x y, β (T x) y = β x (T y)) (hsq : ¬ Squarefree T.charpoly) :
    ∃ W : Submodule (ZMod 2) V, W ≠ ⊥ ∧ (∀ x ∈ W, T x ∈ W) ∧
      (∀ x ∈ W, ∀ y ∈ W, β x y = 0) ∧
      ∀ W' ≤ W, W' ≠ ⊥ → (∀ x ∈ W', T x ∈ W') → W' = W := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W = n ∧ W ≠ ⊥ ∧
    (∀ x ∈ W, T x ∈ W) ∧ ∀ x ∈ W, ∀ y ∈ W, β x y = 0
  have hex : ∃ n, P n := by
    obtain ⟨z, hz, hz0⟩ := exists_isotropic β T hβ hT hsq
    let ev : (ZMod 2)[X] →ₗ[ZMod 2] V := (LinearMap.applyₗ z).comp (aeval T).toLinearMap
    refine ⟨_, LinearMap.range ev, rfl, ?_, ?_, ?_⟩
    · intro h
      have h1 : ev 1 ∈ LinearMap.range ev := ⟨1, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      exact hz (by simpa [ev] using h1)
    · rintro _ ⟨p, rfl⟩
      exact ⟨X * p, by simp [ev]⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      have h1 := hz0 (q * p)
      rw [map_mul, Module.End.mul_apply, aeval_selfAdj β T hT] at h1
      exact h1
  obtain ⟨W, hW, hne, hinv, hiso⟩ := Nat.find_spec hex
  refine ⟨W, hne, hinv, hiso, fun W' hle hne' hinv' ↦ ?_⟩
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [hW]
  exact Nat.find_min' hex ⟨W', rfl, hne', hinv', fun x hx y hy ↦ hiso x (hle hx) y (hle hy)⟩

/-- Integral form of the isotropic vector: a self-adjoint endomorphism of an integral form,
annihilated by an irreducible monic polynomial of even discriminant and full degree, has a
vector `z ∉ 2M` with `G(p(A)z, z)` even for every integral polynomial `p`. -/
theorem exists_isotropic_lift {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (G : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (A : End ℤ M) (hsymG : ∀ x y, G x y = G y x)
    (hadjG : ∀ x y, G (A x) y = G x (A y)) {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    (hA : aeval A f = 0) (hdeg : finrank ℤ M = f.natDegree) (hdisc : (2 : ℤ) ∣ f.discr) :
    ∃ z : M, (¬ ∃ y, z = (2 : ℤ) • y) ∧ ∀ p : ℤ[X], (2 : ℤ) ∣ G (aeval A p z) z := by
  classical
  let ω := Module.finBasis ℤ M
  let N := LinearMap.toMatrix ω ω A
  let π : M → (Fin (finrank ℤ M) → ZMod 2) := fun x i ↦ ((ω.repr x i : ℤ) : ZMod 2)
  have hπadd : ∀ x y, π (x + y) = π x + π y := by
    intro x y; ext i; simp [π]
  have hπsmul : ∀ (n : ℤ) x, π (n • x) = (n : ZMod 2) • π x := by
    intro n x; ext i; simp [π]
  have hπsurj : Function.Surjective π := by
    intro v
    choose g hg using fun i ↦ ZMod.intCast_surjective (v i)
    refine ⟨ω.equivFun.symm g, ?_⟩
    ext i
    have : ω.repr (ω.equivFun.symm g) i = g i := by
      rw [← ω.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp only [π, this, hg]
  let T : End (ZMod 2) (Fin (finrank ℤ M) → ZMod 2) :=
    Matrix.toLin' (N.map (Int.castRingHom (ZMod 2)))
  have hT : ∀ x, π (A x) = T (π x) := by
    intro x
    ext i
    have h1 : ω.repr (A x) i = ∑ j, N i j * ω.repr x j := by
      have := congrFun (LinearMap.toMatrix_mulVec_repr ω ω A x) i
      rw [← this]; rfl
    simp only [π, h1, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rfl
  have hTp : ∀ (p : ℤ[X]) x, π (aeval A p x) =
      aeval T (p.map (Int.castRingHom (ZMod 2))) (π x) := by
    intro p x
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hπadd, hp, hq, Polynomial.map_add,
        LinearMap.add_apply]
    | monomial n m =>
      have : ∀ n : ℕ, ∀ x, π ((A ^ n) x) = (T ^ n) (π x) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => intro x; rw [pow_succ', Module.End.mul_apply, hT, ih, pow_succ',
            Module.End.mul_apply]
      rw [aeval_monomial, map_monomial, aeval_monomial, Module.End.mul_apply,
        Module.End.mul_apply, ← this, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        hπsmul, eq_intCast]
  let β : (Fin (finrank ℤ M) → ZMod 2) →ₗ[ZMod 2] (Fin (finrank ℤ M) → ZMod 2) →ₗ[ZMod 2]
      ZMod 2 := Matrix.toLinearMap₂' (ZMod 2)
      (Matrix.of fun i j ↦ ((G (ω i) (ω j) : ℤ) : ZMod 2))
  have hβ : ∀ x y, β (π x) (π y) = ((G x y : ℤ) : ZMod 2) := by
    intro x y
    have h1 : G x y = ∑ i, ∑ j, ω.repr x i * (ω.repr y j * G (ω i) (ω j)) := by
      conv_lhs => rw [← ω.sum_repr x, ← ω.sum_repr y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      try exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    simp only [β, Matrix.toLinearMap₂'_apply, smul_eq_mul, Matrix.of_apply, π]
    push_cast
    rfl
  have hsymm : ∀ x y, β x y = β y x := by
    intro x y
    obtain ⟨x, rfl⟩ := hπsurj x
    obtain ⟨y, rfl⟩ := hπsurj y
    rw [hβ, hβ, hsymG]
  have hadj : ∀ x y, β (T x) y = β x (T y) := by
    intro x y
    obtain ⟨x, rfl⟩ := hπsurj x
    obtain ⟨y, rfl⟩ := hπsurj y
    rw [← hT, ← hT, hβ, hβ, hadjG]
  have hM : N.charpoly = f := by
    have h1 : aeval N f = 0 := by
      have h2 : N = LinearMap.toMatrixAlgEquiv ω A := rfl
      rw [h2, show aeval (LinearMap.toMatrixAlgEquiv ω A) f =
        (LinearMap.toMatrixAlgEquiv ω) (aeval A f) from
          aeval_algHom_apply (LinearMap.toMatrixAlgEquiv ω).toAlgHom A f, hA, map_zero]
    have := charpoly_eq_pow hf hirr 1 (by rw [one_mul, ← hdeg, Fintype.card_fin]) N h1
    rwa [pow_one] at this
  have hsq : ¬ Squarefree T.charpoly := by
    have h1 : T.charpoly = f.map (Int.castRingHom (ZMod 2)) := by
      rw [← hM, ← Matrix.charpoly_map, ← Matrix.charpoly_toLin']
    rw [h1, ← two_dvd_discr_iff hf (natDegree_pos_of_monic_irreducible hf hirr)]
    exact hdisc
  obtain ⟨z', hz', hiso⟩ := exists_isotropic β T hsymm hadj hsq
  obtain ⟨z, rfl⟩ := hπsurj z'
  refine ⟨z, ?_, fun p ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    apply hz'
    rw [hπsmul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_smul]
  · have := hiso (p.map (Int.castRingHom (ZMod 2)))
    rw [← hTp, hβ] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this

/-- The converse remark for odd discriminants: for a nondegenerate form and a square-free
characteristic polynomial, no nonzero invariant subspace is totally isotropic. -/
theorem eq_bot_of_isotropic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (β : V →ₗ[K] V →ₗ[K] K) (T : End K V)
    (hnd : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hT : ∀ x y, β (T x) y = β x (T y)) (hsq : Squarefree T.charpoly)
    (W : Submodule K V) (hW : ∀ x ∈ W, T x ∈ W) (hiso : ∀ x ∈ W, ∀ y ∈ W, β x y = 0) :
    W = ⊥ := by
  by_contra hne
  have hW' : W ≤ W.comap T := hW
  have hpos : 0 < finrank K W := by
    have := Submodule.nontrivial_iff_ne_bot.2 hne
    exact finrank_pos
  obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor
    (a := (T.restrict hW').charpoly) (by
      intro hu
      have := natDegree_eq_zero_of_isUnit hu
      rw [LinearMap.charpoly_natDegree] at this
      omega) (LinearMap.charpoly_monic _).ne_zero
  obtain ⟨w, hw0, hw⟩ := exists_mem_ker _ hg hgd
  have hwT : aeval T g (w : V) = 0 := by
    have := aeval_intertwine W.subtype (T.restrict hW') T (fun x ↦ rfl) g w
    rw [hw, map_zero] at this
    exact this.symm
  let U : Submodule K V :=
    { carrier := {v | ∀ x ∈ W, β x v = 0}
      add_mem' := by intro a b ha hb x hx; rw [map_add, ha x hx, hb x hx, add_zero]
      zero_mem' := by intro x _; simp
      smul_mem' := by intro c v hv x hx; rw [map_smul, hv x hx, smul_zero] }
  have hU : U ≤ U.comap T := by
    intro v hv x hx
    rw [← hT]; exact hv _ (hW x hx)
  have h1 : g ∣ (T.restrict hU).charpoly := by
    let w' : U := ⟨w, fun x hx ↦ hiso x hx w w.2⟩
    refine dvd_charpoly _ hg (v := w')
      (fun h ↦ hw0 (Subtype.val_injective (congrArg (fun u : U ↦ (u : V)) h))) ?_
    apply Subtype.val_injective
    exact (aeval_intertwine U.subtype (T.restrict hU) T (fun x ↦ rfl) g w').trans hwT
  have h2 : g ∣ (U.mapQ U T hU).charpoly := by
    by_contra hcon
    have hinj : Function.Injective (aeval (U.mapQ U T hU) g) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hv0
      exact hcon (dvd_charpoly _ hg hv0 hv)
    have hsurj := LinearMap.surjective_of_injective hinj
    apply hw0
    apply Subtype.val_injective
    refine hnd _ fun y ↦ ?_
    obtain ⟨v, hv⟩ := hsurj (U.mkQ y)
    obtain ⟨x, rfl⟩ := U.mkQ_surjective v
    rw [← aeval_intertwine U.mkQ T _ (fun x ↦ rfl)] at hv
    have h3 : aeval T g x - y ∈ U := (Submodule.Quotient.eq U).1 hv
    have h4 := h3 w w.2
    rw [map_sub, ← aeval_selfAdj β T hT, hwT, map_zero, LinearMap.zero_apply, zero_sub,
      neg_eq_zero] at h4
    exact h4
  have h3 : g * g ∣ T.charpoly := by
    rw [charpoly_eq_mul U T hU]; exact mul_dvd_mul h1 h2
  exact hg.not_isUnit (hsq g h3)

end Isotropic

end QuinticSquares
