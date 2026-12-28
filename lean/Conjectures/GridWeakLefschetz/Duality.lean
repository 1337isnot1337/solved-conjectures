import Conjectures.GridWeakLefschetz.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Duality between powers of linear forms and forms with prescribed vanishing
-/

namespace GridWeakLefschetz

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*} [Fintype σ]

/-- The derivative in the direction `p`. -/
noncomputable def der (p : σ → K) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  mkDerivation K fun i => C (p i)

omit [Fintype σ] in
theorem der_X (p : σ → K) (i : σ) : der p (X i) = C (p i) := mkDerivation_X _ _ _

theorem der_apply (p : σ → K) (f : MvPolynomial σ K) :
    der p f = ∑ i, C (p i) * pderiv i f := by
  classical
  have hs : ∀ g : MvPolynomial σ K,
      (∑ i, p i • pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) g =
        ∑ i, (p i • pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) g := by
    intro g
    have := map_sum (Derivation.coeFnAddMonoidHom
      (R := K) (A := MvPolynomial σ K) (M := MvPolynomial σ K))
      (fun i => p i • pderiv i) Finset.univ
    exact (congrFun this g).trans (Finset.sum_apply _ _ _)
  have : der p = ∑ i, p i • pderiv i := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [der_X, hs,
      Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X_of_ne hj.symm]) (by simp)]
    simp [smul_eq_C_mul]
  rw [this, hs]
  simp [smul_eq_C_mul]

theorem der_isHomogeneous (p : σ → K) {f : MvPolynomial σ K} {n : ℕ} (h : f.IsHomogeneous n) :
    (der p f).IsHomogeneous (n - 1) := by
  rw [der_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => (IsHomogeneous.pderiv h).C_mul _

theorem der_iterate_isHomogeneous (p : σ → K) {f : MvPolynomial σ K} {n : ℕ}
    (h : f.IsHomogeneous n) (k : ℕ) : ((der p)^[k] f).IsHomogeneous (n - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact der_isHomogeneous p ih

/-- The pairing in which monomials are orthogonal and `X ^ m` has square `∏ i, (m i)!`. -/
noncomputable def pairing : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  (basisMonomials σ K).constr K fun m => ((∏ i, (m i).factorial : ℕ) : K) • lcoeff K m

theorem pairing_monomial (m : σ →₀ ℕ) (g : MvPolynomial σ K) :
    pairing (monomial m 1) g = ((∏ i, (m i).factorial : ℕ) : K) * g.coeff m := by
  have := (basisMonomials σ K).constr_basis K
    (fun m => ((∏ i, (m i).factorial : ℕ) : K) • lcoeff K m) m
  rw [coe_basisMonomials] at this
  rw [pairing, this]
  simp [lcoeff]

theorem pairing_comm (f g : MvPolynomial σ K) : pairing f g = pairing g f := by
  classical
  have : (pairing : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K) = pairing.flip := by
    refine (basisMonomials σ K).ext fun m => (basisMonomials σ K).ext fun m' => ?_
    simp only [coe_basisMonomials, LinearMap.flip_apply, pairing_monomial, coeff_monomial]
    by_cases h : m = m'
    · simp [h]
    · simp [h, Ne.symm h]
  exact congrArg (fun F => F f g) this

theorem pairing_X_mul (i : σ) (f g : MvPolynomial σ K) :
    pairing (X i * f) g = pairing f (pderiv i g) := by
  classical
  have : pairing.comp (LinearMap.mulLeft K (X i)) =
      (pairing (K := K) (σ := σ)).compl₂ (pderiv i).toLinearMap := by
    refine (basisMonomials σ K).ext fun m => LinearMap.ext fun g => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.compl₂_apply]
    rw [show (X i : MvPolynomial σ K) * monomial m 1 = monomial (m + Finsupp.single i 1) 1 by
      rw [X, monomial_mul_monomial, add_comm, one_mul]]
    rw [pairing_monomial, pairing_monomial]
    have h1 : ((pderiv i).toLinearMap g).coeff m =
        g.coeff (m + Finsupp.single i 1) * (m i + 1) := by
      change (pderiv i g).coeff m = _
      induction g using MvPolynomial.induction_on' with
      | monomial u c =>
        rw [pderiv_monomial, coeff_monomial, coeff_monomial]
        by_cases h : u = m + Finsupp.single i 1
        · subst h; simp
        · rw [ite_eq_right h, zero_mul]
          by_cases h0 : u i = 0
          · simp [h0]
          · rw [ite_eq_right]
            intro h'
            apply h
            rw [← h']
            ext k
            by_cases hk : k = i
            · subst hk; simp; omega
            · simp [Finsupp.single_eq_of_ne hk]
      | add p q hp hq =>
        rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, hp, hq, add_mul]
    rw [h1]
    have h2 : (∏ k, ((m + Finsupp.single i 1 : σ →₀ ℕ) k).factorial) =
        (m i + 1) * ∏ k, (m k).factorial := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ) (fun k => (m k).factorial) (Finset.mem_univ i)]
      have : ∀ k ∈ Finset.univ.erase i,
          ((m + Finsupp.single i 1 : σ →₀ ℕ) k).factorial = (m k).factorial := by
        intro k hk
        simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
      rw [Finset.prod_congr rfl this]
      simp [Nat.factorial_succ, mul_assoc]
    rw [h2]
    push_cast
    ring
  exact congrArg (fun F => F f g) this

theorem pairing_lin_mul (p : σ → K) (f g : MvPolynomial σ K) :
    pairing (lin p * f) g = pairing f (der p g) := by
  rw [lin, Finset.sum_mul, map_sum, der_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, LinearMap.smul_apply,
    pairing_X_mul]

theorem pairing_lin_pow_mul (p : σ → K) (d : ℕ) (f g : MvPolynomial σ K) :
    pairing (lin p ^ d * f) g = pairing f ((der p)^[d] g) := by
  induction d generalizing g with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc, pairing_lin_mul, ih, Function.iterate_succ_apply]

theorem pairing_eq_zero_of_ne {f g : MvPolynomial σ K} {m n : ℕ} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous n) (h : m ≠ n) : pairing f g = 0 := by
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [← mul_one (f.coeff u), ← smul_eq_mul, ← smul_monomial, map_smul, LinearMap.smul_apply,
    pairing_monomial, hg.coeff_eq_zero, mul_zero, smul_zero]
  intro h'
  apply h
  rw [← h', hf.degree_eq_sum_deg_support hu]
  rfl

theorem eq_zero_of_pairing [CharZero K] {g : MvPolynomial σ K}
    (h : ∀ m : σ →₀ ℕ, pairing (monomial m 1) g = 0) : g = 0 := by
  ext m
  have := h m
  rw [pairing_monomial] at this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (Nat.cast_eq_zero.1 h)
      (Finset.prod_ne_zero_iff.2 fun i _ => (m i).factorial_ne_zero)
  · simpa using h

/-- Forms of degree `j` killed by the `d`-th derivative in each of the directions `p i`. For
`j ≥ d` these are the forms that vanish to order `j - d + 1` at the points `p i`. -/
noncomputable def fat (p : ι → σ → K) (d j : ℕ) : Submodule K (MvPolynomial σ K) :=
  homogeneousSubmodule σ K j ⊓ ⨅ i, LinearMap.ker ((der (p i)).toLinearMap ^ d)

omit [Fintype σ] in
theorem mem_fat {p : ι → σ → K} {d j : ℕ} {f : MvPolynomial σ K} :
    f ∈ fat p d j ↔ f.IsHomogeneous j ∧ ∀ i, (der (p i))^[d] f = 0 := by
  simp [fat, Submodule.mem_iInf, Module.End.pow_apply]

/-- The forms in `fat p d j` that are constant in the direction `c`. -/
noncomputable def cone (p : ι → σ → K) (c : σ → K) (d j : ℕ) : Submodule K (MvPolynomial σ K) :=
  fat p d j ⊓ LinearMap.ker (der c).toLinearMap

omit [Fintype σ] in
theorem mem_cone {p : ι → σ → K} {c : σ → K} {d j : ℕ} {f : MvPolynomial σ K} :
    f ∈ cone p c d j ↔ f ∈ fat p d j ∧ der c f = 0 := by
  simp [cone]

instance (j : ℕ) : FiniteDimensional K (homogeneousSubmodule σ K j) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ K j)

instance (p : ι → σ → K) (d j : ℕ) : FiniteDimensional K (fat p d j) :=
  Submodule.finiteDimensional_of_le (inf_le_left : fat p d j ≤ homogeneousSubmodule σ K j)

instance (p : ι → σ → K) (c : σ → K) (d j : ℕ) : FiniteDimensional K (cone p c d j) :=
  Submodule.finiteDimensional_of_le (inf_le_left : cone p c d j ≤ fat p d j)

/-- The pairing on forms of degree `j`. -/
noncomputable def pairingOn (σ K : Type*) [Field K] [Fintype σ] (j : ℕ) :
    LinearMap.BilinForm K (homogeneousSubmodule σ K j) :=
  pairing.domRestrict₁₂ _ _

theorem pairingOn_apply (j : ℕ) (f g : homogeneousSubmodule σ K j) :
    pairingOn σ K j f g = pairing (f : MvPolynomial σ K) (g : MvPolynomial σ K) := rfl

theorem pairingOn_symm (j : ℕ) : (pairingOn σ K j).IsRefl := by
  intro f g h
  rw [pairingOn_apply, pairing_comm]
  exact h

theorem eq_zero_of_pairing_homogeneous [CharZero K] {g : MvPolynomial σ K} {j : ℕ}
    (hg : g.IsHomogeneous j) (h : ∀ f, f.IsHomogeneous j → pairing f g = 0) : g = 0 := by
  refine eq_zero_of_pairing fun m => ?_
  by_cases hm : m.degree = j
  · exact h _ (isHomogeneous_monomial 1 hm)
  · exact pairing_eq_zero_of_ne (isHomogeneous_monomial 1 rfl) hg hm

theorem pairingOn_nondegenerate [CharZero K] (j : ℕ) : (pairingOn σ K j).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingRight
    (B := pairingOn σ K j) (pairingOn_symm j)).2 fun g hg => ?_
  exact Subtype.ext (eq_zero_of_pairing_homogeneous g.2 fun f hf => hg ⟨f, hf⟩)

/-- The orthogonal complement of the degree `j` part of the ideal. -/
theorem mem_fat_iff_orthogonal [CharZero K] (p : ι → σ → K) (d j : ℕ) {g : MvPolynomial σ K}
    (hg : g.IsHomogeneous j) :
    g ∈ fat p d j ↔ ∀ f ∈ powerIdeal p d, f.IsHomogeneous j → pairing f g = 0 := by
  rw [mem_fat]
  constructor
  · rintro ⟨-, h⟩ f hf -
    refine Submodule.span_induction (p := fun f _ => ∀ u, pairing (u * f) g = 0) ?_ ?_ ?_ ?_ hf 1
      |> fun h => by simpa using h
    · rintro _ ⟨i, rfl⟩ u
      rw [mul_comm, pairing_lin_pow_mul, h, map_zero]
    · simp
    · intro x y _ _ hx hy u
      rw [mul_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
    · intro a x _ hx u
      rw [smul_eq_mul, ← mul_assoc, hx]
  · refine fun h => ⟨hg, fun i => eq_zero_of_pairing fun m => ?_⟩
    rw [← pairing_lin_pow_mul]
    have hh : (lin (p i) ^ d * monomial m 1 : MvPolynomial σ K).IsHomogeneous
        (1 * d + m.degree) :=
      ((lin_isHomogeneous (p i)).pow d).mul (isHomogeneous_monomial 1 rfl)
    by_cases hj : 1 * d + m.degree = j
    · exact h _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)) (hj ▸ hh)
    · exact pairing_eq_zero_of_ne hh hg hj

/-- The quotient map on forms of degree `j`. -/
noncomputable def toPiece (I : Ideal (MvPolynomial σ K)) (j : ℕ) :
    homogeneousSubmodule σ K j →ₗ[K] gradedPiece I j :=
  (Ideal.Quotient.mkₐ K I).toLinearMap.submoduleMap _

omit [Fintype σ] in
theorem toPiece_surjective (I : Ideal (MvPolynomial σ K)) (j : ℕ) :
    Function.Surjective (toPiece I j) := LinearMap.submoduleMap_surjective _ _

omit [Fintype σ] in
theorem toPiece_eq_zero {I : Ideal (MvPolynomial σ K)} {j : ℕ} {f : homogeneousSubmodule σ K j} :
    toPiece I j f = 0 ↔ (f : MvPolynomial σ K) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Subtype.coe_inj]
  rfl

instance (I : Ideal (MvPolynomial σ K)) (j : ℕ) : FiniteDimensional K (gradedPiece I j) :=
  Module.Finite.of_surjective _ (toPiece_surjective I j)

theorem finrank_comap_of_surjective {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U]
    [Module K U] [FiniteDimensional K V] {f : V →ₗ[K] U} (hf : Function.Surjective f)
    (R : Submodule K U) :
    finrank K (R.comap f) = finrank K R + finrank K (LinearMap.ker f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (R.comap f))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hf] at h
  rw [← h, LinearMap.ker_domRestrict]
  congr 1
  exact (Submodule.comapSubtypeEquivOfLe
    (fun x hx => by
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact R.zero_mem)).finrank_eq

variable [CharZero K]

theorem finrank_orthogonal_eq (j : ℕ) (S : Submodule K (homogeneousSubmodule σ K j))
    (T : Submodule K (MvPolynomial σ K)) (hT : T ≤ homogeneousSubmodule σ K j)
    (h : ∀ g : homogeneousSubmodule σ K j,
      (g : MvPolynomial σ K) ∈ T ↔ ∀ f ∈ S, pairing (f : MvPolynomial σ K) g = 0) :
    finrank K S + finrank K T = finrank K (homogeneousSubmodule σ K j) := by
  have h1 : (pairingOn σ K j).orthogonal S = T.comap (homogeneousSubmodule σ K j).subtype := by
    ext g
    exact (h g).symm
  have h2 := LinearMap.BilinForm.finrank_orthogonal (pairingOn_nondegenerate (σ := σ) (K := K) j) S
  rw [h1, (Submodule.comapSubtypeEquivOfLe hT).finrank_eq] at h2
  have := Submodule.finrank_le S
  omega

theorem finrank_ker_toPiece (p : ι → σ → K) (d j : ℕ) :
    finrank K (LinearMap.ker (toPiece (powerIdeal p d) j)) + finrank K (fat p d j) =
      finrank K (homogeneousSubmodule σ K j) := by
  refine finrank_orthogonal_eq j _ _ inf_le_left fun g => ?_
  rw [mem_fat_iff_orthogonal p d j g.2]
  exact ⟨fun h f hf => h f (toPiece_eq_zero.1 hf) f.2,
    fun h f hf hj => h ⟨f, hj⟩ (toPiece_eq_zero.2 hf)⟩

/-- Macaulay duality: the Hilbert function of the algebra counts the forms in `fat`. -/
theorem finrank_gradedPiece (p : ι → σ → K) (d j : ℕ) :
    finrank K (gradedPiece (powerIdeal p d) j) = finrank K (fat p d j) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (toPiece (powerIdeal p d) j)
  rw [LinearMap.range_eq_top.2 (toPiece_surjective _ _), finrank_top] at h1
  have := finrank_ker_toPiece p d j
  omega

/-- Duality for the multiplication maps: the cokernel has the dimension of `cone`. -/
theorem finrank_range_mulMap (p : ι → σ → K) (c : σ → K) (d j : ℕ) :
    finrank K (LinearMap.range (mulMap (powerIdeal p d) c j)) + finrank K (cone p c d (j + 1)) =
      finrank K (fat p d (j + 1)) := by
  have h1 := finrank_comap_of_surjective (toPiece_surjective (powerIdeal p d) (j + 1))
    (LinearMap.range (mulMap (powerIdeal p d) c j))
  have h2 := finrank_ker_toPiece p d (j + 1)
  have h3 : finrank K ((LinearMap.range (mulMap (powerIdeal p d) c j)).comap
      (toPiece (powerIdeal p d) (j + 1))) +
      finrank K (cone p c d (j + 1)) = finrank K (homogeneousSubmodule σ K (j + 1)) := by
    refine finrank_orthogonal_eq _ _ _ (inf_le_left.trans inf_le_left) fun g => ?_
    rw [mem_cone, mem_fat_iff_orthogonal p d _ g.2]
    constructor
    · rintro ⟨h, h'⟩ f ⟨x, hx⟩
      obtain ⟨u, rfl⟩ := toPiece_surjective (powerIdeal p d) j x
      have hu : (f : MvPolynomial σ K) - lin c * u ∈ powerIdeal p d := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact (congrArg Subtype.val hx).symm
      have hl : (lin c * (u : MvPolynomial σ K)).IsHomogeneous (j + 1) := by
        have := (lin_isHomogeneous c).mul u.2
        rwa [add_comm] at this
      have := h _ hu (f.2.sub hl)
      rw [map_sub, LinearMap.sub_apply, pairing_lin_mul, h', map_zero, sub_zero] at this
      exact this
    · intro h
      constructor
      · intro f hf hj
        refine h ⟨f, hj⟩ ?_
        rw [Submodule.mem_comap, toPiece_eq_zero.2 hf]
        exact Submodule.zero_mem _
      · refine eq_zero_of_pairing_homogeneous (j := j) (der_isHomogeneous c g.2) fun f hf => ?_
        rw [← pairing_lin_mul]
        have hl : (lin c * f).IsHomogeneous (j + 1) := by
          have := (lin_isHomogeneous c).mul hf
          rwa [add_comm] at this
        exact h ⟨_, hl⟩ ⟨toPiece (powerIdeal p d) j ⟨f, hf⟩,
          Subtype.ext (map_mul (Ideal.Quotient.mkₐ K (powerIdeal p d)) _ _).symm⟩
  omega

theorem finrank_ker_mulMap (p : ι → σ → K) (c : σ → K) (d j : ℕ) :
    finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) + finrank K (fat p d (j + 1)) =
      finrank K (fat p d j) + finrank K (cone p c d (j + 1)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (mulMap (powerIdeal p d) c j)
  have h2 := finrank_range_mulMap p c d j
  rw [finrank_gradedPiece] at h1
  omega

omit [CharZero K] in
theorem mulMap_injective_iff (p : ι → σ → K) (c : σ → K) (d j : ℕ) :
    Function.Injective (mulMap (powerIdeal p d) c j) ↔
      finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]

theorem mulMap_surjective_iff (p : ι → σ → K) (c : σ → K) (d j : ℕ) :
    Function.Surjective (mulMap (powerIdeal p d) c j) ↔ finrank K (cone p c d (j + 1)) = 0 := by
  have h := finrank_range_mulMap p c d j
  rw [← finrank_gradedPiece] at h
  rw [← LinearMap.range_eq_top]
  constructor
  · intro h'
    rw [h', finrank_top] at h
    omega
  · intro h'
    exact Submodule.eq_top_of_finrank_eq (by omega)

end GridWeakLefschetz
