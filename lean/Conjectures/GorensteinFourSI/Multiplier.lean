import Conjectures.GorensteinFourSI.Leading
import Mathlib.RingTheory.Localization.Integer

/-!
# Slow growth under the quadrics of a fixed linear form

Fix a linear form over the ground field with coefficients `l`. On a generic line it determines four
quadrics in the entries of the generic matrix. A finite-dimensional space of vectors over the
rational functions that grows by at most `g` under multiplication by them has dimension at most
`g (g - 1) / 2`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule

variable {K : Type*} [Field K]

/-- The multiplier of the variable `k` on a line in a plane with coefficients `l`, as a
polynomial. -/
noncomputable def quadPar (l : Fin 4 → K) (k : Fin 4) : Par K :=
  X (k, 0) * ∑ m, C (l m) * X (m, 1) - X (k, 1) * ∑ m, C (l m) * X (m, 0)

/-- The multiplier of the variable `k` on a line in a plane with coefficients `l`. -/
noncomputable def quad (l : Fin 4 → K) (k : Fin 4) : Fr K :=
  algebraMap (Par K) (Fr K) (quadPar l k)

/-- The degree of a sum of a quadric with the least variable and of a polynomial without it. -/
theorem lex_degree_of_supported {n : ℕ} [NeZero n] {a : Fin n} {c : K} (hc : c ≠ 0)
    {f g : MvPolynomial (Fin n) K} (hg : g ∈ supported K ({0}ᶜ : Set (Fin n)))
    (hf : f = C c * (X 0 * X a) + g) :
    f ≠ 0 ∧ MonomialOrder.lex.degree f = Finsupp.single 0 1 + Finsupp.single a 1 := by
  classical
  have h1 : C c * (X 0 * X a) = monomial (Finsupp.single 0 1 + Finsupp.single a 1) c := by
    rw [X, X, monomial_mul_monomial, C_mul_monomial, one_mul, mul_one]
  have h2 : MonomialOrder.lex.degree (C c * (X 0 * X a)) =
      Finsupp.single (0 : Fin n) 1 + Finsupp.single a 1 := by
    rw [h1, MonomialOrder.degree_monomial, ite_eq_right hc]
  have h3 : ∀ d ∈ g.support, d 0 = 0 := by
    intro d hd
    by_contra h
    have h4 : (0 : Fin n) ∈ g.vars := (mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.mem_support_iff.2 h⟩
    exact (mem_supported.1 hg h4) rfl
  have h4 : ∀ d : Fin n →₀ ℕ, d 0 = 0 →
      toLex d < toLex (Finsupp.single (0 : Fin n) 1 + Finsupp.single a 1) := by
    intro d hd
    refine Finsupp.Lex.lt_iff.2 ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
    change d 0 < (Finsupp.single (0 : Fin n) 1 + Finsupp.single a 1 : Fin n →₀ ℕ) 0
    rw [hd, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  have h5 : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree g) <
      MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (C c * (X 0 * X a))) := by
    rw [h2]
    change toLex (MonomialOrder.lex.degree g) < _
    rcases eq_or_ne g 0 with rfl | h0
    · rw [MonomialOrder.degree_zero]
      exact h4 0 rfl
    · exact h4 _ (h3 _ (MonomialOrder.lex.degree_mem_support h0))
  have h6 := MonomialOrder.degree_add_of_lt h5
  rw [← hf, h2] at h6
  refine ⟨?_, h6⟩
  rintro rfl
  rw [MonomialOrder.degree_zero] at h6
  have := DFunLike.congr_fun h6 0
  simp at this
  omega

/-- The position of an entry of the generic matrix among the variables. -/
def pos (n : ℕ) (p : Fin 4 × Fin 4) : Fin (16 + n) :=
  ⟨4 * p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩

theorem rename_quadPar_degree {n : ℕ} {l : Fin 4 → K} (hl : l 0 ≠ 0) {k : Fin 4} (hk : k ≠ 0) :
    rename (pos n) (quadPar l k) ≠ 0 ∧ MonomialOrder.lex.degree (rename (pos n) (quadPar l k)) =
      Finsupp.single 0 1 + Finsupp.single (pos n (k, 1)) 1 := by
  have hpos0 : pos n (0, 0) = 0 := rfl
  have hne : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) → pos n p ≠ 0 := by
    intro p hp h
    refine hp ?_
    have h1 : 4 * (p.1 : ℕ) + p.2 = 0 := congrArg Fin.val h
    exact Prod.ext (Fin.ext (by change (p.1 : ℕ) = 0; omega)) (Fin.ext (by change (p.2 : ℕ) = 0; omega))
  have hX : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) →
      (X (pos n p) : MvPolynomial (Fin (16 + n)) K) ∈ supported K ({0}ᶜ : Set (Fin (16 + n))) :=
    fun p hp => X_mem_supported.2 (hne p hp)
  have hC : ∀ c : K, (C c : MvPolynomial (Fin (16 + n)) K) ∈
      supported K ({0}ᶜ : Set (Fin (16 + n))) := fun c => Subalgebra.algebraMap_mem _ c
  refine lex_degree_of_supported (c := -l 0) (neg_ne_zero.2 hl)
    (g := X (pos n (k, 0)) * ∑ m, C (l m) * X (pos n (m, 1)) -
      X (pos n (k, 1)) * ∑ m : Fin 3, C (l m.succ) * X (pos n (m.succ, 0))) ?_ ?_
  · refine sub_mem (mul_mem (hX _ (by simpa using hk)) (sum_mem fun m _ => mul_mem (hC _)
      (hX _ (by simp)))) (mul_mem (hX _ (by simp)) (sum_mem fun m _ => mul_mem (hC _)
        (hX _ (by simp))))
  · rw [quadPar, map_sub, map_mul, map_mul, map_sum, map_sum, rename_X, rename_X]
    simp only [map_mul, rename_C, rename_X]
    rw [Fin.sum_univ_succ (n := 3) (f := fun m => C (l m) * X (pos n (m, 0))), hpos0, map_neg]
    ring

/-- **Slow growth under the quadrics.** -/
theorem two_mul_finrank_le_of_quad {N : Type*} [AddCommGroup N] [Module (Fr K) N] [Module K N]
    [IsScalarTower K (Fr K) N] [FiniteDimensional (Fr K) N] {P Q : Submodule K N}
    [FiniteDimensional K P] [FiniteDimensional K Q] {l : Fin 4 → K} (hl : l 0 ≠ 0)
    (hP : ∀ k, ∀ p ∈ P, quad l k • p ∈ Q) {g : ℕ} (hg : finrank K Q ≤ finrank K P + g) :
    2 * finrank K P ≤ g * (g - 1) := by
  classical
  set n := finrank (Fr K) N
  let β := finBasis (Fr K) N
  let α := finBasis K P
  -- a common denominator
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Par K))
    (Finset.univ.image fun p : Fin (finrank K P) × Fin n => β.repr (α p.1 : N) p.2)
  have hd0 : algebraMap (Par K) (Fr K) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.coe_ne_zero d)
  let δ : N →ₗ[K] N := (LinearMap.lsmul (Fr K) N (algebraMap (Par K) (Fr K) d)).restrictScalars K
  have hδ : Function.Injective δ := smul_right_injective N hd0
  -- vectors of polynomials
  let Θ : (Fin n → Par K) →ₗ[K] N :=
    { toFun := fun y => ∑ ν, algebraMap (Par K) (Fr K) (y ν) • β ν
      map_add' := fun y z => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul,
          algebraMap_smul] }
  have hΘ : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    ext1 ν
    refine IsFractionRing.injective (Par K) (Fr K) ?_
    rw [Pi.zero_apply, map_zero]
    exact Fintype.linearIndependent_iff.1 β.linearIndependent _ hy ν
  have hΘm : ∀ (a : Par K) y, Θ (fun ν => a * y ν) = algebraMap (Par K) (Fr K) a • Θ y := by
    intro a y
    change ∑ ν, algebraMap (Par K) (Fr K) (a * y ν) • β ν = algebraMap (Par K) (Fr K) a •
      ∑ ν, algebraMap (Par K) (Fr K) (y ν) • β ν
    simp only [map_mul, mul_smul, Finset.smul_sum]
  let v : Fin n → Fin (16 + n) := fun ν => ⟨16 + ν, by omega⟩
  let Ψ : (Fin n → Par K) →ₗ[K] MvPolynomial (Fin (16 + n)) K :=
    { toFun := fun y => ∑ ν, X (v ν) * rename (pos n) (y ν)
      map_add' := fun y z => by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, map_smul, mul_smul_comm] }
  have hΨm : ∀ (a : Par K) y, Ψ (fun ν => a * y ν) = rename (pos n) a * Ψ y := by
    intro a y
    change ∑ ν, X (v ν) * rename (pos n) (a * y ν) = rename (pos n) a *
      ∑ ν, X (v ν) * rename (pos n) (y ν)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul]
    ring
  have hΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    ext1 ν
    let u : Fin (16 + n) → Par K := fun t =>
      if h : (t : ℕ) < 16 then X (⟨t / 4, by omega⟩, ⟨t % 4, by omega⟩)
      else if t = v ν then 1 else 0
    have h1 : ∀ p, u (pos n p) = X p := by
      intro p
      have h2 : ((pos n p : Fin (16 + n)) : ℕ) = 4 * p.1 + p.2 := rfl
      have := p.1.2
      have := p.2.2
      simp only [u]
      rw [dite_eq_left (by omega)]
      congr 1
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · change ((pos n p : Fin (16 + n)) : ℕ) / 4 = p.1
        omega
      · change ((pos n p : Fin (16 + n)) : ℕ) % 4 = p.2
        omega
    have h2 : ∀ ν', u (v ν') = if ν' = ν then 1 else 0 := by
      intro ν'
      have h3 : ((v ν' : Fin (16 + n)) : ℕ) = 16 + ν' := rfl
      simp only [u]
      rw [dite_eq_right (by omega)]
      refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
      have h4 := congrArg Fin.val h
      simp only [v] at h4
      exact Fin.ext (by omega)
    have h3 := congrArg (aeval u) hy
    change aeval u (∑ ν, X (v ν) * rename (pos n) (y ν)) = _ at h3
    rw [map_sum, map_zero] at h3
    have h4 : (u ∘ pos n) = X := funext h1
    simp only [map_mul, aeval_X, aeval_rename, h2, h4, aeval_X_left_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
    exact h3
  let P' := ((P.map δ).comap Θ).map Ψ
  let Q' := ((Q.map δ).comap Θ).map Ψ
  have hrange : P.map δ ≤ LinearMap.range Θ := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : ∀ j, δ (α j : N) ∈ LinearMap.range Θ := by
      intro j
      choose z hz using fun ν => hd _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, ν)))
      refine ⟨z, ?_⟩
      change ∑ ν, algebraMap (Par K) (Fr K) (z ν) • β ν = algebraMap (Par K) (Fr K) d • (α j : N)
      conv_rhs => rw [← β.sum_repr (α j : N), Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hz ν, smul_smul]
      congr 1
      exact Algebra.smul_def _ _
    have h2 : p = ∑ j, α.repr ⟨p, hp⟩ j • (α j : N) := by
      have := congrArg Subtype.val (α.sum_repr ⟨p, hp⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [h2, map_sum]
    exact sum_mem fun j _ => by rw [map_smul]; exact smul_mem _ _ (h1 j)
  have hPfin : finrank K P' = finrank K P := by
    rw [← (equivMapOfInjective Ψ hΨ _).finrank_eq, (equivMapOfInjective Θ hΘ _).finrank_eq,
      Submodule.map_comap_eq, inf_eq_right.2 hrange, ← (equivMapOfInjective δ hδ P).finrank_eq]
  have hQfd : FiniteDimensional K ((Q.map δ).comap Θ) :=
    FiniteDimensional.of_injective (((Θ.domRestrict _).codRestrict (Q.map δ)
      fun y => y.2) : ((Q.map δ).comap Θ) →ₗ[K] Q.map δ) fun y z h =>
        Subtype.ext (hΘ (congrArg Subtype.val h))
  have hPfd : FiniteDimensional K ((P.map δ).comap Θ) :=
    FiniteDimensional.of_injective (((Θ.domRestrict _).codRestrict (P.map δ)
      fun y => y.2) : ((P.map δ).comap Θ) →ₗ[K] P.map δ) fun y z h =>
        Subtype.ext (hΘ (congrArg Subtype.val h))
  have hQfin : finrank K Q' ≤ finrank K Q := by
    rw [← (equivMapOfInjective Ψ hΨ _).finrank_eq, (equivMapOfInjective Θ hΘ _).finrank_eq,
      (equivMapOfInjective δ hδ Q).finrank_eq]
    exact finrank_mono (Submodule.map_comap_le _ _)
  have hmul : ∀ k, ∀ f ∈ P', rename (pos n) (quadPar l k) * f ∈ Q' := by
    rintro k _ ⟨y, ⟨p, hp, hpy⟩, rfl⟩
    refine ⟨fun ν => quadPar l k * y ν, ⟨quad l k • p, hP k p hp, ?_⟩, hΨm _ _⟩
    rw [hΘm, ← hpy]
    exact smul_comm (algebraMap (Par K) (Fr K) d) (quad l k) p
  obtain ⟨h1, h1'⟩ := rename_quadPar_degree (n := n) hl (k := 1) (by decide)
  obtain ⟨h2, h2'⟩ := rename_quadPar_degree (n := n) hl (k := 2) (by decide)
  obtain ⟨h3, h3'⟩ := rename_quadPar_degree (n := n) hl (k := 3) (by decide)
  have hdeg : ∀ k, ((Finsupp.single 0 1 + Finsupp.single (pos n (k, 1)) 1 : Fin (16 + n) →₀ ℕ)).mapRange
      (Nat.cast : ℕ → ℤ) rfl = Finsupp.single 0 1 + Finsupp.single (pos n (k, 1)) 1 := by
    intro k
    rw [Finsupp.mapRange_add (by simp), Finsupp.mapRange_single, Finsupp.mapRange_single]
    rfl
  have key := two_mul_finrank_le_of_leading MonomialOrder.lex (P := P') (Q := Q') h1 h2 h3
    (fun f hf => ⟨hmul 1 f hf, hmul 2 f hf, hmul 3 f hf⟩)
    (φ := Finsupp.applyAddHom (pos n (1, 1)) + Finsupp.applyAddHom (pos n (2, 1)) +
      2 • Finsupp.applyAddHom (pos n (3, 1))) (ψ := Finsupp.applyAddHom (pos n (2, 1)))
    (by rw [h1', hdeg]) (by rw [h2', hdeg]) (by rw [h3', hdeg])
    (by simp [pos, Fin.ext_iff])
    (by simp [pos, Fin.ext_iff])
    (by simp [pos, Fin.ext_iff]) (g := g) (by omega)
  rwa [hPfin] at key

end GorensteinFourSI
