import Conjectures.ZanelloLevelUnimodality.Plane
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Elements supported at the generic point

Let `M` and `M'` be spaces of functionals in two consecutive degrees. If two general linear forms
do not map `M'` onto `M`, there is a nonzero linear map `Ψ` from `M` to the field `Fld K` of
rational functions in the coordinates `u` of the generic point, and it satisfies
`u_i Ψ(x_j f) = u_j Ψ(x_i f)` for `f` in `M'`. This is the element `α` of the written proof, killed
by all linear forms that vanish at the generic point. The maps `Ψ_l` of the written proof are the
maps `lift Ψ n`.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

/-- The field of rational functions in the coordinates of the generic point. -/
abbrev Fld (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 3) K)

/-- A polynomial as a rational function. -/
noncomputable abbrev toFld (g : MvPolynomial (Fin 3) K) : Fld K := algebraMap _ (Fld K) g

theorem toFld_injective : Function.Injective (toFld (K := K)) := IsFractionRing.injective _ _

theorem toFld_ne_zero {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0) : toFld g ≠ 0 := fun h =>
  hg (toFld_injective (h.trans (map_zero _).symm))

theorem toFld_mul (g g' : MvPolynomial (Fin 3) K) : toFld (g * g') = toFld g * toFld g' :=
  map_mul _ _ _

theorem toFld_smul (c : K) (g : MvPolynomial (Fin 3) K) : toFld (c • g) = c • toFld g :=
  map_smul (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (Fld K)) c g

theorem toFld_C_mul (c : K) (x : Fld K) : toFld (C c) * x = c • x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) (Fld K)]
  rfl

/-- If a system of linear equations with polynomial coefficients has only the zero solution over the
rational functions, the same holds at all points outside the zero set of some polynomial. -/
theorem exists_det {n : ℕ} {κ : Type*} (A : κ → Fin n → MvPolynomial (Fin 3) K)
    (hA : ∀ φ : Fin n → Fld K, (∀ k, ∑ a, toFld (A k a) * φ a = 0) → φ = 0) :
    ∃ D : MvPolynomial (Fin 3) K, D ≠ 0 ∧ ∀ u, eval u D ≠ 0 →
      ∀ φ : Fin n → K, (∀ k, ∑ a, eval u (A k a) * φ a = 0) → φ = 0 := by
  classical
  let r : κ → Fin n → Fld K := fun k a => toFld (A k a)
  have hsp : Submodule.span (Fld K) (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := (Submodule.span (Fld K) (Set.range r)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.2 hne)
    have h1 : ∀ x : Fin n → Fld K, f x = ∑ a, x a * f (Pi.single a 1) := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show Pi.single a (x a) = x a • (Pi.single a (1 : Fld K) : Fin n → Fld K) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    have h2 := hA (fun a => f (Pi.single a 1)) fun k => by
      rw [← h1 (r k)]
      exact hle (Submodule.subset_span ⟨k, rfl⟩)
    refine hf (LinearMap.ext fun x => ?_)
    rw [h1, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun a _ => by rw [congrFun h2 a, Pi.zero_apply, mul_zero]
  obtain ⟨μ, a, -, hsp', hli⟩ := exists_linearIndependent' (Fld K) r
  have := hli.finite_of_isNoetherian
  have := Fintype.ofFinite μ
  have hcard : Fintype.card μ = n := by
    rw [← finrank_span_eq_card hli, hsp', hsp, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin n ≃ μ := (Fintype.equivFinOfCardEq hcard).symm
  let N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) K) := fun i j => A (a (e i)) j
  have h1 : LinearIndependent (Fld K) (N.map toFld).row := hli.comp e e.injective
  have h2 : (N.map toFld).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 h1)).ne_zero
  have h3 : (N.map toFld).det = toFld N.det := ((algebraMap _ (Fld K)).map_det N).symm
  refine ⟨N.det, fun h => h2 (by rw [h3, h]; exact map_zero _), fun u hu φ hφ => ?_⟩
  have h4 : (N.map (eval u)).det ≠ 0 := by
    have : (N.map (eval u)).det = eval u N.det := ((eval u).map_det N).symm
    rwa [this]
  exact Matrix.eq_zero_of_mulVec_eq_zero h4 (funext fun i => hφ (a (e i)))

/-- **An element supported at the generic point.** -/
theorem exists_point [Infinite K] {M M' : Submodule K (Fun (Fin 3) K)} [FiniteDimensional K M]
    (hder : ∀ i, ∀ F ∈ M', con (X i) F ∈ M)
    (hbad : ¬ Gen fun v => ∃ w, M ≤ M'.map (con (lin v)) ⊔ M'.map (con (lin w))) :
    ∃ Ψ : Fun (Fin 3) K →ₗ[K] Fld K, (∃ F ∈ M, Ψ F ≠ 0) ∧
      ∀ i j, ∀ F ∈ M', toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F) := by
  classical
  by_contra hcon
  have : Module.Free K M := Module.Free.of_divisionRing K M
  let b := finBasis K M
  obtain ⟨c, hc⟩ : ∃ c : Fun (Fin 3) K →ₗ[K] (Fin (finrank K M) → K),
      ∀ F : M, c F = b.equivFun F := by
    obtain ⟨c, hc⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
    exact ⟨c, fun F => LinearMap.congr_fun hc F⟩
  have hsum : ∀ F ∈ M, F = ∑ a, c F a • (b a : Fun (Fin 3) K) := fun F hF => by
    have h1 := congrArg Subtype.val (b.sum_equivFun ⟨F, hF⟩)
    rw [Submodule.coe_sum, ← hc ⟨F, hF⟩] at h1
    exact h1.symm
  let A : (Fin 3 × Fin 3 × M') → Fin (finrank K M) → MvPolynomial (Fin 3) K := fun k a =>
    c (con (X k.2.1) k.2.2.1) a • X k.1 - c (con (X k.1) k.2.2.1) a • X k.2.1
  obtain ⟨D, hD, hDu⟩ := exists_det A fun φ hφ => by
    let Ψ : Fun (Fin 3) K →ₗ[K] Fld K := (Fintype.linearCombination K φ) ∘ₗ c
    have hΨ : ∀ F, Ψ F = ∑ a, c F a • φ a := fun F => rfl
    by_contra hne
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hne
    refine hcon ⟨Ψ, ⟨b a₀, (b a₀).2, ?_⟩, fun i j F hF => ?_⟩
    · rw [hΨ, hc, Finset.sum_eq_single a₀]
      · simpa using ha₀
      · intro a _ ha
        simp [ha.symm]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have h1 := hφ (i, j, ⟨F, hF⟩)
      rw [← sub_eq_zero, ← h1, hΨ, hΨ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = toFld (_ • X i - _ • X j) * φ a
      rw [show toFld (c (con (X j) F) a • X i - c (con (X i) F) a • X j) =
        c (con (X j) F) a • toFld (X i) - c (con (X i) F) a • toFld (X j) by
          rw [← toFld_smul, ← toFld_smul]; exact map_sub _ _ _]
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  refine hbad ((gen_cr hD).mono fun v hv => ?_)
  obtain ⟨w, hw⟩ := hv.exists
  refine ⟨w, fun F hF => ?_⟩
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hne
  have h1 := hDu _ hw (fun a => f (b a)) fun ⟨i, j, G, hG⟩ => by
    have key : ∀ G' ∈ M, f G' = ∑ a, c G' a * f (b a) := fun G' hG' => by
      conv_lhs => rw [hsum G' hG']
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    have h2 : ∑ a, eval (cr v w) (A (i, j, ⟨G, hG⟩) a) * f (b a) =
        cr v w i * f (con (X j) G) - cr v w j * f (con (X i) G) := by
      rw [key _ (hder j G hG), key _ (hder i G hG), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [A, map_sub, smul_eval, eval_X]
      ring
    rw [h2]
    obtain ⟨p, q, hpq⟩ := cr_rel v w i j
    have h3 := congrArg (fun g => f (con g G)) hpq
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, con_C_mul, map_smul,
      smul_eq_mul] at h3
    have h4 : f (con (lin v) G) = 0 :=
      hle (Submodule.mem_sup_left (Submodule.mem_map_of_mem hG))
    have h5 : f (con (lin w) G) = 0 :=
      hle (Submodule.mem_sup_right (Submodule.mem_map_of_mem hG))
    rw [h3, h4, h5, mul_zero, mul_zero, add_zero]
  refine hf ?_
  rw [hsum F hF, map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [map_smul, congrFun h1 a, Pi.zero_apply, smul_zero]

/-! ### The maps in higher degrees -/

/-- The map `Ψ_(s + n)` obtained from `Ψ = Ψ_s`. -/
noncomputable def lift (Ψ : Fun (Fin 3) K →ₗ[K] Fld K) (n : ℕ) : Fun (Fin 3) K →ₗ[K] Fld K :=
  (LinearMap.mulLeft K ((toFld (X 0) ^ n)⁻¹)) ∘ₗ Ψ ∘ₗ con (X 0 ^ n)

theorem lift_apply (Ψ : Fun (Fin 3) K →ₗ[K] Fld K) (n : ℕ) (F : Fun (Fin 3) K) :
    lift Ψ n F = (toFld (X 0) ^ n)⁻¹ * Ψ (con (X 0 ^ n) F) := rfl

/-- A graded family of spaces of functionals generated from the top degree `e`. -/
structure Tower (M : ℕ → Submodule K (Fun (Fin 3) K)) (e : ℕ) : Prop where
  le_form : ∀ l, M l ≤ Form (Fin 3) K l
  der : ∀ l < e, M l = Der 1 (M (l + 1))

namespace Tower

variable {M : ℕ → Submodule K (Fun (Fin 3) K)} {e : ℕ} (h : Tower M e)
include h

theorem con_mem {l : ℕ} (hl : l < e) {g : MvPolynomial (Fin 3) K} (hg : g ∈ Pol (Fin 3) K 1)
    {F : Fun (Fin 3) K} (hF : F ∈ M (l + 1)) : con g F ∈ M l := by
  rw [h.der l hl]
  exact con_mem_der hg hF

theorem eq_der {l q : ℕ} (hl : l + q ≤ e) : M l = Der q (M (l + q)) := by
  induction q with
  | zero => rw [der_zero, add_zero]
  | succ q ih => rw [ih (by omega), h.der (l + q) (by omega), der_der, ← add_assoc]

theorem con_mem_pol {l q : ℕ} (hl : l + q ≤ e) {g : MvPolynomial (Fin 3) K}
    (hg : g ∈ Pol (Fin 3) K q) {F : Fun (Fin 3) K} (hF : F ∈ M (l + q)) : con g F ∈ M l := by
  rw [h.eq_der hl]
  exact con_mem_der hg hF

theorem eq_zero_of_X {l : ℕ} (hl : l < e) {V : Type*} [AddCommGroup V] [Module K V]
    (f : Fun (Fin 3) K →ₗ[K] V) (hf : ∀ i, ∀ F ∈ M (l + 1), f (con (X i) F) = 0) :
    ∀ F ∈ M l, f F = 0 := by
  have h1 : Der 1 (M (l + 1)) ≤ LinearMap.ker f := by
    refine der_le.2 fun g hg F hF => ?_
    have h2 : Pol (Fin 3) K 1 ≤ LinearMap.ker (f ∘ₗ con.flip F) := by
      rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hf i F hF
    exact h2 hg
  rw [h.der l hl]
  exact h1

variable {s : ℕ} {Ψ : Fun (Fin 3) K →ₗ[K] Fld K}

/-- Equation (5) for a variable. -/
theorem lift_X
    (hΨ : ∀ i j, ∀ F ∈ M (s + 1), toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F))
    {n : ℕ} (hn : s + n < e) (i : Fin 3) {F : Fun (Fin 3) K} (hF : F ∈ M (s + n + 1)) :
    lift Ψ n (con (X i) F) = toFld (X i) * lift Ψ (n + 1) F := by
  have h0 : toFld (X 0 : MvPolynomial (Fin 3) K) ≠ 0 := toFld_ne_zero (X_ne_zero 0)
  have h1 := hΨ 0 i (con (X 0 ^ n) F) (h.con_mem_pol (by omega)
    (isHomogeneous_X_pow 0 n) (by rwa [show s + 1 + n = s + n + 1 by omega]))
  rw [lift_apply, lift_apply, pow_succ' (X 0 : MvPolynomial (Fin 3) K), con_mul, con_comm (X 0 ^ n),
    pow_succ]
  field_simp
  linear_combination h1

/-- **Equation (5).** -/
theorem lift_con
    (hΨ : ∀ i j, ∀ F ∈ M (s + 1), toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F))
    (q : ℕ) : ∀ {n : ℕ}, s + n + q ≤ e → ∀ {g : MvPolynomial (Fin 3) K}, g ∈ Pol (Fin 3) K q →
      ∀ {F : Fun (Fin 3) K}, F ∈ M (s + n + q) →
        lift Ψ n (con g F) = toFld g * lift Ψ (n + q) F := by
  induction q with
  | zero =>
    intro n _ g hg F _
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hg
    rw [hg, toFld_C_mul, C_eq_smul_one, map_smul, LinearMap.smul_apply, con_one, map_smul]
    simp
  | succ q ih =>
    intro n hn g hg F hF
    rw [add_comm q 1, pol_add] at hg
    induction hg using Submodule.mul_induction_on' with
    | mem_mul_mem g hg g' hg' =>
      have h1 : ∀ F ∈ M (s + n + 1),
          lift Ψ n (con g F) = toFld g * lift Ψ (n + 1) F := fun F hF => by
        have h2 : Pol (Fin 3) K 1 ≤ LinearMap.ker (lift Ψ n ∘ₗ con.flip F -
            LinearMap.mulRight K (lift Ψ (n + 1) F) ∘ₗ
              (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (Fld K)).toLinearMap) := by
          rw [Pol, homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact sub_eq_zero.2 (h.lift_X hΨ (by omega) i hF)
        exact sub_eq_zero.1 (h2 hg)
      have h3 : con g' F ∈ M (s + n + 1) := h.con_mem_pol (by omega) hg'
        (by rwa [show s + n + 1 + q = s + n + (q + 1) by omega])
      rw [con_mul, h1 _ h3, ih (n := n + 1) (by omega) hg'
        (by rwa [show s + (n + 1) + q = s + n + (q + 1) by omega]),
        show n + 1 + q = n + (q + 1) by omega, ← mul_assoc]
      congr 1
      exact (map_mul _ _ _).symm
    | add g _ g' _ h1 h2 =>
      rw [map_add, LinearMap.add_apply, map_add, h1, h2, ← add_mul]
      congr 1
      exact (map_add _ _ _).symm

/-- The maps stay nonzero up to the top degree. -/
theorem lift_ne_zero
    (hΨ : ∀ i j, ∀ F ∈ M (s + 1), toFld (X i) * Ψ (con (X j) F) = toFld (X j) * Ψ (con (X i) F))
    (h0 : ∃ F ∈ M s, Ψ F ≠ 0) (n : ℕ) (hn : s + n ≤ e) : ∃ F ∈ M (s + n), lift Ψ n F ≠ 0 := by
  induction n with
  | zero => simpa [lift_apply] using h0
  | succ n ih =>
    obtain ⟨F, hF, hF0⟩ := ih (by omega)
    by_contra! hcon
    refine hF0 (h.eq_zero_of_X (by omega) (lift Ψ n) (fun i G hG => ?_) F hF)
    rw [h.lift_X hΨ (by omega) i hG, hcon G hG, mul_zero]

end Tower

end ZanelloLevelUnimodality
