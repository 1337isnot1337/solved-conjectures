import Conjectures.GorensteinFourSI.Pencil
import Conjectures.ZanelloLevelFirstHalf.Level
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A generic frame of linear forms

Over the field of rational functions in the entries of a generic matrix `G` we use coordinates in
which the four variables `X 0, …, X 3` are independent general linear forms. A polynomial over the
ground field `K` becomes its image under `phi`. The derivation `move j l` carries `X j` to `X l`,
kills the other variables and kills the image of `phi`. A space defined over the ground field is
stable under all of them.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply hilbertFunction ext ext_monomial pol_eq_span)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add ext_map ext_mem
  finrank_contractions_ext)

section Derivation

variable {A : Type*} [CommRing A]

/-- A ring homomorphism to the trivial square-zero extension that lifts the identity is a
derivation. -/
def derivationOfHom (H : A →+* TrivSqZeroExt A A) (hH : ∀ a, (H a).fst = a) : Derivation ℤ A A :=
  Derivation.mk' ((TrivSqZeroExt.sndHom A A).toAddMonoidHom.comp H.toAddMonoidHom).toIntLinearMap
    fun a b => by
      change (H (a * b)).snd = a • (H b).snd + b • (H a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hH, hH]
      simp [mul_comm]

theorem derivationOfHom_apply (H : A →+* TrivSqZeroExt A A) (hH : ∀ a, (H a).fst = a) (a : A) :
    derivationOfHom H hH a = (H a).snd := rfl

/-- A derivation as a ring homomorphism to a square-zero extension. -/
def homOfDerivation {B : Type*} [CommRing B] (f : A →+* B) (D : Derivation ℤ A A) :
    A →+* TrivSqZeroExt B B where
  toFun a := TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (f (D a))
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [mul_comm]

/-- The extension of a derivation to the field of fractions. -/
theorem exists_derivation_fraction [IsDomain A] (L : Type*) [Field L] [Algebra A L]
    [IsFractionRing A L] (D : Derivation ℤ A A) :
    ∃ D' : Derivation ℤ L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a) := by
  let g := homOfDerivation (algebraMap A L) D
  have hg : ∀ y : nonZeroDivisors A, IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp [g, homOfDerivation]
  let H := IsLocalization.lift (S := L) hg
  have hH : ∀ a, H (algebraMap A _ a) = g a := IsLocalization.lift_eq hg
  have hid : ((TrivSqZeroExt.fstHom ℤ L L).toRingHom.comp H) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => ?_)
    change (H (algebraMap A _ a)).fst = _
    rw [hH]
    simp [g, homOfDerivation]
  have hid' : ∀ a, (H a).fst = a := fun a => RingHom.congr_fun hid a
  refine ⟨derivationOfHom H hid', fun a => ?_⟩
  rw [derivationOfHom_apply, hH]
  simp [g, homOfDerivation]

/-- The extension of a derivation of the coefficients to polynomials, with given values on the
variables. -/
theorem exists_derivation_polynomial {σ : Type*} (D : Derivation ℤ A A)
    (v : σ → MvPolynomial σ A) :
    ∃ D' : Derivation ℤ (MvPolynomial σ A) (MvPolynomial σ A),
      (∀ a, D' (C a) = C (D a)) ∧ ∀ i, D' (X i) = v i := by
  let H := eval₂Hom (homOfDerivation (C : A →+* MvPolynomial σ A) D)
    fun i => TrivSqZeroExt.inl (X i) + TrivSqZeroExt.inr (v i)
  have hid : ((TrivSqZeroExt.fstHom ℤ (MvPolynomial σ A) (MvPolynomial σ A)).toRingHom.comp H) =
      RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · change (H (C a)).fst = _
      simp [H, homOfDerivation]
    · change (H (X i)).fst = _
      simp [H]
  have hid' : ∀ a, (H a).fst = a := fun a => RingHom.congr_fun hid a
  refine ⟨derivationOfHom H hid', fun a => ?_, fun i => ?_⟩
  · change (H (C a)).snd = _
    simp [H, homOfDerivation]
  · change (H (X i)).snd = _
    simp [H]

end Derivation

section Frame

variable (K : Type*) [Field K]

/-- The polynomials in the entries of a generic matrix. -/
abbrev Par := MvPolynomial (Fin 4 × Fin 4) K

/-- The rational functions in the entries of a generic matrix. -/
def Fr : Type _ := FractionRing (Par K)

noncomputable instance : Field (Fr K) := inferInstanceAs (Field (FractionRing (Par K)))

noncomputable instance : Algebra (Par K) (Fr K) :=
  inferInstanceAs (Algebra (Par K) (FractionRing (Par K)))

noncomputable instance : Algebra K (Fr K) := inferInstanceAs (Algebra K (FractionRing (Par K)))

instance : IsFractionRing (Par K) (Fr K) :=
  inferInstanceAs (IsFractionRing (Par K) (FractionRing (Par K)))

instance : IsScalarTower K (Par K) (Fr K) :=
  inferInstanceAs (IsScalarTower K (Par K) (FractionRing (Par K)))

/-- The polynomial ring over the rational functions, in coordinates given by four general linear
forms. -/
abbrev Sf := MvPolynomial (Fin 4) (Fr K)

/-- The entries of the generic matrix. -/
noncomputable def gmat : Matrix (Fin 4) (Fin 4) (Fr K) :=
  (Matrix.mvPolynomialX (Fin 4) (Fin 4) K).map (algebraMap (Par K) (Fr K))

theorem gmat_apply (k m : Fin 4) : gmat K k m = algebraMap (Par K) (Fr K) (X (k, m)) := by
  simp [gmat, Matrix.mvPolynomialX]

theorem isUnit_det_gmat : IsUnit (gmat K).det := by
  rw [gmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (Matrix.det_mvPolynomialX_ne_zero _ _)

/-- The substitution by the rows of a matrix. -/
noncomputable def subst {L : Type*} [Field L] (B : Matrix (Fin 4) (Fin 4) L) :
    MvPolynomial (Fin 4) L →ₐ[L] MvPolynomial (Fin 4) L :=
  aeval fun k => ∑ m, B k m • X m

theorem subst_X {L : Type*} [Field L] (B : Matrix (Fin 4) (Fin 4) L) (k : Fin 4) :
    subst B (X k) = ∑ m, B k m • X m := by simp [subst]

theorem subst_comp {L : Type*} [Field L] (B B' : Matrix (Fin 4) (Fin 4) L) :
    (subst B').comp (subst B) = subst (B * B') := by
  refine MvPolynomial.algHom_ext fun k => ?_
  rw [AlgHom.comp_apply, subst_X, subst_X, map_sum]
  simp only [map_smul, subst_X, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem subst_one {L : Type*} [Field L] :
    subst (1 : Matrix (Fin 4) (Fin 4) L) = AlgHom.id L _ := by
  refine MvPolynomial.algHom_ext fun k => ?_
  rw [subst_X]
  simp [Matrix.one_apply]

theorem subst_linear {L : Type*} [Field L] (B : Matrix (Fin 4) (Fin 4) L) (k : Fin 4) :
    subst B (X k) ∈ Pol (Fin 4) L 1 := by
  rw [subst_X]
  exact sum_mem fun m _ => smul_mem _ _ (isHomogeneous_X L m)

/-- The change to the generic coordinates. -/
noncomputable def psi : MvPolynomial (Fin 4) (Fr K) ≃ₐ[Fr K] Sf K :=
  AlgEquiv.ofAlgHom (subst (gmat K)) (subst (gmat K)⁻¹)
    (by rw [subst_comp, Matrix.nonsing_inv_mul _ (isUnit_det_gmat K), subst_one])
    (by rw [subst_comp, Matrix.mul_nonsing_inv _ (isUnit_det_gmat K), subst_one])

/-- A polynomial over the ground field, written in the generic coordinates. -/
noncomputable def phi : MvPolynomial (Fin 4) K →+* Sf K :=
  (psi K : MvPolynomial (Fin 4) (Fr K) →+* Sf K).comp (map (algebraMap K (Fr K)))

variable {K}

theorem phi_apply (u : MvPolynomial (Fin 4) K) :
    phi K u = psi K (map (algebraMap K (Fr K)) u) := rfl

theorem phi_X (k : Fin 4) : phi K (X k) = ∑ m, gmat K k m • X m := by
  rw [phi_apply, map_X]
  exact subst_X _ _

theorem psi_mem_pol {j : ℕ} {g : MvPolynomial (Fin 4) (Fr K)} (hg : g ∈ Pol (Fin 4) (Fr K) j) :
    psi K g ∈ Pol (Fin 4) (Fr K) j :=
  ZanelloLevelInterval.map_mem_pol (φ := subst (gmat K)) (subst_linear _) hg

theorem psi_symm_mem_pol {j : ℕ} {g : Sf K} (hg : g ∈ Pol (Fin 4) (Fr K) j) :
    (psi K).symm g ∈ Pol (Fin 4) (Fr K) j :=
  ZanelloLevelInterval.map_mem_pol (φ := subst (gmat K)⁻¹) (subst_linear _) hg

theorem map_mem_pol' {L : Type*} [Field L] [Algebra K L] {j : ℕ} {u : MvPolynomial (Fin 4) K}
    (hu : u ∈ Pol (Fin 4) K j) : map (algebraMap K L) u ∈ Pol (Fin 4) L j :=
  IsHomogeneous.map hu _

theorem phi_mem_pol {j : ℕ} {u : MvPolynomial (Fin 4) K} (hu : u ∈ Pol (Fin 4) K j) :
    phi K u ∈ Pol (Fin 4) (Fr K) j := psi_mem_pol (map_mem_pol' hu)

/-- The forms of degree `j` are spanned by the forms over the ground field. -/
theorem pol_eq_span_phi (j : ℕ) : Pol (Fin 4) (Fr K) j =
    span (Fr K) (phi K '' (Pol (Fin 4) K j : Set (MvPolynomial (Fin 4) K))) := by
  apply le_antisymm
  · intro f hf
    have h1 := psi_symm_mem_pol hf
    rw [pol_eq_span] at h1
    have h2 := mem_map_of_mem (f := (psi K).toLinearMap) h1
    rw [map_span] at h2
    have h3 : (psi K).toLinearMap ((psi K).symm f) = f := (psi K).apply_symm_apply f
    rw [h3] at h2
    refine span_mono ?_ h2
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨monomial d.1 1, isHomogeneous_monomial 1 d.2, by
      rw [phi_apply, map_monomial, map_one]; rfl⟩
  · rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact phi_mem_pol hu

theorem span_phi : span (Fr K) (Set.range (phi K)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← sum_homogeneousComponent f]
  refine sum_mem fun j _ => ?_
  have h : homogeneousComponent j f ∈ Pol (Fin 4) (Fr K) j :=
    homogeneousComponent_isHomogeneous j f
  rw [pol_eq_span_phi] at h
  exact span_mono (Set.image_subset_range _ _) h

/-- The derivation that moves `X j` to `X l`, kills the other variables and kills all polynomials
over the ground field. -/
theorem exists_move (j l : Fin 4) : ∃ (D : Derivation ℤ (Sf K) (Sf K))
    (D₀ : Derivation ℤ (Fr K) (Fr K)), (∀ c, D (C c) = C (D₀ c)) ∧
      (∀ m, D (X m) = if m = j then X l else 0) ∧ (∀ u, D (phi K u) = 0) ∧
      (∀ c : K, D₀ (algebraMap K _ c) = 0) ∧
      ∀ k m, D₀ (gmat K k m) = if m = l then - gmat K k j else 0 := by
  let δ : Derivation K (Par K) (Par K) :=
    mkDerivation K fun p : Fin 4 × Fin 4 => if p.2 = l then - X (p.1, j) else 0
  obtain ⟨D₀, h0⟩ := exists_derivation_fraction (Fr K) (δ.restrictScalars ℤ)
  obtain ⟨D, h1, h2⟩ := exists_derivation_polynomial D₀
    fun m : Fin 4 => if m = j then (X l : Sf K) else 0
  have h3 : ∀ k m, D₀ (gmat K k m) = if m = l then - gmat K k j else 0 := by
    intro k m
    rw [gmat_apply, h0]
    change algebraMap _ _ (δ (X (k, m))) = _
    rw [mkDerivation_X]
    split_ifs with h
    · rw [map_neg, gmat_apply]
    · rw [map_zero]
  have h4 : ∀ c : K, D₀ (algebraMap K _ c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply K (Par K) (Fr K), h0]
    change algebraMap _ _ (δ (algebraMap K _ c)) = _
    rw [Derivation.map_algebraMap, map_zero]
  refine ⟨D, D₀, h1, h2, fun u => ?_, h4, h3⟩
  have h5 : ∀ c f, D (c • f) = C (D₀ c) * f + C c * D f := by
    intro c f
    rw [smul_eq_C_mul, Derivation.leibniz, h1, smul_eq_mul, smul_eq_mul]
    ring
  induction u using MvPolynomial.induction_on with
  | C a =>
    have : phi K (C a) = C (algebraMap K _ a) := by
      rw [phi_apply, map_C]
      exact (psi K).commutes _
    rw [this, h1, h4, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, phi_X, map_sum]
    simp only [h5, h2, h3, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [Finset.sum_add_distrib]
    simp only [apply_ite C, map_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, map_neg]
    ring

/-- The derivation that moves `X j` to `X l`. -/
noncomputable def move (j l : Fin 4) : Derivation ℤ (Sf K) (Sf K) := (exists_move j l).choose

/-- The action of `move j l` on the coefficients. -/
noncomputable def move₀ (j l : Fin 4) : Derivation ℤ (Fr K) (Fr K) :=
  (exists_move (K := K) j l).choose_spec.choose

theorem move_C (j l : Fin 4) (c : Fr K) : move j l (C c) = C (move₀ j l c) :=
  (exists_move (K := K) j l).choose_spec.choose_spec.1 c

theorem move_X (j l m : Fin 4) : move (K := K) j l (X m) = if m = j then X l else 0 :=
  (exists_move (K := K) j l).choose_spec.choose_spec.2.1 m

theorem move_phi (j l : Fin 4) (u : MvPolynomial (Fin 4) K) : move j l (phi K u) = 0 :=
  (exists_move (K := K) j l).choose_spec.choose_spec.2.2.1 u

theorem move₀_algebraMap (j l : Fin 4) (c : K) : move₀ j l (algebraMap K (Fr K) c) = 0 :=
  (exists_move (K := K) j l).choose_spec.choose_spec.2.2.2.1 c

theorem move₀_gmat (j l k m : Fin 4) :
    move₀ j l (gmat K k m) = if m = l then - gmat K k j else 0 :=
  (exists_move (K := K) j l).choose_spec.choose_spec.2.2.2.2 k m

theorem move_smul (j l : Fin 4) (c : Fr K) (f : Sf K) :
    move j l (c • f) = move₀ j l c • f + c • move j l f := by
  rw [smul_eq_C_mul, Derivation.leibniz, move_C, smul_eq_mul, smul_eq_mul, smul_eq_C_mul,
    smul_eq_C_mul]
  ring

theorem move_preserves (j l : Fin 4) : PreservesDegree (move (K := K) j l) := by
  intro n f hf
  rw [pol_eq_span_phi] at hf
  refine span_induction (p := fun f _ => move j l f ∈ Pol (Fin 4) (Fr K) n) ?_
    (by rw [map_zero]; exact zero_mem _) (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha' ha => ?_) hf
  · rintro _ ⟨u, -, rfl⟩
    rw [move_phi]
    exact zero_mem _
  · rw [move_smul]
    rw [← pol_eq_span_phi] at ha'
    exact add_mem (smul_mem _ _ ha') (smul_mem _ _ ha)

/-- A functional over the ground field in the generic coordinates. -/
noncomputable def lift (Φ : Fun (Fin 4) K) : Fun (Fin 4) (Fr K) :=
  (ext (Fr K) Φ).comp (psi K).symm.toLinearMap

theorem lift_phi (Φ : Fun (Fin 4) K) (u : MvPolynomial (Fin 4) K) :
    lift Φ (phi K u) = algebraMap K _ (Φ u) := by
  change ext (Fr K) Φ ((psi K).symm (psi K _)) = _
  rw [(psi K).symm_apply_apply, ext_map]

theorem lift_mem {Φ : Fun (Fin 4) K} {e : ℕ} (hΦ : Φ ∈ Form (Fin 4) K e) :
    lift Φ ∈ Form (Fin 4) (Fr K) e :=
  fun i hi _ hg => ext_mem (L := Fr K) hΦ i hi _ (psi_symm_mem_pol hg)

theorem lift_move (Φ : Fun (Fin 4) K) (j l : Fin 4) (f : Sf K) :
    lift Φ (move j l f) = move₀ j l (lift Φ f) := by
  have hf : f ∈ span (Fr K) (Set.range (phi K)) := by rw [span_phi]; exact mem_top
  refine span_induction (p := fun f _ => lift Φ (move j l f) = move₀ j l (lift Φ f)) ?_
    (by simp) (fun a b _ _ ha hb => by simp only [map_add, ha, hb]) (fun c a _ ha => ?_) hf
  · rintro _ ⟨u, rfl⟩
    rw [move_phi, lift_phi, move₀_algebraMap, map_zero]
  · rw [move_smul, map_add, map_smul, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- The ideal of a form over the ground field, in the generic coordinates. -/
noncomputable abbrev gen (Φ : Fun (Fin 4) K) : Ideal (Sf K) := kerIdeal (lift Φ)

theorem move_mem_gen {Φ : Fun (Fin 4) K} (j l : Fin 4) {f : Sf K} (hf : f ∈ gen Φ) :
    move j l f ∈ gen Φ := by
  rw [mem_kerIdeal] at hf ⊢
  intro u
  have h1 := lift_move Φ j l (f * u)
  rw [hf, map_zero, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, hf, zero_add,
    mul_comm] at h1
  exact h1

theorem phi_mem_gen {Φ : Fun (Fin 4) K} {u : MvPolynomial (Fin 4) K} :
    phi K u ∈ gen Φ ↔ u ∈ kerIdeal Φ := by
  rw [mem_kerIdeal, mem_kerIdeal]
  constructor
  · intro h v
    have := h (phi K v)
    rw [← map_mul, lift_phi] at this
    exact (map_eq_zero _).1 this
  · intro h f
    have hf : f ∈ span (Fr K) (Set.range (phi K)) := by rw [span_phi]; exact mem_top
    refine span_induction (p := fun f _ => lift Φ (phi K u * f) = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero]) (fun c a _ ha => ?_) hf
    · rintro _ ⟨v, rfl⟩
      rw [← map_mul, lift_phi, h, map_zero]
    · rw [mul_smul_comm, map_smul, ha, smul_zero]

theorem finrank_map_flip {F : Type*} [Field F] {σ : Type*} [Finite σ] (Φ : Fun σ F) (j : ℕ) :
    finrank F ((Pol σ F j).map (con.flip Φ)) = hilbertFunction (kerIdeal Φ) j := by
  have h1 := finrank_map_add (Pol σ F j) (con.flip Φ)
  have h2 := finrank_quo_add (kerIdeal Φ) (Pol σ F j)
  have h3 : Pol σ F j ⊓ LinearMap.ker (con.flip Φ) =
      Pol σ F j ⊓ (kerIdeal Φ).restrictScalars F := by
    ext f
    refine and_congr_right fun _ => ?_
    change con f Φ = 0 ↔ f ∈ kerIdeal Φ
    rw [mem_kerIdeal]
    exact ⟨fun h u => LinearMap.congr_fun h u, fun h => LinearMap.ext h⟩
  rw [h3] at h1
  rw [finrank_quo_pol] at h2
  omega

theorem hilbertFunction_ext {F : Type*} [Field F] {σ : Type*} [Finite σ] (L : Type*) [Field L]
    [Algebra F L] {Φ : Fun σ F} {e j : ℕ} (hΦ : Φ ∈ Form σ F e) (hj : j ≤ e) :
    hilbertFunction (kerIdeal (ext L Φ)) j = hilbertFunction (kerIdeal Φ) j := by
  have h1 := finrank_contractions_ext (L := L) hΦ (Nat.add_sub_cancel' hj)
    (fun d : {d : σ →₀ ℕ // d.degree = j} => monomial d.1 (1 : F))
    fun d => isHomogeneous_monomial 1 d.2
  have h0 : Set.range (fun d : {d : σ →₀ ℕ // d.degree = j} =>
      map (algebraMap F L) (monomial d.1 (1 : F))) =
      Set.range fun d : {d : σ →₀ ℕ // d.degree = j} => monomial d.1 (1 : L) :=
    congrArg Set.range (funext fun d => by rw [map_monomial, map_one])
  have h2 : finrank L ((Pol σ L j).map (con.flip (ext L Φ))) =
      finrank F ((Pol σ F j).map (con.flip Φ)) := by
    rw [pol_eq_span, pol_eq_span, ← h0]
    exact h1
  rwa [finrank_map_flip, finrank_map_flip] at h2

theorem hilbertFunction_gen {Φ : Fun (Fin 4) K} {e : ℕ} (hΦ : Φ ∈ Form (Fin 4) K e)
    (j : ℕ) :
    hilbertFunction (gen Φ) j = hilbertFunction (kerIdeal Φ) j := by
  rcases lt_or_ge e j with hj | hj
  · have h1 : ∀ {L : Type _} [Field L] {Ψ : Fun (Fin 4) L}, Ψ ∈ Form (Fin 4) L e →
        hilbertFunction (kerIdeal Ψ) j = 0 := by
      intro L _ Ψ hΨ
      have h2 := finrank_quo_add (kerIdeal Ψ) (Pol (Fin 4) L j)
      rw [inf_eq_left.2 (fun f hf => mem_kerIdeal_of_lt hΨ hj hf), finrank_quo_pol] at h2
      omega
    rw [h1 (lift_mem hΦ), ← finrank_map_flip, eq_comm, Submodule.finrank_eq_zero, eq_bot_iff]
    rintro _ ⟨f, hf, rfl⟩
    exact ZanelloLevelInterval.con_eq_zero_of_lt hΦ hj hf
  · rw [← hilbertFunction_ext (Fr K) hΦ hj, ← finrank_quo_pol, ← finrank_quo_pol]
    have h2 := finrank_quo_add (gen Φ) (Pol (Fin 4) (Fr K) j)
    have h3 := finrank_quo_add (kerIdeal (ext (Fr K) Φ)) (Pol (Fin 4) (Fr K) j)
    have h4 : (Pol (Fin 4) (Fr K) j ⊓ (kerIdeal (ext (Fr K) Φ)).restrictScalars (Fr K)).map
        (psi K).toLinearMap = Pol (Fin 4) (Fr K) j ⊓ (gen Φ).restrictScalars (Fr K) := by
      apply le_antisymm
      · rintro _ ⟨f, ⟨hf, hfI⟩, rfl⟩
        refine ⟨psi_mem_pol hf, mem_kerIdeal.2 fun u => ?_⟩
        have := mem_kerIdeal.1 hfI ((psi K).symm u)
        change ext (Fr K) Φ ((psi K).symm (psi K f * u)) = 0
        rwa [map_mul, (psi K).symm_apply_apply]
      · rintro f ⟨hf, hfI⟩
        refine ⟨(psi K).symm f, ⟨psi_symm_mem_pol hf, mem_kerIdeal.2 fun u => ?_⟩,
          (psi K).apply_symm_apply f⟩
        have := mem_kerIdeal.1 hfI (psi K u)
        change ext (Fr K) Φ ((psi K).symm (f * psi K u)) = 0 at this
        rwa [map_mul, (psi K).symm_apply_apply] at this
    have h5 : finrank (Fr K) ↥(Pol (Fin 4) (Fr K) j ⊓ (gen Φ).restrictScalars (Fr K)) =
        finrank (Fr K) ↥(Pol (Fin 4) (Fr K) j ⊓
          (kerIdeal (ext (Fr K) Φ)).restrictScalars (Fr K)) := by
      rw [← h4]
      exact LinearEquiv.finrank_map_eq (psi K).toLinearEquiv _
    omega

end Frame

end GorensteinFourSI
