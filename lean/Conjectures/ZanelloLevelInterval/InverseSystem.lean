import Conjectures.ZanelloLevelInterval.Contraction

/-!
# Level algebras and spaces of forms

Level algebras of socle degree `e` correspond to nonzero spaces of forms of degree `e`. The Hilbert
function in degree `j` is the dimension of the span of the contractions of degree `j`.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {σ : Type*}

theorem hilbertFunction_add [Finite σ] (I : Ideal (MvPolynomial σ K)) (j : ℕ) :
    hilbertFunction I j + finrank K ↥(Pol σ K j ⊓ I.restrictScalars K) =
      finrank K (Pol σ K j) := by
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (Pol σ K j)
  have h := f.finrank_range_add_finrank_ker
  have h1 : LinearMap.range f = gradedPiece I j := LinearMap.range_domRestrict _ _
  have h2 : (LinearMap.ker f).map (Pol σ K j).subtype = Pol σ K j ⊓ I.restrictScalars K := by
    ext g
    simp [f, Ideal.Quotient.eq_zero_iff_mem, and_comm]
  rw [h1] at h
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h

theorem mem_of_isHomogeneous {I : Ideal (MvPolynomial σ K)}
    (h : I.IsHomogeneous (homogeneousSubmodule σ K)) {j i : ℕ} (hij : i ≠ j)
    {g g' : MvPolynomial σ K} (hg : g ∈ Pol σ K j) (hg' : g' ∈ Pol σ K i) (hgg : g - g' ∈ I) :
    g ∈ I := by
  classical
  have := homogeneousComponent_mem_of_mem h hgg j
  rwa [map_sub, homogeneousComponent_of_mem hg, homogeneousComponent_of_mem hg', ite_eq_left rfl,
    ite_eq_right hij.symm, sub_zero] at this

/-- Contraction of a form by a polynomial of too large degree is zero. -/
theorem con_eq_zero_of_lt {F : Fun σ K} {e i : ℕ} (hF : F ∈ Form σ K e) (hi : e < i)
    {g : MvPolynomial σ K} (hg : g ∈ Pol σ K i) : con g F = 0 := by
  refine LinearMap.ext fun u => ?_
  rw [con_apply, ← sum_homogeneousComponent u, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun l _ => hF (i + l) (by omega) _
    (IsHomogeneous.mul hg (homogeneousComponent_isHomogeneous l u))

theorem apply_mul_component {F : Fun σ K} {e i l : ℕ} (hF : F ∈ Form σ K e) (h : i + l = e)
    (g : MvPolynomial σ K) {u : MvPolynomial σ K} (hu : u ∈ Pol σ K l) :
    F (homogeneousComponent i g * u) = F (g * u) := by
  classical
  conv_rhs => rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
  by_cases hj : i ∈ Finset.range (g.totalDegree + 1)
  · refine (Finset.sum_eq_single (f := fun j => F (homogeneousComponent j g * u)) i
      (fun j _ hj => ?_) (fun h => absurd hj h)).symm
    exact hF (j + l) (by omega) _ (IsHomogeneous.mul (homogeneousComponent_isHomogeneous j g) hu)
  · rw [homogeneousComponent_eq_zero i g (by simpa [Nat.lt_succ_iff] using hj), zero_mul, map_zero]
    refine (Finset.sum_eq_zero fun j hj' => hF (j + l) ?_ _
      (IsHomogeneous.mul (homogeneousComponent_isHomogeneous j g) hu)).symm
    rintro h'
    obtain rfl : j = i := by omega
    exact hj hj'

theorem con_component {F : Fun σ K} {e : ℕ} (hF : F ∈ Form σ K e) {g : MvPolynomial σ K}
    (hg : con g F = 0) (i : ℕ) : con (homogeneousComponent i g) F = 0 := by
  rcases lt_or_ge e i with hi | hi
  · exact con_eq_zero_of_lt hF hi (homogeneousComponent_isHomogeneous i g)
  · refine form_eq_zero (con_mem hF (homogeneousComponent_isHomogeneous i g)
      (Nat.add_sub_cancel' hi)) fun u hu => ?_
    rw [con_apply, apply_mul_component hF (Nat.add_sub_cancel' hi) g hu]
    exact LinearMap.congr_fun hg u

theorem ann_isHomogeneous {W : Submodule K (Fun σ K)} {e : ℕ} (hW : W ≤ Form σ K e) :
    (ann W).IsHomogeneous (homogeneousSubmodule σ K) := by
  intro i g hg F hF
  have := con_component (hW hF) (hg F hF) i
  rwa [← decomposition.decompose'_apply] at this

/-- A functional killed by all variables vanishes on polynomials of positive degree. -/
theorem apply_eq_zero_of_con_X {G : Fun σ K} (hG : ∀ i, con (X i) G = 0) {l : ℕ} (hl : l ≠ 0)
    {u : MvPolynomial σ K} (hu : u ∈ Pol σ K l) : G u = 0 := by
  classical
  rw [u.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd' : d.degree = l := by
    by_contra h
    exact (mem_support_iff.1 hd) (IsHomogeneous.coeff_eq_zero hu h)
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    have : d = 0 := Finsupp.ext h
    subst this
    simp at hd'
    exact hl hd'.symm
  have : monomial d (u.coeff d) = X i * monomial (d - Finsupp.single i 1) (u.coeff d) := by
    rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
    simpa [Nat.one_le_iff_ne_zero] using hi
  rw [this]
  exact LinearMap.congr_fun (hG i) _

theorem pol_le_ann {W : Submodule K (Fun σ K)} {e j : ℕ} (hW : W ≤ Form σ K e) (hj : e < j) :
    ∀ g ∈ Pol σ K j, g ∈ ann W := fun _ hg _ hF => con_eq_zero_of_lt (hW hF) hj hg

theorem sum_component_mem {I : Ideal (MvPolynomial σ K)} {e : ℕ} {g : MvPolynomial σ K}
    (h : ∀ j, j ≠ e → homogeneousComponent j g ∈ I) : g - homogeneousComponent e g ∈ I := by
  classical
  have : g - homogeneousComponent e g =
      ∑ j ∈ (Finset.range (g.totalDegree + 1)).erase e, homogeneousComponent j g := by
    rw [sub_eq_iff_eq_add]
    by_cases he : e ∈ Finset.range (g.totalDegree + 1)
    · rw [Finset.sum_erase_add _ (fun j => homogeneousComponent j g) he, sum_homogeneousComponent]
    · rw [Finset.erase_eq_of_notMem he, sum_homogeneousComponent,
        homogeneousComponent_eq_zero e g (by simpa [Nat.lt_succ_iff] using he), add_zero]
  rw [this]
  exact I.sum_mem fun j hj => h j (Finset.ne_of_mem_erase hj)

theorem ann_isLevelAlgebra [Finite σ] {W : Submodule K (Fun σ K)} {e : ℕ} (hW : W ≤ Form σ K e)
    (h0 : W ≠ ⊥) : IsLevelAlgebra (ann W) e where
  homogeneous := ann_isHomogeneous hW
  artinian := by
    have htop : (⊤ : Submodule K (MvPolynomial σ K ⧸ ann W)) =
        ⨆ j : Fin (e + 1), gradedPiece (ann W) j := by
      refine (eq_top_iff.2 fun a _ => ?_).symm
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← sum_homogeneousComponent g, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rcases lt_or_ge e j with hj | hj
      · rw [Ideal.Quotient.eq_zero_iff_mem.2
          (pol_le_ann hW hj _ (homogeneousComponent_isHomogeneous j g))]
        exact zero_mem _
      · exact Submodule.mem_iSup_of_mem (⟨j, by omega⟩ : Fin (e + 1))
          ⟨_, homogeneousComponent_isHomogeneous j g, rfl⟩
    refine ⟨htop ▸ Submodule.fg_iSup _ fun j => ?_⟩
    exact (homogeneousSubmodule_fg (σ := σ) (R := K) _).map _
  top_ne_bot := by
    intro hb
    apply h0
    have h1 := hilbertFunction_add (ann W) e
    have h2 := finrank_der_add_ann hW (zero_add e)
    have h3 : hilbertFunction (ann W) e = 0 := by rw [hilbertFunction, hb, finrank_bot]
    have : FiniteDimensional K (Der 0 W) := finite_of_le_form (der_le_form hW (zero_add e))
    have h4 : Der 0 W = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [eq_bot_iff, ← h4]
    intro F hF
    rw [← con_one F]
    exact con_mem_der (isHomogeneous_one σ K) hF
  socle_eq := by
    ext a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    constructor
    · intro ha
      have ha' : ∀ F ∈ W, ∀ i, con (X i) (con g F) = 0 := fun F hF i => by
        rw [← con_mul]
        have : X i * g ∈ ann W :=
          Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact ha i)
        exact mem_ann.1 this F hF
      refine ⟨homogeneousComponent e g, homogeneousComponent_isHomogeneous e g, ?_⟩
      refine (Ideal.Quotient.eq.2 (sum_component_mem fun j hj => ?_)).symm
      intro F hF
      rcases lt_or_gt_of_ne hj with hj | hj
      · refine form_eq_zero (con_mem (hW hF) (homogeneousComponent_isHomogeneous j g)
          (Nat.add_sub_cancel' hj.le)) fun u hu => ?_
        rw [con_apply, apply_mul_component (hW hF) (Nat.add_sub_cancel' hj.le) g hu]
        exact apply_eq_zero_of_con_X (ha' F hF) (by omega) hu
      · exact pol_le_ann hW hj _ (homogeneousComponent_isHomogeneous j g) F hF
    · rintro ⟨g', hg', hgg⟩ i
      rw [← hgg]
      change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact pol_le_ann hW (by omega : e < 1 + e) _ (IsHomogeneous.mul (isHomogeneous_X K i) hg')

theorem pol_le_of_level {I : Ideal (MvPolynomial σ K)} {e j : ℕ} (hI : IsLevelAlgebra I e)
    (hj : e < j) : ∀ g ∈ Pol σ K j, g ∈ I := by
  classical
  have step : ∀ j, e < j → (∀ g ∈ Pol σ K (j + 1), g ∈ I) → ∀ g ∈ Pol σ K j, g ∈ I := by
    intro j hj h g hg
    have : Ideal.Quotient.mk I g ∈ gradedPiece I e := by
      rw [← hI.socle_eq]
      intro i
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact h _ (by rw [add_comm]; exact IsHomogeneous.mul (isHomogeneous_X K i) hg)
    obtain ⟨g', hg', hgg⟩ := this
    exact mem_of_isHomogeneous hI.homogeneous hj.ne hg hg' (Ideal.Quotient.eq.1 hgg.symm)
  have hfin : {j | ¬ ∀ g ∈ Pol σ K j, g ∈ I}.Finite := by
    have hch : ∀ j : {j | ¬ ∀ g ∈ Pol σ K j, g ∈ I}, ∃ g ∈ Pol σ K j.1, g ∉ I := by
      rintro ⟨j, hj⟩
      simpa using hj
    choose g hg hgI using hch
    have hli : LinearIndependent K fun j => Ideal.Quotient.mkₐ K I (g j) := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hc' : ∑ j ∈ s, c j • g j ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hc]
        exact (map_sum (Ideal.Quotient.mkₐ K I) _ _).trans (by simp only [map_smul])
      have h1 := homogeneousComponent_mem_of_mem hI.homogeneous hc' i.1
      rw [map_sum, Finset.sum_eq_single i] at h1
      · rw [map_smul, homogeneousComponent_of_mem (hg i), ite_eq_left rfl] at h1
        by_contra hci
        refine hgI i ?_
        have := (I.restrictScalars K).smul_mem (c i)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hci, one_smul] at this
      · intro j _ hj
        rw [map_smul, homogeneousComponent_of_mem (hg j), ite_eq_right, smul_zero]
        exact fun h => hj (Subtype.ext h.symm)
      · exact fun h => absurd hi h
    have := hI.artinian
    have : Finite {j | ¬ ∀ g ∈ Pol σ K j, g ∈ I} := hli.finite_of_isNoetherian
    exact Set.toFinite _
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hbig : ∀ j, N < j → ∀ g ∈ Pol σ K j, g ∈ I := by
    intro j hj
    by_contra h
    exact absurd (hN h) (by omega)
  have : ∀ d j, e < j → N + 1 ≤ j + d → ∀ g ∈ Pol σ K j, g ∈ I := by
    intro d
    induction d with
    | zero => exact fun j _ hj => hbig j (by omega)
    | succ d ih => exact fun j hj hd => step j hj (ih (j + 1) (by omega) (by omega))
  exact this (N + 1) j hj (by omega)

/-- The forms of degree `e` that vanish on `I`. -/
noncomputable def dualForms (I : Ideal (MvPolynomial σ K)) (e : ℕ) : Submodule K (Fun σ K) :=
  Form σ K e ⊓ (I.restrictScalars K).dualAnnihilator

theorem mem_ann_dualForms {I : Ideal (MvPolynomial σ K)} {e : ℕ} (hI : IsLevelAlgebra I e)
    (d : ℕ) : ∀ j, j + d = e → ∀ g ∈ Pol σ K j, g ∈ ann (dualForms I e) → g ∈ I := by
  classical
  induction d with
  | zero =>
    rintro j rfl g hg hgW
    by_contra hgI
    obtain ⟨φ, hφ, hφI⟩ := Submodule.exists_le_ker_of_notMem
      (p := I.restrictScalars K) (v := g) hgI
    have hF : φ ∘ₗ homogeneousComponent (j + 0) ∈ dualForms I (j + 0) := by
      refine ⟨fun i hi u hu => ?_, ?_⟩
      · have : j ≠ i := by omega
        simp [homogeneousComponent_of_mem hu, this]
      · rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
        intro u hu
        exact hφI (homogeneousComponent_mem_of_mem hI.homogeneous hu _)
    have := LinearMap.congr_fun (hgW _ hF) 1
    rw [con_apply, mul_one] at this
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [homogeneousComponent_of_mem hg, ite_eq_left (by simp)] at this
    exact hφ this
  | succ d ih =>
    intro j hj g hg hgW
    have : Ideal.Quotient.mk I g ∈ gradedPiece I e := by
      rw [← hI.socle_eq]
      intro i
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact ih (1 + j) (by omega) _ (IsHomogeneous.mul (isHomogeneous_X K i) hg)
        (Ideal.mul_mem_left _ _ hgW)
    obtain ⟨g', hg', hgg⟩ := this
    exact mem_of_isHomogeneous hI.homogeneous (by omega) hg hg' (Ideal.Quotient.eq.1 hgg.symm)

/-- A nonzero space of forms of degree `e` whose contractions have dimensions given by `h`. -/
structure IsSystem (W : Submodule K (Fun σ K)) (e : ℕ) (h : ℕ → ℕ) : Prop where
  le_form : W ≤ Form σ K e
  ne_bot : W ≠ ⊥
  finrank_eq : ∀ m j, m + j = e → finrank K (Der m W) = h j
  eq_zero : ∀ j, e < j → h j = 0

theorem IsSystem.exists_level [Finite σ] {W : Submodule K (Fun σ K)} {e : ℕ} {h : ℕ → ℕ}
    (hW : IsSystem W e h) :
    ∃ I : Ideal (MvPolynomial σ K), IsLevelAlgebra I e ∧ ∀ j, hilbertFunction I j = h j := by
  refine ⟨ann W, ann_isLevelAlgebra hW.le_form hW.ne_bot, fun j => ?_⟩
  have h1 := hilbertFunction_add (ann W) j
  rcases lt_or_ge e j with hj | hj
  · have : Pol σ K j ⊓ (ann W).restrictScalars K = Pol σ K j :=
      inf_eq_left.2 (pol_le_ann hW.le_form hj)
    rw [this] at h1
    rw [hW.eq_zero j hj]
    omega
  · have h2 := finrank_der_add_ann hW.le_form (Nat.sub_add_cancel hj)
    rw [hW.finrank_eq _ _ (Nat.sub_add_cancel hj)] at h2
    omega

theorem IsLevelAlgebra.isSystem [Finite σ] {I : Ideal (MvPolynomial σ K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) : IsSystem (dualForms I e) e (hilbertFunction I) := by
  have hle : dualForms I e ≤ Form σ K e := inf_le_left
  have hI' : ∀ g ∈ I, g ∈ ann (dualForms I e) := by
    intro g hg F hF
    refine LinearMap.ext fun u => ?_
    exact (Submodule.mem_dualAnnihilator _).1 hF.2 _ (I.mul_mem_right u hg)
  refine ⟨hle, fun h0 => hI.top_ne_bot ?_, fun m j hj => ?_, fun j hj => ?_⟩
  · rw [eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_ann_dualForms hI 0 e rfl g hg ?_)
    intro F hF
    rw [h0, Submodule.mem_bot] at hF
    rw [hF, map_zero]
  · have h1 := hilbertFunction_add I j
    have h2 := finrank_der_add_ann hle hj
    have h3 : Pol σ K j ⊓ (ann (dualForms I e)).restrictScalars K =
        Pol σ K j ⊓ I.restrictScalars K := by
      ext g
      exact and_congr_right fun hg =>
        ⟨mem_ann_dualForms hI m j (by omega) g hg, hI' g⟩
    rw [h3] at h2
    omega
  · have h1 := hilbertFunction_add I j
    have : Pol σ K j ⊓ I.restrictScalars K = Pol σ K j := inf_eq_left.2 (pol_le_of_level hI hj)
    rw [this] at h1
    omega

/-- Level Hilbert functions are the dimension sequences of the contractions of spaces of forms. -/
theorem isLevelHilbert_iff {e : ℕ} {h : ℕ → ℕ} :
    IsLevelHilbert K e h ↔ ∃ (n : ℕ) (W : Submodule K (Fun (Fin n) K)), IsSystem W e h := by
  constructor
  · rintro ⟨n, I, hI, hh⟩
    obtain rfl : hilbertFunction I = h := funext hh
    exact ⟨n, _, hI.isSystem⟩
  · rintro ⟨n, W, hW⟩
    exact ⟨n, hW.exists_level⟩

end ZanelloLevelInterval
