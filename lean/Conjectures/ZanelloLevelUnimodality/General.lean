import Conjectures.ZanelloLevelInterval.Blocks
import Conjectures.ZanelloLevelInterval.Generic
import Conjectures.ZanelloLevelUnimodality.Plane

/-!
# General functionals

Lemma 4: let `φ` be a map from the polynomial ring to a domain and let `van φ l` be the functionals
of degree `l` that factor through `φ`. For elements `ρ_v` with `φ (ρ_v) ≠ 0` the contractions of
general members `F_v` of `van φ e` by the multiples of `ρ_v` of the right degrees have the largest
dimension that is possible (`general_rank`). The dimension count over the algebraic closure in the
written proof is replaced by the behaviour of a map of maximal rank under small changes, which works
over every infinite field.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

/-! ### Properties of general vectors -/

/-- A nonempty property that is invariant under scaling and persists on every line through a vector
with the property, up to finitely many points. -/
structure General {E : Type*} [AddCommGroup E] [Module K E] (Q : E → Prop) : Prop where
  nonempty : ∃ F, Q F
  line : ∀ F G, Q F → {c : K | ¬ Q (F + c • G)}.Finite
  smul : ∀ F, ∀ c : K, c ≠ 0 → Q F → Q (c • F)

namespace General

variable {E E' : Type*} [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']

theorem and [Infinite K] {Q Q' : E → Prop} (h : General (K := K) Q) (h' : General (K := K) Q') :
    General (K := K) fun F => Q F ∧ Q' F where
  nonempty := by
    obtain ⟨F, hF⟩ := h.nonempty
    obtain ⟨G, hG⟩ := h'.nonempty
    have h1 : {c : K | ¬ Q' (G + c⁻¹ • F)}.Finite :=
      (h'.line G F hG).preimage inv_injective.injOn
    obtain ⟨c, hc⟩ := (((h.line F G hF).union h1).union
      (Set.finite_singleton (0 : K))).infinite_compl.nonempty
    simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
      Set.mem_singleton_iff] at hc
    refine ⟨F + c • G, hc.1.1, ?_⟩
    have h2 := h'.smul _ c hc.2 hc.1.2
    rwa [smul_add, smul_smul, mul_inv_cancel₀ hc.2, one_smul, add_comm] at h2
  line F G hF := ((h.line F G hF.1).union (h'.line F G hF.2)).subset fun c hc => by
    by_contra h1
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h1
    exact hc h1
  smul F c hc hF := ⟨h.smul F c hc hF.1, h'.smul F c hc hF.2⟩

theorem forall_mem [Infinite K] {ι : Type*} (s : Finset ι) {Q : ι → E → Prop}
    (h : ∀ i ∈ s, General (K := K) (Q i)) : General (K := K) fun F => ∀ i ∈ s, Q i F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩,
      fun F G _ => by simp, fun F c _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).and
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.forall_mem_insert] using h1

/-- A general vector has general coordinates. -/
theorem comp {Q : E → Prop} (h : General (K := K) Q) (π : E' →ₗ[K] E)
    (hπ : Function.Surjective π) : General (K := K) fun F => Q (π F) where
  nonempty := by
    obtain ⟨F, hF⟩ := h.nonempty
    obtain ⟨F', rfl⟩ := hπ F
    exact ⟨F', hF⟩
  line F G hF := by
    simp only [map_add, map_smul]
    exact h.line _ _ hF
  smul F c hc hF := by
    rw [map_smul]
    exact h.smul _ c hc hF

/-- Having large rank is a general property. -/
theorem rank {V D : Type*} [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (T : E →ₗ[K] V →ₗ[K] D) (U : Submodule K V) [FiniteDimensional K U] {r : ℕ}
    (h : ∃ F, r ≤ finrank K (U.map (T F))) :
    General (K := K) fun F => r ≤ finrank K (U.map (T F)) where
  nonempty := h
  line F G hF := (finrank_map_perturb U (T F) (T G)).subset fun c hc => by
    have h1 : T (F + c • G) = T F + c • T G := by rw [map_add, map_smul]
    rw [Set.mem_ofPred_eq, h1, not_le] at hc
    exact hc.trans_le hF
  smul F c hc hF := by
    rwa [map_smul, Submodule.map_smul _ _ c hc]

end General

/-! ### Functionals that factor through a map to a domain -/

section Van

variable {σ D : Type*} [CommRing D] [Algebra K D] (φ : MvPolynomial σ K →ₐ[K] D)

/-- The functionals of degree `l` that vanish on the kernel of `φ`. -/
noncomputable def van (l : ℕ) : Submodule K (Fun σ K) where
  carrier := {F | F ∈ Form σ K l ∧ ∀ g ∈ Pol σ K l, φ g = 0 → F g = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun g hg h0 => by
    rw [LinearMap.add_apply, h.2 g hg h0, h'.2 g hg h0, add_zero]⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ _ h.1, fun g hg h0 => by
    rw [LinearMap.smul_apply, h.2 g hg h0, smul_zero]⟩

/-- The dimension of the image of the polynomials of degree `l`. -/
noncomputable def hilb (l : ℕ) : ℕ := finrank K ((Pol σ K l).map φ.toLinearMap)

variable {φ}

theorem van_le_form (l : ℕ) : van φ l ≤ Form σ K l := fun _ h => h.1

instance [Finite σ] (l : ℕ) : FiniteDimensional K (van φ l) := finite_of_le_form (van_le_form l)

theorem con_mem_van {j l e : ℕ} (h : j + l = e) {F : Fun σ K} (hF : F ∈ van φ e)
    {g : MvPolynomial σ K} (hg : g ∈ Pol σ K j) : con g F ∈ van φ l := by
  subst h
  refine ⟨con_mem hF.1 hg rfl, fun u hu h0 => hF.2 _ (IsHomogeneous.mul hg hu) ?_⟩
  change φ (g * u) = 0
  rw [map_mul, h0, mul_zero]

theorem con_eq_zero_of_ker {j l e : ℕ} (h : j + l = e) {F : Fun σ K} (hF : F ∈ van φ e)
    {g : MvPolynomial σ K} (hg : g ∈ Pol σ K j) (h0 : φ g = 0) : con g F = 0 := by
  subst h
  refine form_eq_zero (con_mem hF.1 hg rfl) fun u hu => hF.2 _ (IsHomogeneous.mul hg hu) ?_
  change φ (g * u) = 0
  rw [map_mul, h0, zero_mul]

theorem perp_van (l : ℕ) : perp l (van φ l) = Pol σ K l ⊓ LinearMap.ker φ.toLinearMap := by
  classical
  apply le_antisymm
  · rintro g ⟨hg, hg'⟩
    refine ⟨hg, ?_⟩
    by_contra hne
    obtain ⟨f, hf, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K D))
      (v := φ g) (by simpa using hne)
    have hF : f ∘ₗ φ.toLinearMap ∘ₗ homogeneousComponent l ∈ van φ l := by
      refine ⟨fun i hi u hu => ?_, fun u hu h0 => ?_⟩
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, homogeneousComponent_of_mem hu,
          ite_eq_right (Ne.symm hi), map_zero, map_zero]
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, homogeneousComponent_of_mem hu,
          ite_eq_left rfl, AlgHom.toLinearMap_apply, h0, map_zero]
    have := (Submodule.mem_dualCoannihilator _).1 hg' _ hF
    rw [LinearMap.comp_apply, LinearMap.comp_apply, homogeneousComponent_of_mem hg,
      ite_eq_left rfl] at this
    exact hf this
  · exact fun g hg => ⟨hg.1, (Submodule.mem_dualCoannihilator _).2 fun F hF => hF.2 g hg.1 hg.2⟩

/-- Functionals that factor through `φ` separate the values of `φ`. -/
theorem eq_zero_of_van {l : ℕ} {g : MvPolynomial σ K} (hg : g ∈ Pol σ K l)
    (h : ∀ F ∈ van φ l, F g = 0) : φ g = 0 := by
  have : g ∈ perp l (van φ l) := ⟨hg, (Submodule.mem_dualCoannihilator _).2 h⟩
  rw [perp_van] at this
  exact this.2

theorem hilb_add_ker [Finite σ] (l : ℕ) : hilb φ l +
    finrank K ↥(Pol σ K l ⊓ LinearMap.ker φ.toLinearMap) = finrank K (Pol σ K l) :=
  rank_nullity _ _

theorem finrank_van [Finite σ] (l : ℕ) : finrank K (van φ l) = hilb φ l := by
  have h1 := finrank_add_perp (van_le_form (φ := φ) l)
  have h2 := hilb_add_ker (φ := φ) l
  rw [perp_van] at h1
  omega

/-- All functionals of lower degree are contractions. -/
theorem der_van [IsDomain D] [Finite σ] {y : MvPolynomial σ K} (hy : y ∈ Pol σ K 1) (hy0 : φ y ≠ 0)
    (k l : ℕ) : Der k (van φ (k + l)) = van φ l := by
  have hle : Der k (van φ (k + l)) ≤ van φ l := der_le.2 fun g hg F hF => con_mem_van rfl hF hg
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := finrank_add_perp (hle.trans (van_le_form l))
  have h2 := finrank_add_perp (van_le_form (φ := φ) l)
  have h3 : perp l (Der k (van φ (k + l))) ≤ perp l (van φ l) := by
    rintro f ⟨hf, hf'⟩
    rw [perp_van]
    refine ⟨hf, ?_⟩
    have hyk : y ^ k ∈ Pol σ K k := by simpa using IsHomogeneous.pow hy k
    have h4 := eq_zero_of_van (φ := φ) (IsHomogeneous.mul hyk hf) fun F hF =>
      (Submodule.mem_dualCoannihilator _).1 hf' _ (con_mem_der hyk hF)
    rw [map_mul, map_pow] at h4
    exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hy0)
  have hfin : FiniteDimensional K (perp l (van φ l)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have := Submodule.finrank_mono h3
  omega

/-! ### Lemma 4 -/

variable {ι : Type*} [Fintype ι]

/-- The sum of the contractions of the functionals `F_v` by `g_v ρ_v`. -/
noncomputable def contr (φ : MvPolynomial σ K →ₐ[K] D) (e : ℕ) (ρ : ι → MvPolynomial σ K) :
    (ι → van φ e) →ₗ[K] (ι → MvPolynomial σ K) →ₗ[K] Fun σ K :=
  LinearMap.mk₂ K (fun F g => ∑ v, con (g v * ρ v) (F v))
    (fun F F' g => by simp [Finset.sum_add_distrib])
    (fun c F g => by simp [Finset.smul_sum])
    (fun F g g' => by simp [add_mul, Finset.sum_add_distrib])
    (fun c F g => by simp [Finset.smul_sum])

theorem contr_apply (e : ℕ) (ρ : ι → MvPolynomial σ K) (F : ι → van φ e)
    (g : ι → MvPolynomial σ K) :
    contr φ e ρ F g = ∑ v, con (g v * ρ v) (F v : Fun σ K) := rfl

/-- Families of polynomials of given degrees. -/
noncomputable abbrev Fam (σ K : Type*) [Field K] {ι : Type*} (j : ι → ℕ) :
    Submodule K (ι → MvPolynomial σ K) :=
  Submodule.pi Set.univ fun v => Pol σ K (j v)

theorem finrank_fam [Finite σ] (j : ι → ℕ) :
    finrank K (Fam σ K j) = ∑ v, finrank K (Pol σ K (j v)) := by
  classical
  exact finrank_submodule_pi _

theorem finite_pi (U : ι → Submodule K (MvPolynomial σ K)) (h : ∀ v, FiniteDimensional K (U v)) :
    FiniteDimensional K (Submodule.pi Set.univ U) :=
  Module.Finite.iff_fg.2 (Submodule.fg_pi fun v => Module.Finite.iff_fg.1 (h v))

instance [Finite σ] (j : ι → ℕ) : FiniteDimensional K (Fam σ K j) :=
  finite_pi _ fun _ => inferInstance

variable {e l : ℕ} {d j : ι → ℕ} {ρ : ι → MvPolynomial σ K}

theorem contr_le (hρ : ∀ v, ρ v ∈ Pol σ K (d v)) (hj : ∀ v, l + d v + j v = e)
    (F : ι → van φ e) : (Fam σ K j).map (contr φ e ρ F) ≤ van φ l := by
  rintro _ ⟨g, hg, rfl⟩
  rw [contr_apply]
  exact sum_mem fun v _ => con_mem_van (j := j v + d v) (by have := hj v; omega) (F v).2
    (IsHomogeneous.mul (hg v trivial) (hρ v))

/-- **Lemma 4** in the form of a maximal rank. -/
theorem general_rank [IsDomain D] [Infinite K] [Finite σ] (hρ : ∀ v, ρ v ∈ Pol σ K (d v))
    (hρ0 : ∀ v, φ (ρ v) ≠ 0) (hj : ∀ v, l + d v + j v = e) :
    General (K := K) fun F : ι → van φ e =>
      min (hilb φ l) (∑ v, hilb φ (j v)) ≤ finrank K ((Fam σ K j).map (contr φ e ρ F)) := by
  classical
  refine General.rank _ _ ?_
  -- take functionals of maximal rank
  obtain ⟨F, hF⟩ : ∃ F : ι → van φ e, ∀ F', finrank K ((Fam σ K j).map (contr φ e ρ F')) ≤
      finrank K ((Fam σ K j).map (contr φ e ρ F)) := by
    have hbd : (Set.range fun F => finrank K ((Fam σ K j).map (contr φ e ρ F))).Finite := by
      refine (Set.finite_Iic (finrank K (Fam σ K j))).subset ?_
      rintro _ ⟨F, rfl⟩
      exact Submodule.finrank_map_le _ _
    obtain ⟨_, ⟨F, rfl⟩, hmax⟩ := hbd.exists_maximal (Set.range_nonempty _)
    exact ⟨F, fun F' => (le_total _ _).elim id fun h => hmax ⟨F', rfl⟩ h⟩
  refine ⟨F, ?_⟩
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  obtain ⟨h1, h2⟩ := hlt
  set R := (Fam σ K j).map (contr φ e ρ F) with hR
  have hle : R ≤ van φ l := contr_le hρ hj F
  -- a polynomial that is orthogonal to all contractions
  obtain ⟨f, hf, hf'⟩ : ∃ f ∈ perp l R, φ f ≠ 0 := by
    by_contra! hcon
    have h3 : perp l R ≤ perp l (van φ l) := by
      rw [perp_van]
      exact fun f hf => ⟨hf.1, hcon f hf⟩
    have h4 := finrank_add_perp (hle.trans (van_le_form l))
    have h5 := finrank_add_perp (van_le_form (φ := φ) l)
    have hfin : FiniteDimensional K (perp l (van φ l)) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have h6 := Submodule.finrank_mono h3
    rw [← finrank_van] at h1
    omega
  -- relations are trivial
  have h3 : Fam σ K j ⊓ LinearMap.ker (contr φ e ρ F) ≤
      Submodule.pi Set.univ fun v => Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap := by
    rintro g ⟨hg, hg0⟩ v -
    refine ⟨hg v trivial, ?_⟩
    have h4 : φ (g v * ρ v * f) = 0 := by
      have hdeg : g v * ρ v * f ∈ Pol σ K e := by
        have := IsHomogeneous.mul (IsHomogeneous.mul (hg v trivial) (hρ v)) hf.1
        rwa [show j v + d v + l = e by have := hj v; omega] at this
      refine eq_zero_of_van hdeg fun G hG => ?_
      have h5 := map_ker_le_of_maximal (Fam σ K j) (contr φ e ρ F)
        (contr φ e ρ (Pi.single v ⟨G, hG⟩)) (fun c => by
          rw [← map_smul, ← map_add]; exact hF _) hg hg0
      have h6 := (Submodule.mem_dualCoannihilator _).1 hf.2 _ h5
      rw [contr_apply, Finset.sum_eq_single v, Pi.single_eq_same] at h6
      · exact h6
      · intro v' _ hv'
        rw [Pi.single_eq_of_ne hv']
        exact map_zero _
      · exact fun h => absurd (Finset.mem_univ v) h
    rw [map_mul, map_mul] at h4
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hf')).resolve_right (hρ0 v)
  have h4 := rank_nullity (contr φ e ρ F) (Fam σ K j)
  have hfin : ∀ v, FiniteDimensional K ↥(Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) :=
    fun v => Submodule.finiteDimensional_of_le inf_le_left
  have := finite_pi _ hfin
  have h5 := Submodule.finrank_mono h3
  have h6 : finrank K (Submodule.pi Set.univ fun v =>
      Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) =
        ∑ v, finrank K ↥(Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) := finrank_submodule_pi _
  have h7 : ∑ v, hilb φ (j v) + ∑ v, finrank K ↥(Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) =
      ∑ v, finrank K (Pol σ K (j v)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hilb_add_ker _
  rw [finrank_fam, ← hR] at h4
  omega

/-- If the count allows it, general functionals generate everything. -/
theorem map_contr_eq [Finite σ] (hρ : ∀ v, ρ v ∈ Pol σ K (d v)) (hj : ∀ v, l + d v + j v = e)
    {F : ι → van φ e} (h : hilb φ l ≤ ∑ v, hilb φ (j v))
    (hF : min (hilb φ l) (∑ v, hilb φ (j v)) ≤ finrank K ((Fam σ K j).map (contr φ e ρ F))) :
    (Fam σ K j).map (contr φ e ρ F) = van φ l := by
  refine Submodule.eq_of_le_of_finrank_le (contr_le hρ hj F) ?_
  rwa [finrank_van, ← min_eq_left h]

/-- If the count allows it, general functionals have only trivial relations. -/
theorem eq_zero_of_contr [Finite σ] {F : ι → van φ e} (h : ∑ v, hilb φ (j v) ≤ hilb φ l)
    (hj : ∀ v, l + d v + j v = e) (hρ : ∀ v, ρ v ∈ Pol σ K (d v))
    (hF : min (hilb φ l) (∑ v, hilb φ (j v)) ≤ finrank K ((Fam σ K j).map (contr φ e ρ F)))
    {g : ι → MvPolynomial σ K} (hg : ∀ v, g v ∈ Pol σ K (j v)) (h0 : contr φ e ρ F g = 0) (v : ι) :
    φ (g v) = 0 := by
  classical
  rw [min_eq_right h] at hF
  let Z : Submodule K (ι → MvPolynomial σ K) :=
    Submodule.pi Set.univ fun v => Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap
  have h3 : Z ≤ Fam σ K j ⊓ LinearMap.ker (contr φ e ρ F) := by
    refine fun g hg => ⟨fun v hv => (hg v hv).1, ?_⟩
    change contr φ e ρ F g = 0
    rw [contr_apply]
    refine Finset.sum_eq_zero fun v _ => con_eq_zero_of_ker (j := j v + d v) (l := l)
      (by have := hj v; omega) (F v).2 (IsHomogeneous.mul (hg v trivial).1 (hρ v)) ?_
    rw [map_mul, show φ (g v) = 0 from (hg v trivial).2, zero_mul]
  have h4 := rank_nullity (contr φ e ρ F) (Fam σ K j)
  have hfin : ∀ v, FiniteDimensional K ↥(Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) :=
    fun v => Submodule.finiteDimensional_of_le inf_le_left
  have h6 : finrank K Z =
        ∑ v, finrank K ↥(Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) := finrank_submodule_pi _
  have h7 : ∑ v, hilb φ (j v) + ∑ v, finrank K ↥(Pol σ K (j v) ⊓ LinearMap.ker φ.toLinearMap) =
      ∑ v, finrank K (Pol σ K (j v)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hilb_add_ker _
  rw [finrank_fam] at h4
  have hfin' : FiniteDimensional K ↥(Fam σ K j ⊓ LinearMap.ker (contr φ e ρ F)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have h8 := Submodule.eq_of_le_of_finrank_le h3 (by omega)
  have h9 : g ∈ Z := by
    rw [h8]
    exact ⟨fun v _ => hg v, h0⟩
  exact (h9 v trivial).2

end Van

end ZanelloLevelUnimodality
