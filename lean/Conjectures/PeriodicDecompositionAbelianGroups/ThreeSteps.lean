import Conjectures.PeriodicDecompositionAbelianGroups.FullProperty
import Conjectures.PeriodicDecompositionAbelianGroups.Counterexamples
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Theorem 8: the 3-decomposition property implies (iii)

The decomposition property passes to open subgroups. With Propositions 13 and 14 and Theorem 2 this
shows that the `3`-decomposition property implies one of (a), (b), (c1) and (c2).
-/

open Filter Topology Set

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- The decomposition property passes to groups that are embedded as open subgroups. -/
theorem DecompositionProperty.of_openEmbedding {n : ℕ} (h : DecompositionProperty n A) {B : Type*}
    [AddCommGroup B] [TopologicalSpace B] {j : B →+ A} (hj : IsOpenEmbedding j) :
    DecompositionProperty n B := by
  classical
  refine decompositionProperty_of_dec fun l hl f hf hd => ?_
  have hE : ∀ (g : B → ℝ) y, Function.extend j g (0 : A → ℝ) (j y) = g y := fun g y =>
    hj.injective.extend_apply g (0 : A → ℝ) y
  have hE0 : ∀ (g : B → ℝ) x, x ∉ range j → Function.extend j g (0 : A → ℝ) x = 0 := fun g x hx =>
    Function.extend_apply' g (0 : A → ℝ) x hx
  have hcl : IsClosed (range j) := AddSubgroup.isClosed_of_isOpen j.range hj.isOpen_range
  have hF : BC (Function.extend j f 0) := by
    refine ⟨continuous_iff_continuousAt.2 fun x => ?_, ?_⟩
    · by_cases hx : x ∈ range j
      · obtain ⟨y, rfl⟩ := hx
        rw [← hj.continuousAt_iff]
        rw [show Function.extend j f 0 ∘ j = f from funext (hE f)]
        exact hf.1.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
        exact (hE0 f y hy).symm
    · obtain ⟨M, hM⟩ := hf.2
      refine ⟨M, fun x => ?_⟩
      by_cases hx : x ∈ range j
      · obtain ⟨y, rfl⟩ := hx; rw [hE]; exact hM y
      · rw [hE0 f x hx, abs_zero]; exact (abs_nonneg _).trans (hM 0)
  have hdiff : ∀ (l : List B) (g : B → ℝ),
      diffs (l.map j) (Function.extend j g 0) = Function.extend j (diffs l g) 0 := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, diffs_cons, ih, diffs_cons]
      funext x
      by_cases hx : x ∈ range j
      · obtain ⟨y, rfl⟩ := hx
        rw [hE, fwdDiff, ← map_add, hE, hE]; rfl
      · have hx' : x + j a ∉ range j := by
          rintro ⟨y, hy⟩
          exact hx ⟨y - a, by rw [map_sub, hy, add_sub_cancel_right]⟩
        rw [hE0 _ x hx, fwdDiff, hE0 _ x hx, hE0 _ _ hx', sub_zero]
  have h1 := h.dec (l := l.map j) (by simpa using hl) hF (by
    rw [hdiff, hd]
    funext x
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx; rw [hE]; rfl
    · exact hE0 _ x hx)
  have hpull : ∀ (l : List B) (g : A → ℝ), Dec (l.map j) g → Dec l (g ∘ j) := by
    intro l
    induction l with
    | nil => rintro g hg; rw [show g = 0 from hg]; rfl
    | cons a l ih =>
      rintro g ⟨u, hu, hua, h2⟩
      exact ⟨u ∘ j, hu.comp hj.continuous, fun x => by
        show u (j (x + a)) = u (j x)
        rw [map_add, hua], ih _ h2⟩
  have h2 := hpull l _ h1
  rwa [show Function.extend j f 0 ∘ j = f from funext (hE f)] at h2

/-- The product of an open embedding and a homomorphism of a discrete group is an open embedding if
it is injective. -/
lemma isOpenEmbedding_coprod {B G : Type*} [AddCommGroup B] [TopologicalSpace B] [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] {φ : B →+ A} (hφ : IsOpenEmbedding φ) (θ : G →+ A)
    (h : ∀ g, θ g ∈ range φ → g = 0) : IsOpenEmbedding (φ.coprod θ) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine continuous_prod_of_discrete_right.2 fun g => ?_
    show Continuous fun x => φ x + θ g
    exact hφ.continuous.add continuous_const
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨x, g⟩ hx
    have h1 : φ x + θ g = 0 := hx
    have h2 : g = 0 := h g ⟨-x, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h1⟩
    rw [h2, map_zero, add_zero] at h1
    exact Prod.ext (hφ.injective (h1.trans (map_zero φ).symm)) h2
  · intro O hO
    have h1 : φ.coprod θ '' O = ⋃ g, (fun y => θ g + y) '' (φ '' {x | (x, g) ∈ O}) := by
      ext y
      simp only [mem_iUnion, mem_image, Prod.exists]
      constructor
      · rintro ⟨x, g, hx, rfl⟩
        exact ⟨g, _, ⟨x, hx, rfl⟩, add_comm _ _⟩
      · rintro ⟨g, _, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, g, hx, add_comm _ _⟩
    rw [h1]
    refine isOpen_iUnion fun g => (Homeomorph.addLeft (θ g)).isOpenMap _ (hφ.isOpenMap _ ?_)
    exact hO.preimage (by fun_prop)

/-- The case of an open subgroup isomorphic to the real line. -/
lemma condC2_of_three (h : DecompositionProperty 3 A) (hR : HasOpenCopy ℝ A) : CondC2 A := by
  obtain ⟨φ, hφ⟩ := hasOpenCopy_iff.1 hR
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom φ hφ.injective
    (AddMonoidHom.id ℝ)
  have hrφ : ∀ t, r (φ t) = t := fun t => DFunLike.congr_fun hr t
  have hrc : Continuous r := by
    refine continuous_of_continuousAt_zero r ?_
    have h1 : ContinuousAt (r ∘ φ) 0 := by
      rw [show r ∘ φ = id from funext hrφ]; exact continuousAt_id
    have h2 := hφ.continuousAt_iff.1 h1
    rwa [map_zero] at h2
  let D := r.ker
  have hDφ : ∀ x ∈ D, x ∈ range φ → x = 0 := by
    rintro _ hx ⟨t, rfl⟩
    have h1 : r (φ t) = 0 := hx
    rw [hrφ] at h1; rw [h1, map_zero]
  have hD : DiscreteTopology D := by
    refine discreteTopology_of_isOpen_singleton_zero (isOpen_induced_iff.2 ⟨_, hφ.isOpen_range, ?_⟩)
    ext x
    constructor
    · intro hx; exact Subtype.ext (hDφ x x.2 hx)
    · rintro rfl; exact ⟨0, map_zero φ⟩
  refine ⟨D, inferInstance, inferInstance, hD, fun d => ?_, ⟨?_⟩⟩
  · by_contra hd
    refine proposition14 (h.of_openEmbedding (isOpenEmbedding_coprod hφ (zmultiplesHom A (d : A)) ?_))
    intro n hn
    have h1 : n • (d : A) = 0 := hDφ _ (zsmul_mem d.2 n) hn
    by_contra hn0
    exact hd (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn0, Subtype.ext h1⟩)
  · have hker : ∀ x, x - φ (r x) ∈ D := fun x => by
      rw [AddMonoidHom.mem_ker, map_sub, hrφ, sub_self]
    exact
      { toFun := fun x => (r x, ⟨x - φ (r x), hker x⟩)
        invFun := fun y => φ y.1 + y.2
        left_inv := fun x => add_sub_cancel _ _
        right_inv := fun y => by
          have h1 : r (φ y.1 + y.2) = y.1 := by
            rw [map_add, hrφ, show r y.2 = 0 from y.2.2, add_zero]
          refine Prod.ext h1 (Subtype.ext ?_)
          show φ y.1 + y.2 - φ (r (φ y.1 + y.2)) = y.2
          rw [h1, add_sub_cancel_left]
        map_add' := fun x y => Prod.ext (map_add r x y) (Subtype.ext (by
          show x + y - φ (r (x + y)) = (x - φ (r x)) + (y - φ (r y))
          rw [map_add, map_add]; abel))
        continuous_toFun := hrc.prodMk
          ((continuous_id.sub (hφ.continuous.comp hrc)).subtype_mk _)
        continuous_invFun := (hφ.continuous.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd) }

/-- The case of an open subgroup isomorphic to `𝕋` or `ℤ_p`. -/
lemma no_sq_of_three (h : DecompositionProperty 3 A) {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] (hX : ¬ DecompositionProperty 3 (X × ℤ × ℤ)) {U : AddSubgroup A}
    (hU : IsOpen (U : Set A)) (e : U ≃ₜ+ X) : ¬ ∃ ψ : ℤ × ℤ →+ A ⧸ U, Function.Injective ψ := by
  rw [no_sq_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab⟩ := hcon
  let φ : X →+ A := U.subtype.comp (e.symm : X →+ U)
  have hφ : IsOpenEmbedding φ :=
    hU.isOpenEmbedding_subtypeVal.comp e.symm.toHomeomorph.isOpenEmbedding
  let θ : ℤ × ℤ →+ A := (zmultiplesHom A a).coprod (zmultiplesHom A b)
  refine hX (h.of_openEmbedding (isOpenEmbedding_coprod hφ θ ?_))
  rintro ⟨m, n⟩ ⟨x, hx⟩
  have h1 : m • a + n • b ∈ U := by
    have h2 : φ x = m • a + n • b := hx
    rw [← h2]; exact (e.symm x).2
  by_contra hne
  refine hab m n ?_ h1
  by_contra h2
  push Not at h2
  exact hne (Prod.ext h2.1 h2.2)

variable [LocallyCompactSpace A] [T2Space A]

/-- **Theorem 8**, (ii) implies (iii). -/
theorem cond_of_three (h : DecompositionProperty 3 A) :
    CondA A ∨ CondB A ∨ CondC1 A ∨ CondC2 A := by
  rcases theorem2.1 (DecompositionProperty.pred h) with ha | hb | hR | hT | ⟨p, hp, hP⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inr (condC2_of_three h hR)))
  · obtain ⟨U, hU, ⟨e⟩⟩ := hT
    exact Or.inr (Or.inr (Or.inl ⟨U, hU, Or.inl ⟨e⟩, no_sq_of_three h proposition13_circle hU e⟩))
  · obtain ⟨U, hU, ⟨e⟩⟩ := hP
    exact Or.inr (Or.inr (Or.inl ⟨U, hU, Or.inr ⟨p, hp, ⟨e⟩⟩,
      no_sq_of_three h (proposition13_padic p) hU e⟩))

/-- **Theorem 8.** For a locally compact abelian Hausdorff group `A` the following are equivalent:
`BC(A)` has the `n`-decomposition property for every `n`; `BC(A)` has the `3`-decomposition property;
one of the conditions (a), (b), (c1) and (c2) holds. -/
theorem theorem8 : List.TFAE [∀ n, DecompositionProperty n A, DecompositionProperty 3 A,
    CondA A ∨ CondB A ∨ CondC1 A ∨ CondC2 A] := by
  tfae_have 1 → 2 := fun h => h 3
  tfae_have 2 → 3 := cond_of_three
  tfae_have 3 → 1 := decompositionProperty_of_cond
  tfae_finish

/-- A connected group with the `2`-decomposition property is compact or isomorphic to `ℝ`. -/
theorem compact_or_real_of_two [ConnectedSpace A] (h : DecompositionProperty 2 A) :
    CompactSpace A ∨ Nonempty (A ≃ₜ+ ℝ) := by
  have htop : ∀ U : AddSubgroup A, IsOpen (U : Set A) → U = ⊤ := fun U hU =>
    SetLike.coe_injective (IsClopen.eq_univ ⟨U.isClosed_of_isOpen hU, hU⟩ ⟨0, zero_mem U⟩)
  have hcomp : ∀ U : AddSubgroup A, IsOpen (U : Set A) → IsCompact (U : Set A) → CompactSpace A :=
    fun U hU hUc => ⟨by have := htop U hU; rwa [this] at hUc⟩
  have hcopy : ∀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [CompactSpace B],
      HasOpenCopy B A → CompactSpace A := fun B _ _ _ ⟨U, hU, ⟨e⟩⟩ =>
    hcomp U hU (isCompact_iff_compactSpace.2 e.symm.toHomeomorph.compactSpace)
  rcases theorem2.1 h with ha | ⟨U, hU, hUc, -⟩ | hR | hT | ⟨p, hp, hP⟩
  · left
    rcases compact_open_or_real (A := A) with ⟨U, hU, hUc⟩ | ⟨P, χ, hP, hχ, hs, -⟩
    · exact hcomp U hU hUc
    · exfalso
      obtain ⟨d, hd⟩ := hs 1
      have h1 : IsCompact (Subtype.val ⁻¹' closure (AddSubgroup.zmultiples (d : A) : Set A) : Set P) :=
        hP.isClosedEmbedding_subtypeVal.isCompact_preimage (ha d)
      obtain ⟨R, hR'⟩ := (h1.image hχ).isBounded.exists_norm_le
      obtain ⟨n, hn⟩ := exists_nat_gt R
      have h2 := hR' _ ⟨n • d, subset_closure (nsmul_mem (AddSubgroup.mem_zmultiples (d : A)) n), rfl⟩
      rw [map_nsmul, hd, nsmul_eq_mul, mul_one, Real.norm_natCast] at h2
      linarith
  · exact Or.inl (hcomp U hU hUc)
  · obtain ⟨φ, hφ⟩ := hasOpenCopy_iff.1 hR
    have h1 : φ.range = ⊤ := htop _ hφ.isOpen_range
    have h2 : Function.Surjective φ := AddMonoidHom.range_eq_top.1 h1
    let e : ℝ ≃+ A := AddEquiv.ofBijective φ ⟨hφ.injective, h2⟩
    let e' : ℝ ≃ₜ+ A :=
      { e with
        continuous_toFun := hφ.continuous
        continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing hφ.isInducing).symm.continuous }
    exact Or.inr ⟨e'.symm⟩
  · exact Or.inl (hcopy _ hT)
  · exact Or.inl (hcopy _ hP)

/-- **Corollary 3.** For a connected group `A` the space `BC(A)` has the decomposition property if and
only if `A` is compact or isomorphic to `ℝ`. -/
theorem corollary3 [ConnectedSpace A] :
    (∀ n, DecompositionProperty n A) ↔ CompactSpace A ∨ Nonempty (A ≃ₜ+ ℝ) := by
  refine ⟨fun h => compact_or_real_of_two (h 2), fun h => decompositionProperty_of_cond ?_⟩
  rcases h with h | ⟨⟨e⟩⟩
  · exact Or.inl fun a => isClosed_closure.isCompact
  · refine Or.inr (Or.inr (Or.inr ⟨PUnit, inferInstance, inferInstance, inferInstance, fun d => ?_,
      ⟨?_⟩⟩))
    · exact isOfFinAddOrder_of_finite d
    · exact
        { toFun := fun x => (e x, 0)
          invFun := fun y => e.symm y.1
          left_inv := fun x => e.symm_apply_apply x
          right_inv := fun y => Prod.ext (e.apply_symm_apply _) rfl
          map_add' := fun x y => Prod.ext (map_add e x y) rfl
          continuous_toFun := e.continuous.prodMk continuous_const
          continuous_invFun := e.symm.continuous.comp continuous_fst }

end PeriodicDecompositionAbelianGroups
