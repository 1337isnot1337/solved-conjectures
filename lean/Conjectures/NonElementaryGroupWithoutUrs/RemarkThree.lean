import Conjectures.NonElementaryGroupWithoutUrs.Sequence

/-!
# Remark 3: the role of property (F)

If `H` has a proper closed subgroup `C` with `H = U C`, then the elements of `N` with all labels in `C` form
together with `Q` a proper closed cocompact subgroup of `H' = N ⋊ Q`.  Its conjugates form a uniformly
recurrent subgroup of `H'` that is not trivial.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter AmenableNonElementaryGroup SimpleElementaryGroupsRank
open SimpleElementaryGroupsRank.NN

section Conjugates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_conjC (X : ClosedSubgroup G) : Continuous fun g : G => conjC g X := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ (⟨P, hP, rfl⟩ | ⟨V, hV, rfl⟩)
  · have : CompactSpace P := isCompact_iff_compactSpace.1 hP
    have h1 : IsClosed {a : G × P | a.1⁻¹ * a.2 * a.1 ∈ X} :=
      X.isClosed'.preimage (by fun_prop : Continuous fun a : G × P => a.1⁻¹ * a.2 * a.1)
    convert (isClosedMap_fst_of_compactSpace _ h1).isOpen_compl using 1
    ext g
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, Subtype.exists,
      exists_and_right, exists_eq_right, not_exists]
    exact ⟨fun h x hx h' => h x h' hx, fun h x h' hx => h x hx h'⟩
  · have h1 : (fun g : G => conjC g X) ⁻¹' {Y | ∃ x ∈ Y, x ∈ V} = ⋃ x ∈ X, {g | g * x * g⁻¹ ∈ V} := by
      ext g
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨x, hx, hxV⟩
        exact ⟨g⁻¹ * x * g, hx, by simpa [mul_assoc] using hxV⟩
      · rintro ⟨x, hx, hxV⟩
        exact ⟨_, conj_mem_conjC g hx, hxV⟩
    rw [h1]
    exact isOpen_biUnion fun x _ => hV.preimage (by fun_prop)

theorem conjC_mul (g h : G) (X : ClosedSubgroup G) : conjC (g * h) X = conjC g (conjC h X) :=
  SetLike.ext fun x => by rw [mem_conjC, mem_conjC, mem_conjC, mul_inv_rev]; simp only [mul_assoc]

theorem conjC_of_mem {g : G} {X : ClosedSubgroup G} (hg : g ∈ X) : conjC g X = X :=
  SetLike.ext fun x => by
    change g⁻¹ * x * g ∈ X.toSubgroup ↔ x ∈ X.toSubgroup
    rw [X.toSubgroup.mul_mem_cancel_right hg, X.toSubgroup.mul_mem_cancel_left (inv_mem hg)]

/-- The conjugates of a closed cocompact subgroup form a uniformly recurrent subgroup. -/
theorem isURS_conj [LocallyCompactSpace G] {X : ClosedSubgroup G} {K : Set G} (hK : IsCompact K)
    (h : ∀ g : G, ∃ k ∈ K, ∃ x ∈ X, g = k * x) : IsURS (range fun g : G => conjC g X) where
  nonempty := range_nonempty _
  isClosed := by
    convert (hK.image (continuous_conjC X)).isClosed using 1
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, hk, x, hx, rfl⟩ := h g
    exact ⟨k, hk, by change conjC k X = conjC (k * x) X; rw [conjC_mul, conjC_of_mem hx]⟩
  invt := by
    rintro g _ ⟨h, rfl⟩
    exact ⟨g * h, conjC_mul g h X⟩
  minimal := by
    rintro 𝒴 h𝒴 ⟨Y, hY⟩ - hinv
    refine Subset.antisymm h𝒴 ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, rfl⟩ := h𝒴 hY
    have h1 := hinv (g * k⁻¹) _ hY
    rwa [← conjC_mul, inv_mul_cancel_right] at h1

end Conjugates

universe u

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)}

variable (D τ) in
/-- The group of all elements `n q` of `H'` for which all labels of `n` lie in `C`. -/
def labIn (C : Subgroup H) : Subgroup (HH D τ) where
  carrier := {x | ∀ j, lab x j ∈ C}
  one_mem' := fun _ => C.one_mem
  mul_mem' := fun hx hy j => by rw [lab_mul]; exact C.mul_mem (hx _) (hy j)
  inv_mem' := fun hx j => by rw [lab_inv]; exact C.inv_mem (hx _)

theorem mem_labIn {C : Subgroup H} {x : HH D τ} : x ∈ labIn D τ C ↔ ∀ j, x.left j ∈ C :=
  ⟨fun h j => by simpa [lab] using h ((τ x.right)⁻¹ • j), fun h _ => h _⟩

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]
  [TopologicalSpace Q] [DiscreteTopology Q]

theorem continuous_lab_hh (j : Idx Λ D) : Continuous fun x : HH D τ => lab x j := by
  have h1 : ∀ i : Idx Λ D, ContinuousAt (fun x : HH D τ => lab x i) 1 := fun i => by
    have h2 := (isOpenEmbedding_inl (φ := (shN (D := D)).comp τ)).continuousAt_iff (g := fun x : HH D τ => lab x i)
      (x := (1 : NN Λ D))
    rw [_root_.map_one] at h2
    refine h2.1 ?_
    exact (continuousAt_label i).congr (.of_forall fun g => (lab_inl g i).symm)
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h3 : (fun y : HH D τ => lab y j) = fun y => lab (y * x⁻¹) (x • j) * lab x j := by
    ext y
    rw [← lab_mul, inv_mul_cancel_right]
  rw [h3]
  refine ContinuousAt.mul ?_ continuousAt_const
  have h4 : ContinuousAt (fun y : HH D τ => y * x⁻¹) x := by fun_prop
  refine ContinuousAt.comp (g := fun y : HH D τ => lab y (x • j)) ?_ h4
  rw [mul_inv_cancel]; exact h1 _

theorem isClosed_labIn {C : Subgroup H} (hC : IsClosed (C : Set H)) :
    IsClosed (labIn D τ C : Set (HH D τ)) := by
  have h1 : (labIn D τ C : Set (HH D τ)) = ⋂ j, {x | lab x j ∈ C} := by ext x; simp; rfl
  rw [h1]
  exact isClosed_iInter fun j => hC.preimage (continuous_lab_hh j)

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [TopologicalSpace Q]
  [DiscreteTopology Q] in
/-- If `H = U C`, then `H' = W (N_C ⋊ Q)`, where `N_C` is the group of the elements with labels in `C`. -/
theorem exists_WW_mul {C : Subgroup H} (h : ∀ a : H, ∃ u ∈ D.U, ∃ c ∈ C, a = u * c) (x : HH D τ) :
    ∃ w ∈ WW D τ, ∃ y ∈ labIn D τ C, x = w * y := by
  classical
  have h1 : ∀ a : H, ∃ c ∈ C, a * c⁻¹ ∈ D.U ∧ (a ∈ D.U → c = 1) := fun a => by
    by_cases ha : a ∈ D.U
    · exact ⟨1, C.one_mem, by simpa using ha, fun _ => rfl⟩
    · obtain ⟨u, hu, c, hc, rfl⟩ := h a
      exact ⟨c, hc, by simpa using hu, fun h' => (ha h').elim⟩
  choose δ hδ hδU hδ1 using h1
  let n : NN Λ D := ⟨fun j => δ (x.left j), x.left.2.subset fun j hj h' => hj (by
    rw [hδ1 _ h']; exact D.U.one_mem)⟩
  have hn : ∀ j, n j = δ (x.left j) := fun _ => rfl
  refine ⟨SemidirectProduct.inl (x.left * n⁻¹), ⟨_, fun j => ?_, rfl⟩, ⟨n, x.right⟩,
    mem_labIn.2 fun j => hδ _, ?_⟩
  · obtain ⟨j, rfl⟩ := MulAction.surjective n j
    change (x.left * n⁻¹) (n • j) ∈ D.U
    rw [NN.mul_apply, NN.inv_apply, inv_smul_smul, hn]
    exact hδU _
  · refine SemidirectProduct.ext ?_ ?_
    · simp
    · simp

/-- **Remark 3.** Let `H` have a proper closed subgroup `C` with `H = U C`.  Then the elements of `N` with all
labels in `C` form together with `Q` a proper closed subgroup of `H'` that is cocompact, and the set of its
conjugates is a uniformly recurrent subgroup of `H'` different from `{1}` and `{H'}`. -/
theorem remark_3 [Nonempty Λ] [Countable Q] [Nontrivial Q] {C : Subgroup H} (hC : IsClosed (C : Set H))
    (hC1 : C ≠ ⊤) (h : ∀ a : H, ∃ u ∈ D.U, ∃ c ∈ C, a = u * c) :
    ∃ X : ClosedSubgroup (HH D τ), (∀ x : HH D τ, x ∈ X ↔ ∀ j, x.left j ∈ C) ∧
      (∃ K : Set (HH D τ), IsCompact K ∧ ∀ g, ∃ k ∈ K, ∃ x ∈ X, g = k * x) ∧
      IsURS (range fun g : HH D τ => conjC g X) ∧
      (range fun g : HH D τ => conjC g X) ≠ {botC (HH D τ)} ∧
      (range fun g : HH D τ => conjC g X) ≠ {topC (HH D τ)} := by
  let X : ClosedSubgroup (HH D τ) := ⟨labIn D τ C, isClosed_labIn hC⟩
  have h1 : ∀ g : HH D τ, ∃ k ∈ (WW D τ : Set (HH D τ)), ∃ x ∈ X, g = k * x := exists_WW_mul h
  have h2 : X ∈ range fun g : HH D τ => conjC g X := ⟨1, conjC_of_mem (one_mem X)⟩
  refine ⟨X, fun x => mem_labIn, ⟨_, isCompact_WW, h1⟩, isURS_conj isCompact_WW h1, fun h3 => ?_,
    fun h3 => hC1 (eq_top_iff.2 fun a _ => ?_)⟩
  · rw [h3] at h2
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    have h4 : (SemidirectProduct.inr q : HH D τ) ∈ X := mem_labIn.2 fun j => C.one_mem
    rw [show X = botC (HH D τ) from h2, mem_botC] at h4
    exact hq (congrArg SemidirectProduct.right h4)
  · rw [h3] at h2
    obtain ⟨l⟩ := ‹Nonempty Λ›
    have h4 : (SemidirectProduct.inl (sg (zi D l) a) : HH D τ) ∈ X := by
      rw [show X = topC (HH D τ) from h2]; exact mem_topC _
    have h5 := mem_labIn.1 h4 (zi D l)
    rwa [SemidirectProduct.left_inl, sg_same] at h5

end NonElementaryGroupWithoutUrs
