import Conjectures.SimpleElementaryGroupsRank.Extension

/-!
# Labels of the elements of `H' = N ⋊ Q`

The group `H'` acts on the set `I` of the indices.  The label of `x = n q` at the index `j` is `n (q j)`.
With this definition the formulas (1) of the written proof hold for all elements of `H'`.  The file also
contains the open subgroups `L_i` with their homomorphisms `π_i`, the closed sets of indices, and the
subgroups `W_E`.
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter AmenableNonElementaryGroup SimpleElementaryGroupsRank
open SimpleElementaryGroupsRank.NN

universe u

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)}

/-! ### The action on the indices -/

/-- The action of `H'` on `I`. -/
noncomputable instance : MulAction (HH D τ) (Idx Λ D) where
  smul x i := x.left • τ x.right • i
  one_smul i := by
    change (1 : NN Λ D) • τ 1 • i = i
    rw [one_smul, map_one, one_smul]
  mul_smul x y i := by
    change (x.left * shN (τ x.right) y.left) • τ (x.right * y.right) • i =
      x.left • τ x.right • y.left • τ y.right • i
    rw [map_mul, mul_smul, mul_smul, sh_smul_idx]
    rfl

theorem hh_smul_idx (x : HH D τ) (i : Idx Λ D) : x • i = x.left • τ x.right • i := rfl

theorem inl_smul_idx (g : NN Λ D) (i : Idx Λ D) : (SemidirectProduct.inl g : HH D τ) • i = g • i := by
  rw [hh_smul_idx]; simp

theorem hh_lev (x : HH D τ) (i : Idx Λ D) : (x • i).lev = τ x.right i.lev := rfl

theorem hh_mk' (x : HH D τ) (l : Λ) (z : Om Λ D) :
    x • Idx.mk' l z = Idx.mk' (τ x.right l) (x • z) := by
  rw [hh_smul_idx, sh_mk', smul_mk']; rfl

theorem hh_smul_mem_cone (x : HH D τ) (i : Idx Λ D) (z : Om Λ D) :
    x • z ∈ (x • i).cone ↔ z ∈ i.cone := by
  change Idx.mk' (x • i).lev (x • z) = x • i ↔ Idx.mk' i.lev z = i
  rw [hh_lev, ← hh_mk', smul_left_cancel_iff]

/-- The label of an element of `H'` at an index. -/
def lab (x : HH D τ) (j : Idx Λ D) : H := x.left (τ x.right • j)

@[simp] theorem lab_inl (g : NN Λ D) (j : Idx Λ D) : lab (SemidirectProduct.inl g : HH D τ) j = g j := by
  simp [lab]

@[simp] theorem lab_one (j : Idx Λ D) : lab (1 : HH D τ) j = 1 := rfl

/-- Formula (1) for the elements of `H'`. -/
theorem lab_mul (x y : HH D τ) (j : Idx Λ D) : lab (x * y) j = lab x (y • j) * lab y j := by
  change (x.left * shN (τ x.right) y.left) (τ (x.right * y.right) • j) = _
  rw [map_mul, mul_smul, NN.mul_apply, shN_apply, inv_smul_smul]
  congr 1
  change x.left (shFun (τ x.right) y.left • τ x.right • τ y.right • j) = _
  rw [← sh_smul_idx]; rfl

theorem lab_inv (x : HH D τ) (j : Idx Λ D) : lab x⁻¹ j = (lab x (x⁻¹ • j))⁻¹ := by
  have h := lab_mul x x⁻¹ j
  rw [mul_inv_cancel, lab_one] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

/-! ### The index `(λ, 0)` and the group `L_i` -/

variable (D) in
/-- The index `(λ, 0)`. -/
def zi (l : Λ) : Idx Λ D := Idx.mk' l 0

theorem zi_s (l k : Λ) : (zi D l).s k = D.o := by
  change (if l < k then (0 : Om Λ D) k else D.o) = D.o
  exact ite_self _

theorem zero_mem_cone (l : Λ) : (0 : Om Λ D) ∈ (zi D l).cone := rfl

/-- An element whose labels at the levels above `l` lie in `U` fixes `(l, 0)`. -/
theorem smul_zi {g : NN Λ D} {l : Λ} (hg : ∀ j : Idx Λ D, l < j.lev → g j ∈ D.U) :
    g • zi D l = zi D l := by
  refine smul_eq_iff.2 ⟨rfl, fun k hk => ?_⟩
  rw [zi_s]
  exact D.fix _ (hg _ hk)

variable (D) in
/-- The group `L_i` for `i = (l, 0)`. -/
def LL (l : Λ) : Subgroup (NN Λ D) where
  carrier := {g | ∀ j ≠ zi D l, g j ∈ D.U}
  one_mem' := fun _ _ => D.U.one_mem
  mul_mem' := fun {g h} hg hh j hj => by
    have h1 : h • zi D l = zi D l := smul_zi fun j hj => hh j (Idx.ne_of_lev hj.ne')
    rw [NN.mul_apply]
    exact D.U.mul_mem (hg _ fun h' => hj (smul_left_cancel _ (h'.trans h1.symm))) (hh j hj)
  inv_mem' := fun {g} hg j hj => by
    have h1 : g • zi D l = zi D l := smul_zi fun j hj => hg j (Idx.ne_of_lev hj.ne')
    rw [NN.inv_apply]
    exact D.U.inv_mem (hg _ fun h' => hj (by rw [← h1, ← h', smul_inv_smul]))

theorem LL_smul {l : Λ} {g : NN Λ D} (hg : g ∈ LL D l) : g • zi D l = zi D l :=
  smul_zi fun j hj => hg j (Idx.ne_of_lev hj.ne')

theorem sg_mem_LL (l : Λ) (h : H) : sg (zi D l) h ∈ LL D l := fun j hj => by
  rw [sg_ne hj]; exact D.U.one_mem

variable (D) in
/-- The homomorphism `π_i : L_i → H`. -/
def piL (l : Λ) : LL D l →* H where
  toFun g := g.1 (zi D l)
  map_one' := rfl
  map_mul' g h := by
    change (g.1 * h.1) (zi D l) = _
    rw [NN.mul_apply, LL_smul h.2]

/-! ### Closed sets of indices -/

/-- A set of indices is closed if it contains the ancestors of its elements. -/
def AncClosed (E : Set (Idx Λ D)) : Prop :=
  ∀ j ∈ E, ∀ k, j.lev < k → j.s k ≠ D.o → Idx.mk' k j.s ∈ E

/-- The set of the ancestors of an index. -/
def anc (j : Idx Λ D) : Set (Idx Λ D) := (fun k => Idx.mk' k j.s) '' {k | j.lev < k ∧ j.s k ≠ D.o}

theorem finite_anc (j : Idx Λ D) : (anc j).Finite := (j.s.fin.subset fun _ h => h.2).image _

theorem lev_of_mem_anc {j i : Idx Λ D} (h : i ∈ anc j) : j.lev < i.lev := by
  obtain ⟨k, hk, rfl⟩ := h; exact hk.1

/-- An ancestor of an ancestor is an ancestor. -/
theorem ancClosed_anc (j : Idx Λ D) : AncClosed (anc j) := by
  rintro _ ⟨k, hk, rfl⟩ m hm hm'
  have hm : k < m := hm
  have h1 : (Idx.mk' k j.s).s m = j.s m := Om.res_of_lt hm j.s
  rw [h1] at hm'
  exact ⟨m, ⟨hk.1.trans hm, hm'⟩, (Idx.mk'_res hm.le j.s).symm⟩

theorem AncClosed.union {E F : Set (Idx Λ D)} (hE : AncClosed E) (hF : AncClosed F) :
    AncClosed (E ∪ F) := fun j hj k hk h => hj.imp (fun hj => hE j hj k hk h) fun hj => hF j hj k hk h

theorem ancClosed_insert (j : Idx Λ D) : AncClosed (insert j (anc j)) := by
  rintro i (rfl | hi) k hk h
  · exact .inr ⟨k, ⟨hk, h⟩, rfl⟩
  · exact .inr (ancClosed_anc j i hi k hk h)

/-- Every finite set of indices lies in a finite closed set. -/
theorem exists_ancClosed {F : Set (Idx Λ D)} (hF : F.Finite) :
    ∃ E, F ⊆ E ∧ E.Finite ∧ AncClosed E := by
  refine ⟨⋃ j ∈ F, insert j (anc j), fun j hj => mem_iUnion₂.2 ⟨j, hj, mem_insert _ _⟩,
    hF.biUnion fun j _ => (finite_anc j).insert j, fun i hi k hk h => ?_⟩
  obtain ⟨j, hj, hi⟩ := mem_iUnion₂.1 hi
  exact mem_iUnion₂.2 ⟨j, hj, ancClosed_insert j i hi k hk h⟩

/-- An element of `W` with label 1 at all ancestors of `j` fixes `j`. -/
theorem smul_eq_of_anc {w : NN Λ D} (hw : w ∈ wU Λ D) {j : Idx Λ D} (h : ∀ i ∈ anc j, w i = 1) :
    w • j = j := by
  refine smul_eq_iff.2 ⟨rfl, fun k hk => ?_⟩
  by_cases hs : j.s k = D.o
  · rw [hs]; exact D.fix _ (hw _)
  · rw [h _ ⟨k, ⟨hk, hs⟩, rfl⟩, one_smul]

theorem AncClosed.anc_subset {E : Set (Idx Λ D)} (hE : AncClosed E) {j : Idx Λ D} (hj : j ∈ E) :
    anc j ⊆ E := by
  rintro _ ⟨k, hk, rfl⟩
  exact hE j hj k hk.1 hk.2

/-- The group `W_E` of all elements of `W` with label 1 on the closed set `E`. -/
def WE (E : Set (Idx Λ D)) (hE : AncClosed E) : Subgroup (NN Λ D) where
  carrier := {w | w ∈ wU Λ D ∧ ∀ j ∈ E, w j = 1}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' := fun {v w} hv hw => ⟨mul_mem hv.1 hw.1, fun j hj => by
    rw [NN.mul_apply, smul_eq_of_anc hw.1 fun i hi => hw.2 i (hE.anc_subset hj hi)]
    rw [hv.2 j hj, hw.2 j hj, one_mul]⟩
  inv_mem' := fun {w} hw => ⟨inv_mem hw.1, fun j hj => by
    rw [NN.inv_apply, inv_smul_eq_iff.2
      (smul_eq_of_anc hw.1 fun i hi => hw.2 i (hE.anc_subset hj hi)).symm, hw.2 j hj, inv_one]⟩

theorem WE_smul {E : Set (Idx Λ D)} {hE : AncClosed E} {w : NN Λ D} (hw : w ∈ WE E hE) {j : Idx Λ D}
    (hj : anc j ⊆ E) : w • j = j := smul_eq_of_anc hw.1 fun i hi => hw.2 i (hj hi)

theorem WE_anti {E F : Set (Idx Λ D)} (hE : AncClosed E) (hF : AncClosed F) (h : E ⊆ F) :
    WE F hF ≤ WE E hE := fun _ hw => ⟨hw.1, fun j hj => hw.2 j (h hj)⟩

theorem sg_smul_of_le {i j : Idx Λ D} (h : i.lev ≤ j.lev) (a : H) : sg i a • j = j :=
  smul_eq_self fun _ hk => sg_ne (Idx.ne_of_lev (h.trans_lt hk).ne') a

theorem sg_mem_wU (i : Idx Λ D) {a : H} (ha : a ∈ D.U) : sg i a ∈ wU Λ D := fun j => by
  by_cases hj : j = i
  · rw [hj, sg_same]; exact ha
  · rw [sg_ne hj]; exact D.U.one_mem

/-- The labels of a conjugate `h^[j] w (h^[j])⁻¹` if `w` fixes `j`. -/
theorem sg_conj_apply {j : Idx Λ D} {w : NN Λ D} (hw : w • j = j) (h : H) (e : Idx Λ D) :
    (e = j → (sg j h * w * (sg j h)⁻¹) (sg j h • e) = h * w j * h⁻¹) ∧
      (e ≠ j → (sg j h * w * (sg j h)⁻¹) (sg j h • e) = w e) := by
  rw [conj_apply]
  constructor
  · rintro rfl
    rw [hw, sg_same]
  · intro he
    rw [sg_ne he, sg_ne fun h' => he (smul_left_cancel w (h'.trans hw.symm)), one_mul, inv_one, mul_one]

/-- The element `h^[j]` normalises `W_E` if the elements of `E` have at least the level of `j` and
conjugation by `h` maps the labels at `j` to `U`. -/
theorem sg_conj_mem_WE {E : Set (Idx Λ D)} {hE : AncClosed E} {j : Idx Λ D}
    (hj : ∀ e ∈ E, j.lev ≤ e.lev) (hj' : anc j ⊆ E) {w : NN Λ D} (hw : w ∈ WE E hE) {h : H}
    (hU : h * w j * h⁻¹ ∈ D.U) : sg j h * w * (sg j h)⁻¹ ∈ WE E hE := by
  have hwj : w • j = j := WE_smul hw hj'
  constructor
  · intro e
    obtain ⟨e, rfl⟩ := MulAction.surjective (sg j h) e
    change (sg j h * w * (sg j h)⁻¹) (sg j h • e) ∈ D.U
    by_cases he : e = j
    · rw [(sg_conj_apply hwj h e).1 he]; exact hU
    · rw [(sg_conj_apply hwj h e).2 he]; exact hw.1 e
  · intro e he
    have h1 := sg_conj_apply hwj h e
    rw [sg_smul_of_le (hj e he)] at h1
    by_cases hej : e = j
    · rw [h1.1 hej, ← hej, hw.2 e he, mul_one, mul_inv_cancel]
    · rw [h1.2 hej, hw.2 e he]

/-! ### Topology -/

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ]

theorem isOpen_LL (l : Λ) : IsOpen (LL D l : Set (NN Λ D)) := isOpen_of_wU_le fun _ hg j _ => hg j

theorem continuous_piL (l : Λ) : Continuous (piL D l) := by
  have := TDLCSC.of_isOpen (isOpen_LL (D := D) l)
  refine continuous_of_continuousAt_one _ ?_
  have h1 : ContinuousAt (fun g : NN Λ D => g (zi D l)) (1 : LL D l).1 := continuousAt_label _
  exact h1.comp (f := fun x : LL D l => x.1) continuous_subtype_val.continuousAt

theorem isOpenQuotientMap_piL (l : Λ) : IsOpenQuotientMap (piL D l) := by
  have := TDLCSC.of_isOpen (isOpen_LL (D := D) l)
  have hs : Function.Surjective (piL D l) := fun h =>
    ⟨⟨sg (zi D l) h, sg_mem_LL l h⟩, sg_same _ h⟩
  exact ⟨hs, continuous_piL l, MonoidHom.isOpenMap_of_sigmaCompact _ hs (continuous_piL l)⟩

theorem isCompact_ker_piL (l : Λ) : IsCompact ((piL D l).ker : Set (LL D l)) := by
  have hLc : IsClosed (LL D l : Set (NN Λ D)) := Subgroup.isClosed_of_isOpen _ (isOpen_LL l)
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  refine isCompact_wU.of_isClosed_subset
    (hLc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage (continuous_piL l))) ?_
  rintro _ ⟨x, hx, rfl⟩ j
  by_cases hj : j = zi D l
  · rw [hj, show x.1 (zi D l) = 1 from hx]
    exact D.U.one_mem
  · exact x.2 j hj

theorem isCompact_WE (E : Set (Idx Λ D)) (hE : AncClosed E) : IsCompact (WE E hE : Set (NN Λ D)) := by
  have h1 : IsClosed {w : Wt Λ D | ∀ j ∈ E, kap Λ D w j = 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_singleton.preimage (continuous_lab j)
  convert h1.isCompact.image (isOpenEmbedding_kap (Λ := Λ) (D := D)).continuous
  ext w
  constructor
  · rintro ⟨hw, hw'⟩
    exact ⟨⟨w, hw⟩, hw', rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩

/-- The groups `W_E` for the finite closed sets `E` form a neighbourhood basis of 1. -/
theorem exists_WE_subset {V : Set (NN Λ D)} (hV : V ∈ 𝓝 1) :
    ∃ (E : Set (Idx Λ D)) (hE : AncClosed E), E.Finite ∧ (WE E hE : Set (NN Λ D)) ⊆ V := by
  rw [nhds_one, mem_map, (wHomeo (Λ := Λ) (D := D)).isInducing.nhds_eq_comap, mem_comap] at hV
  obtain ⟨V', hV', h⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hV'
  obtain ⟨I, hI, t, ht, hIt⟩ := hV'
  obtain ⟨E, hIE, hEf, hE⟩ := exists_ancClosed hI
  refine ⟨E, hE, hEf, fun w hw => ?_⟩
  refine h (show (⟨w, hw.1⟩ : Wt Λ D) ∈ _ from hIt fun i hi => ?_)
  have h1 : wHomeo (⟨w, hw.1⟩ : Wt Λ D) i = wHomeo (1 : Wt Λ D) i :=
    Subtype.ext (hw.2 i (hIE hi))
  rw [h1]
  exact mem_of_mem_nhds (ht i)

variable [TopologicalSpace Q] [DiscreteTopology Q]

theorem hh_isOpen_stabilizer (i : Idx Λ D) :
    IsOpen (MulAction.stabilizer (HH D τ) i : Set (HH D τ)) := by
  refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer (NN Λ D) i).map
    (SemidirectProduct.inl : _ →* HH D τ)) ?_
    (isOpenEmbedding_inl.isOpenMap _ (isOpen_stabilizer_idx i))
  rintro _ ⟨g, hg, rfl⟩
  change (SemidirectProduct.inl g : HH D τ) • i = i
  rw [inl_smul_idx]; exact hg

/-- `x ↦ x • i` is locally constant. -/
theorem hh_isOpen_smul (i j : Idx Λ D) : IsOpen {x : HH D τ | x • i = j} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 : (fun y => x⁻¹ * y) ⁻¹' (MulAction.stabilizer (HH D τ) i : Set (HH D τ)) ∈ 𝓝 x :=
    ((hh_isOpen_stabilizer i).preimage (by fun_prop)).mem_nhds (by simp)
  filter_upwards [h1] with y hy
  have hy : (x⁻¹ * y) • i = i := hy
  have hx : x • i = j := hx
  change y • i = j
  rw [← hx]
  rwa [mul_smul, inv_smul_eq_iff] at hy

/-- A compact set maps an index to finitely many indices. -/
theorem finite_smul_of_isCompact {C : Set (HH D τ)} (hC : IsCompact C) (i : Idx Λ D) :
    ((fun x => x • i) '' C).Finite := by
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover (fun j => {x : HH D τ | x • i = j})
    (fun j => hh_isOpen_smul i j) fun x _ => mem_iUnion.2 ⟨x • i, rfl⟩
  refine F.finite_toSet.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (hF hx)
  have h : x • i = j := h
  change x • i ∈ _
  rw [h]; exact hj

end NonElementaryGroupWithoutUrs
