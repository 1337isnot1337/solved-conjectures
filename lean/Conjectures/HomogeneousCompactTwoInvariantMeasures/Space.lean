import Conjectures.HomogeneousCompactTwoInvariantMeasures.Halves

/-!
# The space with split points

For a set `A ⊆ B` the space `Spl A` arises from `B` when every point `a` of `A` is split into two
points, which are limits of the two halves at `a`. This file contains Lemmas 3 and 4 of the written
proof: `Spl A` is compact, Hausdorff, zero-dimensional and first countable, the elements of `Λ` act
on it if `A` is `Λ`-invariant, and an atomless measure on `B` lifts to a Radon measure on `Spl A`.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped NNReal ENNReal Topology

namespace HomogeneousCompactTwoInvariantMeasures

/-- The points of `B`, where every point of `A` is split into two points. The two points over
`a ∈ A` have `sd = true` (the point `a_L`) and `sd = false` (the point `a_R`). -/
@[ext]
structure Spl (A : Set B) where
  /-- The projection to `B`. -/
  pt : B
  /-- The side of a split point. -/
  sd : Bool
  /-- A point outside `A` is not split. -/
  sd_eq : pt ∉ A → sd = true

variable {A : Set B}

namespace Spl

open Classical in
/-- The embedding of `Spl A` in `B × {0,1} ^ A`. The coordinate `a` says on which side of `a` the
point lies. -/
noncomputable def emb (z : Spl A) : B × (A → Bool) :=
  (z.pt, fun a ↦ if a.1 = z.pt then z.sd else decide (z.pt ∈ Lft a.1))

noncomputable instance : TopologicalSpace (Spl A) := TopologicalSpace.induced emb inferInstance

noncomputable instance : MeasurableSpace (Spl A) := borel _

instance : BorelSpace (Spl A) := ⟨rfl⟩

lemma continuous_emb : Continuous (emb (A := A)) := continuous_induced_dom

lemma continuous_pt : Continuous (pt : Spl A → B) := continuous_fst.comp continuous_emb

lemma emb_injective : Function.Injective (emb (A := A)) := by
  intro z w h
  have h1 : z.pt = w.pt := congrArg Prod.fst h
  refine Spl.ext h1 ?_
  by_cases hA : z.pt ∈ A
  · have := congrFun (congrArg Prod.snd h) ⟨z.pt, hA⟩
    simpa [emb, ← h1] using this
  · rw [z.sd_eq hA, w.sd_eq (h1 ▸ hA)]

/-- The image of the embedding: the condition of Section 4 of the written proof. -/
lemma mem_range_emb {q : B × (A → Bool)} :
    q ∈ range (emb (A := A)) ↔ ∀ a : A, a.1 ≠ q.1 → (q.2 a = true ↔ q.1 ∈ Lft a.1) := by
  classical
  constructor
  · rintro ⟨z, rfl⟩ a ha
    have : a.1 ≠ z.pt := ha
    simp [emb, this]
  · intro h
    refine ⟨⟨q.1, if hA : q.1 ∈ A then q.2 ⟨q.1, hA⟩ else true, fun hA ↦ by simp [hA]⟩, ?_⟩
    refine Prod.ext rfl (funext fun a ↦ ?_)
    by_cases ha : a.1 = q.1
    · obtain ⟨a, haA⟩ := a
      obtain ⟨q1, q2⟩ := q
      change a = q1 at ha
      subst ha
      simp [emb, haA]
    · have h1 := h a ha
      simp only [emb, ha, ite_false]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, h1]

lemma isClosed_range_emb : IsClosed (range (emb (A := A))) := by
  have : range (emb (A := A)) = ⋂ a : A,
      ({q : B × (A → Bool) | q.2 a = false ∧ q.1 ∈ Lft a.1} ∪
        {q | q.2 a = true ∧ q.1 ∈ (Lft a.1 ∪ {a.1})ᶜ})ᶜ := by
    ext q
    rw [mem_range_emb, mem_iInter]
    refine forall_congr' fun a ↦ ?_
    have h0 := (side_left a.1).notMem
    by_cases ha : a.1 = q.1
    · simp [← ha, h0]
    · have ha' : q.1 ≠ a.1 := fun h ↦ ha h.symm
      cases h1 : q.2 a <;> by_cases h2 : q.1 ∈ Lft a.1 <;> simp [ha, ha', h1, h2]
  rw [this]
  refine isClosed_iInter fun a ↦ (IsOpen.union ?_ ?_).isClosed_compl
  · exact ((isOpen_discrete ({false} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : A ↦ Bool) a).comp continuous_snd)).inter
      ((side_left a.1).isOpen.preimage continuous_fst)
  · exact ((isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : A ↦ Bool) a).comp continuous_snd)).inter
      ((side_right a.1).isOpen.preimage continuous_fst)

lemma isClosedEmbedding_emb : IsClosedEmbedding (emb (A := A)) :=
  ⟨⟨⟨rfl⟩, emb_injective⟩, isClosed_range_emb⟩

instance : CompactSpace (Spl A) := isClosedEmbedding_emb.compactSpace

instance : T2Space (Spl A) := isClosedEmbedding_emb.isEmbedding.t2Space

open Classical in
/-- The side of `z`: the set of points of `B` over which there are points near `z`. -/
noncomputable def side (z : Spl A) : Set B :=
  if z.pt ∈ A then (if z.sd then Lft z.pt else (Lft z.pt ∪ {z.pt})ᶜ) else {z.pt}ᶜ

lemma isSide (z : Spl A) : Side z.pt z.side := by
  unfold side
  split_ifs
  exacts [side_left _, side_right _, side_compl _]

/-- The basic neighbourhoods of the points of `Spl A`. -/
def nb (z : Spl A) (n : ℕ) : Set (Spl A) := {w | w = z ∨ w.pt ∈ z.side ∩ cell n z.pt}

lemma mem_nb_self (z : Spl A) (n : ℕ) : z ∈ z.nb n := Or.inl rfl

lemma nb_anti (z : Spl A) : Antitone z.nb := fun _ _ h _ hw ↦
  hw.imp_right fun hw ↦ ⟨hw.1, cell_anti h _ hw.2⟩

lemma pt_mem_of_mem_nb {z w : Spl A} {n : ℕ} (h : w ∈ z.nb n) : w.pt ∈ cell n z.pt := by
  rcases h with rfl | h
  · exact mem_cell_self _ _
  · exact h.2

/-- **Lemma 3(a)**, first part: the basic neighbourhoods are clopen. -/
lemma isClopen_nb (z : Spl A) (n : ℕ) : IsClopen (z.nb n) := by
  classical
  have h0 : IsClopen (pt ⁻¹' cell n z.pt : Set (Spl A)) :=
    (isClopen_cell _ _).preimage continuous_pt
  by_cases hA : z.pt ∈ A
  · have h1 : IsClopen {w : Spl A | w.emb.2 ⟨z.pt, hA⟩ = z.sd} :=
      (isClopen_discrete {z.sd}).preimage
        ((continuous_apply (⟨z.pt, hA⟩ : A)).comp (continuous_snd.comp continuous_emb))
    have h2 : z.nb n = pt ⁻¹' cell n z.pt ∩ {w : Spl A | w.emb.2 ⟨z.pt, hA⟩ = z.sd} := by
      ext w
      have h3 := (side_left z.pt).notMem
      constructor
      · rintro (rfl | ⟨h4, h5⟩)
        · exact ⟨mem_cell_self _ _, by simp [emb]⟩
        · have h6 : z.pt ≠ w.pt := by
            intro h
            rw [← h] at h4
            exact z.isSide.notMem h4
          refine ⟨h5, ?_⟩
          rw [side, ite_eq_left hA] at h4
          cases h7 : z.sd
          · simp only [h7, Bool.false_eq_true, ite_false, mem_compl_iff, mem_union, not_or] at h4
            simp [emb, h6, h4.1]
          · simp only [h7, ite_true] at h4
            simp [emb, h6, h4]
      · rintro ⟨h5, h4⟩
        by_cases h6 : z.pt = w.pt
        · refine Or.inl (Spl.ext h6.symm ?_)
          simpa [emb, h6] using h4
        · refine Or.inr ⟨?_, h5⟩
          rw [side, ite_eq_left hA]
          have h8 : w.pt ≠ z.pt := fun h ↦ h6 h.symm
          have h4' : decide (w.pt ∈ Lft z.pt) = z.sd := by simpa [emb, h6] using h4
          cases h7 : z.sd
          · rw [h7, decide_eq_false_iff_not] at h4'
            simp [h4', h8]
          · rw [h7, decide_eq_true_iff] at h4'
            simp [h4']
    rw [h2]
    exact h0.inter h1
  · have h2 : z.nb n = pt ⁻¹' cell n z.pt := by
      ext w
      refine ⟨pt_mem_of_mem_nb, fun h5 ↦ ?_⟩
      by_cases h6 : w.pt = z.pt
      · refine Or.inl (Spl.ext h6 ?_)
        rw [z.sd_eq hA, w.sd_eq (h6 ▸ hA)]
      · refine Or.inr ⟨?_, h5⟩
        rw [side, ite_eq_right hA]
        exact h6
    rw [h2]
    exact h0

/-- **Lemma 3(a)**, second part: the sets `z.nb n` form a basis of neighbourhoods of `z`. -/
lemma nhds_hasBasis (z : Spl A) : (𝓝 z).HasBasis (fun _ : ℕ ↦ True) z.nb := by
  classical
  have h1 : (⨅ n, 𝓟 (z.nb n)).HasBasis (fun _ : ℕ ↦ True) z.nb := hasBasis_iInf_principal
    (directed_of_isDirected_le fun _ _ h ↦ z.nb_anti h)
  suffices h : 𝓝 z = ⨅ n, 𝓟 (z.nb n) by rwa [h]
  refine le_antisymm (le_iInf fun n ↦ le_principal_iff.2
    ((z.isClopen_nb n).isOpen.mem_nhds (z.mem_nb_self n))) ?_
  rw [nhds_induced, ← tendsto_iff_comap, nhds_prod_eq]
  have h2 : Tendsto (fun w : Spl A ↦ w.pt) (⨅ n, 𝓟 (z.nb n)) (𝓝 z.pt) :=
    (h1.tendsto_iff (nhds_hasBasis_cell z.pt)).2 fun n _ ↦ ⟨n, trivial, fun _ ↦ pt_mem_of_mem_nb⟩
  refine Tendsto.prodMk h2 (tendsto_pi_nhds.2 fun a ↦ ?_)
  have h3 : ∀ᶠ w in ⨅ n, 𝓟 (z.nb n), w.emb.2 a = z.emb.2 a := by
    by_cases ha : a.1 = z.pt
    · obtain ⟨a, haA⟩ := a
      change a = z.pt at ha
      subst ha
      refine h1.eventually_iff.2 ⟨0, trivial, fun w hw ↦ ?_⟩
      rcases hw with rfl | ⟨h4, h5⟩
      · rfl
      · have h6 : z.pt ≠ w.pt := by
          intro h
          rw [← h] at h4
          exact z.isSide.notMem h4
        rw [side, ite_eq_left haA] at h4
        cases h7 : z.sd
        · simp only [h7, Bool.false_eq_true, ite_false, mem_compl_iff, mem_union, not_or] at h4
          simp [emb, h6, h4.1, h7]
        · simp only [h7, ite_true] at h4
          simp [emb, h6, h4, h7]
    · by_cases hz : z.pt ∈ Lft a.1
      · filter_upwards [h2.eventually ((side_left a.1).isOpen.mem_nhds hz)] with w hw
        change w.pt ∈ Lft a.1 at hw
        have h6 : a.1 ≠ w.pt := by
          intro h
          rw [← h] at hw
          exact (side_left a.1).notMem hw
        simp [emb, ha, hz, h6, hw]
      · have hz' : z.pt ∈ (Lft a.1 ∪ {a.1})ᶜ := by
          have : z.pt ≠ a.1 := fun h ↦ ha h.symm
          simp [hz, this]
        filter_upwards [h2.eventually ((side_right a.1).isOpen.mem_nhds hz')] with w hw
        change ¬ (w.pt ∈ Lft a.1 ∨ w.pt = a.1) at hw
        rw [not_or] at hw
        have h6 : a.1 ≠ w.pt := fun h ↦ hw.2 h.symm
        simp [emb, ha, hz, h6, hw.1]
  exact tendsto_const_nhds.congr' (h3.mono fun w hw ↦ hw.symm)

instance : FirstCountableTopology (Spl A) :=
  ⟨fun z ↦ z.nhds_hasBasis.isCountablyGenerated⟩

instance : ZeroDimensionalSpace (Spl A) :=
  ZeroDimensionalSpace.of_hasBasis fun z ↦ ⟨ℕ, _, _, fun n _ ↦ z.isClopen_nb n, z.nhds_hasBasis⟩

/-- The point `x_L` over `x`. It is the only point over `x` if `x ∉ A`. -/
def lift (A : Set B) (x : B) : Spl A := ⟨x, true, fun _ ↦ rfl⟩

lemma eq_lift {z : Spl A} (h : z.pt ∉ A) : z = lift A z.pt := Spl.ext rfl (z.sd_eq h)

/-- **Lemma 3(b).** -/
theorem dense_lift {D : Set B} (hD : Dense D) : Dense (lift A '' D) := by
  refine fun z ↦ mem_closure_iff_nhds_basis z.nhds_hasBasis |>.2 fun n _ ↦ ?_
  obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _
    (z.isSide.isOpen.inter (isClopen_cell n z.pt).isOpen) (z.isSide.nonempty n)
  exact ⟨lift A x, mem_image_of_mem _ hxD, Or.inr hx⟩

/-! ### The action of `Λ` -/

/-- `A` is invariant under `Λ`. -/
def Inv (A : Set B) : Prop := ∀ g ∈ Lam, ∀ x ∈ A, g x ∈ A

lemma Inv.mem_iff (hA : Inv A) {g : B ≃ₜ B} (hg : g ∈ Lam) {x : B} : g x ∈ A ↔ x ∈ A :=
  ⟨fun h ↦ by simpa using hA _ (Lam.inv_mem hg) _ h, hA g hg x⟩

/-- The map `ĝ` as a function. -/
def hatFun (hA : Inv A) {g : B ≃ₜ B} (hg : g ∈ Lam) (z : Spl A) : Spl A :=
  ⟨g z.pt, z.sd, fun h ↦ z.sd_eq fun h' ↦ h (hA g hg _ h')⟩

lemma side_hatFun (hA : Inv A) {g : B ≃ₜ B} (hg : g ∈ Lam) (z : Spl A) :
    ∃ n, ∀ y ∈ cell n z.pt, (g y ∈ (hatFun hA hg z).side ↔ y ∈ z.side) := by
  classical
  obtain ⟨n, hn⟩ := mem_left_iff hg z.pt
  refine ⟨n, fun y hy ↦ ?_⟩
  have h1 : (hatFun hA hg z).pt = g z.pt := rfl
  have h2 : (hatFun hA hg z).sd = z.sd := rfl
  rw [side, side, h1, h2]
  by_cases h3 : z.pt ∈ A
  · cases z.sd <;> simp [h3, hA.mem_iff hg, hn y hy, g.injective.eq_iff]
  · simp [h3, hA.mem_iff hg, g.injective.eq_iff]

lemma continuous_hatFun (hA : Inv A) {g : B ≃ₜ B} (hg : g ∈ Lam) : Continuous (hatFun hA hg) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  refine (z.nhds_hasBasis.tendsto_iff (hatFun hA hg z).nhds_hasBasis).2 fun k _ ↦ ?_
  obtain ⟨n, hn⟩ := side_hatFun hA hg z
  obtain ⟨j, hj⟩ := exists_cell_subset (g.continuous.continuousAt.preimage_mem_nhds
    (cell_mem_nhds k (g z.pt)))
  refine ⟨max n j, trivial, ?_⟩
  rintro w (rfl | ⟨h1, h2⟩)
  · exact mem_nb_self _ _
  · exact Or.inr ⟨(hn _ (cell_anti (le_max_left n j) _ h2)).2 h1,
      hj (cell_anti (le_max_right n j) _ h2)⟩

/-- **Lemma 3(c).** Every element `g` of `Λ` defines a homeomorphism `ĝ` of `Spl A`. -/
def hat (hA : Inv A) {g : B ≃ₜ B} (hg : g ∈ Lam) : Spl A ≃ₜ Spl A where
  toFun := hatFun hA hg
  invFun := hatFun hA (Lam.inv_mem hg)
  left_inv _ := Spl.ext (g.symm_apply_apply _) rfl
  right_inv _ := Spl.ext (g.apply_symm_apply _) rfl
  continuous_toFun := continuous_hatFun hA hg
  continuous_invFun := continuous_hatFun hA _

@[simp] lemma pt_hat (hA : Inv A) {g : B ≃ₜ B} (hg : g ∈ Lam) (z : Spl A) :
    (hat hA hg z).pt = g z.pt := rfl

/-! ### The lift of a measure -/

/-- The points of `B` over which there are points of `V` and points outside `V`. -/
def cut (V : Set (Spl A)) : Set B := pt '' V ∩ pt '' Vᶜ

/-- **Lemma 4(a).** Only finitely many points of `B` are divided by a clopen set. -/
theorem finite_cut {V : Set (Spl A)} (hV : IsClopen V) : (cut V).Finite := by
  have h1 : ∀ z : Spl A, ∃ n, z ∈ V → z.nb n ⊆ V := by
    intro z
    by_cases hz : z ∈ V
    · obtain ⟨n, -, hn⟩ := z.nhds_hasBasis.mem_iff.1 (hV.isOpen.mem_nhds hz)
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose N hN using h1
  obtain ⟨t, ht, hVt⟩ := hV.isClosed.isCompact.elim_nhds_subcover (fun z ↦ z.nb (N z))
    fun z _ ↦ z.nhds_hasBasis.mem_of_mem trivial
  refine (t.finite_toSet.image pt).subset ?_
  rintro x ⟨⟨w, hw, rfl⟩, ⟨w', hw', h⟩⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hVt hw)
  rcases hwz with rfl | h2
  · exact mem_image_of_mem _ hz
  · exact absurd (hN z (ht z hz) (Or.inr (by rwa [h]))) hw'

lemma isClosed_image_pt {V : Set (Spl A)} (hV : IsClosed V) : IsClosed (pt '' V) :=
  (hV.isCompact.image continuous_pt).isClosed

/-- **Lemma 4(b)**, existence of the lift. -/
theorem exists_lift (A : Set B) (μ : Measure B) [IsFiniteMeasure μ] (h0 : ∀ x, μ {x} = 0) :
    ∃ ν : Measure (Spl A), ν.Regular ∧ ∀ V, IsClopen V → ν V = μ (pt '' V) := by
  obtain ⟨ν, h1, h2⟩ := exists_regular_of_clopen (X := Spl A) (fun V ↦ (μ (pt '' V)).toNNReal) (by
    intro U V hU hV hUV
    rw [← ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _), image_union]
    congr 1
    refine measure_union₀ (isClosed_image_pt hV.isClosed).measurableSet.nullMeasurableSet ?_
    have h3 : (pt '' U ∩ pt '' V).Finite := (finite_cut hU).subset
      (inter_subset_inter_right _ (image_mono hUV.subset_compl_left))
    exact null_of_countable h0 h3.countable)
  exact ⟨ν, h1, fun V hV ↦ by rw [h2 V hV, ENNReal.coe_toNNReal (measure_ne_top _ _)]⟩

end Spl

end HomogeneousCompactTwoInvariantMeasures
