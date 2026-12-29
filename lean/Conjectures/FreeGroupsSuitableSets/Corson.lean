import Conjectures.FreeGroupsSuitableSets.Models
import Conjectures.FreeGroupsSuitableSets.Pieces

/-!
# Theorem 4: Corson compact spaces

`F(X)` and `A(X)` have suitable sets if `X` is a Corson compact space (`theorem_4`), and in
particular if `X` is an Eberlein compact space (`theorem_4_eberlein`).

The written proof uses a tree of elementary submodels. Here the generators are constructed by
induction on the cardinality of a model `N` (`good_of_model`). If `N` is uncountable, it is the
union of an increasing chain of smaller models. Let `r` be the retraction to the model that belongs
to the elements before `a`. Each generator `w` for the next model is replaced by `w * r(w)⁻¹`.
`finite_bad` shows that these elements converge to the neutral element.
-/

universe u v

open Set Filter Topology Cardinal Pointwise

namespace FreeGroupsSuitableSets

/-! ## Definitions -/

/-- `X` is a Corson compact space: it is compact and homeomorphic to a subspace of a power `ℝ^Γ`
in which all points have countable support. -/
def IsCorson (X : Type u) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ∃ (Γ : Type v) (f : X → Γ → ℝ), IsEmbedding f ∧
    ∀ x, {γ | f x γ ≠ 0}.Countable

/-- `X` is an Eberlein compact space: it is compact and homeomorphic to a subspace of `c₀(Γ)` with
the topology of pointwise convergence. -/
def IsEberlein (X : Type u) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ ∃ (Γ : Type v) (f : X → Γ → ℝ), IsEmbedding f ∧
    ∀ x, ∀ ε > 0, {γ | ε ≤ |f x γ|}.Finite

/-- Every Eberlein compact space is a Corson compact space. -/
theorem IsEberlein.isCorson {X : Type u} [TopologicalSpace X] (h : IsEberlein.{u, v} X) :
    IsCorson.{u, v} X := by
  obtain ⟨hX, Γ, f, hf, h⟩ := h
  refine ⟨hX, Γ, f, hf, fun x => ?_⟩
  refine (countable_iUnion fun n : ℕ => (h x (1 / (n + 1)) (by positivity)).countable).mono ?_
  intro γ hγ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hγ)
  exact mem_iUnion.2 ⟨n, hn.le⟩

section Main

variable {X : Type u} {Γ : Type v} [TopologicalSpace X] [CompactSpace X] {f : X → Γ → ℝ}

/-- The neutral element and the letters `x` and `x⁻¹` for `x ∈ A`. -/
def letters (A : Set X) : Set (FreeTopGroup X) :=
  insert 1 (FreeTopGroup.of '' A ∪ (FreeTopGroup.of '' A)⁻¹)

omit [TopologicalSpace X] [CompactSpace X] in
theorem letters_mono {A B : Set X} (h : A ⊆ B) : letters A ⊆ letters B :=
  insert_subset_insert (union_subset_union (image_mono h) (inv_subset_inv.2 (image_mono h)))

omit [TopologicalSpace X] [CompactSpace X] in
theorem letters_inv (A : Set X) (L : ℕ) : (letters A ^ L)⁻¹ = letters A ^ L := by
  rw [← inv_pow]
  congr 1
  rw [letters, Set.inv_insert, inv_one, Set.union_inv, inv_inv, union_comm]

/-- The endomorphism of `F(X)` which extends `r : X → X`. -/
def mapHom (r : X → X) : FreeTopGroup X →* FreeTopGroup X :=
  FreeTopGroup.lift fun x => .of (r x)

omit [TopologicalSpace X] [CompactSpace X] in
@[simp] theorem mapHom_of (r : X → X) (x : X) : mapHom r (.of x) = .of (r x) :=
  FreeTopGroup.lift_of _ _

omit [CompactSpace X] in
theorem continuous_mapHom {r : X → X} (hr : Continuous r) : Continuous (mapHom r) :=
  FreeTopGroup.continuous_lift (FreeTopGroup.continuous_of.comp hr)

omit [TopologicalSpace X] [CompactSpace X] in
theorem mapHom_mem_letters {r : X → X} {A B : Set X} (h : ∀ x ∈ A, r x ∈ B) {L : ℕ}
    {w : FreeTopGroup X} (hw : w ∈ letters A ^ L) : mapHom r w ∈ letters B ^ L := by
  have h1 : mapHom r '' (letters A ^ L) ⊆ letters B ^ L := by
    rw [Set.image_pow]
    refine Set.pow_subset_pow_left ?_
    rintro _ ⟨w, rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, hxw⟩, rfl⟩
    · exact .inl (map_one _)
    · exact .inr (.inl ⟨r x, h x hx, (mapHom_of r x).symm⟩)
    · refine .inr (.inr ⟨r x, h x hx, ?_⟩)
      rw [← map_inv, ← hxw, mapHom_of]
  exact h1 (mem_image_of_mem _ hw)

/-- Let `w i` be a product of at most `L` letters from `A i`, and suppose that for every choice
of points `y i ∈ A i` and every coordinate the set of `i` for which `r i` does not change this
coordinate of `y i` is in the ultrafilter. Then `w i` and its image under `r i` have the same
limit. -/
theorem exists_common_limit (hf : Continuous f) (hi : Function.Injective f) {I : Type*}
    (U : Ultrafilter I) (r : I → X → X) (A : I → Set X)
    (h : ∀ y : I → X, (∀ᶠ i in U, y i ∈ A i) → ∀ γ, ∀ᶠ i in U, f (r i (y i)) γ = f (y i) γ)
    (L : ℕ) (w : I → FreeTopGroup X) (hw : ∀ᶠ i in U, w i ∈ letters (A i) ^ L) :
    ∃ g, Tendsto w U (𝓝 g) ∧ Tendsto (fun i => mapHom (r i) (w i)) U (𝓝 g) := by
  have hpt (y : I → X) (hy : ∀ᶠ i in U, y i ∈ A i) :
      ∃ z, Tendsto y U (𝓝 z) ∧ Tendsto (fun i => r i (y i)) U (𝓝 z) := by
    obtain ⟨z, -, hz⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_univ (X := X)) (U.map y)
      (by simp)
    obtain ⟨z', -, hz'⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_univ (X := X))
      (U.map fun i => r i (y i)) (by simp)
    have h1 : Tendsto y U (𝓝 z) := hz
    have h2 : Tendsto (fun i => r i (y i)) U (𝓝 z') := hz'
    refine ⟨z, h1, ?_⟩
    convert h2 using 2
    refine hi (funext fun γ => ?_)
    have h3 := (((continuous_apply γ).comp hf).tendsto z).comp h1
    have h4 := (((continuous_apply γ).comp hf).tendsto z').comp h2
    exact tendsto_nhds_unique (h3.congr' ((h y hy γ).mono fun i hi => hi.symm)) h4
  have hletter (w : I → FreeTopGroup X) (hw : ∀ᶠ i in U, w i ∈ letters (A i)) :
      ∃ g, Tendsto w U (𝓝 g) ∧ Tendsto (fun i => mapHom (r i) (w i)) U (𝓝 g) := by
    have h1 : ∀ᶠ i in U, w i = 1 ∨ (∃ y, y ∈ A i ∧ w i = .of y) ∨
        ∃ y, y ∈ A i ∧ w i = (.of y)⁻¹ := by
      filter_upwards [hw] with i hi
      rcases hi with h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩
      · exact .inl h1
      · exact .inr (.inl ⟨x, hx, h1.symm⟩)
      · exact .inr (.inr ⟨x, hx, by rw [h1, inv_inv]⟩)
    rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
    · refine ⟨1, tendsto_nhds_of_eventually_eq h1, tendsto_nhds_of_eventually_eq ?_⟩
      filter_upwards [h1] with i hi
      rw [hi, map_one]
    have : Nonempty X := by
      obtain ⟨i, ⟨y, -⟩ | ⟨y, -⟩⟩ := h1.exists <;> exact ⟨y⟩
    rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
    · obtain ⟨y, hy⟩ := Filter.skolem.1 h1
      obtain ⟨z, h2, h3⟩ := hpt y (hy.mono fun _ h => h.1)
      refine ⟨.of z, ((FreeTopGroup.continuous_of.tendsto z).comp h2).congr'
        (hy.mono fun i h => h.2.symm), ((FreeTopGroup.continuous_of.tendsto z).comp h3).congr'
        (hy.mono fun i h => ?_)⟩
      change _ = mapHom (r i) (w i)
      rw [h.2, mapHom_of]; rfl
    · obtain ⟨y, hy⟩ := Filter.skolem.1 h1
      obtain ⟨z, h2, h3⟩ := hpt y (hy.mono fun _ h => h.1)
      refine ⟨(.of z)⁻¹, (((FreeTopGroup.continuous_of.tendsto z).comp h2).inv).congr'
        (hy.mono fun i h => h.2.symm), (((FreeTopGroup.continuous_of.tendsto z).comp h3).inv).congr'
        (hy.mono fun i h => ?_)⟩
      change _ = mapHom (r i) (w i)
      rw [h.2, map_inv, mapHom_of]; rfl
  induction L generalizing w with
  | zero =>
    refine hletter w (hw.mono fun i hi => ?_)
    rw [pow_zero, Set.mem_one] at hi
    exact .inl hi
  | succ L ih =>
    have h1 : ∀ᶠ i in U, ∃ p : FreeTopGroup X × FreeTopGroup X, p.1 ∈ letters (A i) ^ L ∧
        p.2 ∈ letters (A i) ∧ w i = p.1 * p.2 := by
      filter_upwards [hw] with i hi
      rw [pow_succ] at hi
      obtain ⟨a, ha, b, hb, h⟩ := hi
      exact ⟨(a, b), ha, hb, h.symm⟩
    obtain ⟨p, hp⟩ := Filter.skolem.1 h1
    obtain ⟨g, hg, hg'⟩ := ih (fun i => (p i).1) (hp.mono fun _ h => h.1)
    obtain ⟨k, hk, hk'⟩ := hletter (fun i => (p i).2) (hp.mono fun _ h => h.2.1)
    refine ⟨g * k, (hg.mul hk).congr' (hp.mono fun i h => h.2.2.symm),
      (hg'.mul hk').congr' (hp.mono fun i h => ?_)⟩
    change _ = mapHom (r i) (w i)
    rw [h.2.2, map_mul]

/-- The main step in Lemma 6. Let `D i ⊆ Γ` be pairwise disjoint sets, and suppose that `r i`
changes points of `A i` only in coordinates from `D i`. If `w i` is a product of at most `L` letters
from `A i`, then every neighborhood of `1` contains `w i * (r i (w i))⁻¹` for all but finitely
many `i`. -/
theorem finite_bad (hf : Continuous f) (hi : Function.Injective f) {I : Type*}
    (r : I → X → X) (A : I → Set X) (D : I → Set Γ) (hD : Pairwise (Function.onFun Disjoint D))
    (h : ∀ i, ∀ y ∈ A i, ∀ γ ∉ D i, f (r i y) γ = f y γ) (L : ℕ) {V : Set (FreeTopGroup X)}
    (hV : V ∈ 𝓝 1) :
    {i | ∃ w ∈ letters (A i) ^ L, w * (mapHom (r i) w)⁻¹ ∉ V}.Finite := by
  by_contra hinf
  set B := {i | ∃ w ∈ letters (A i) ^ L, w * (mapHom (r i) w)⁻¹ ∉ V} with hB
  have : NeBot (cofinite ⊓ 𝓟 B) := cofinite_inf_principal_neBot_iff.2 hinf
  let U := Ultrafilter.of (cofinite ⊓ 𝓟 B)
  have hU : (U : Filter I) ≤ cofinite ⊓ 𝓟 B := Ultrafilter.of_le _
  have hUB : ∀ᶠ i in U, ∃ w, w ∈ letters (A i) ^ L ∧ w * (mapHom (r i) w)⁻¹ ∉ V :=
    hU.trans inf_le_right (mem_principal_self B)
  obtain ⟨w, hw⟩ := Filter.skolem.1 hUB
  obtain ⟨g, h1, h2⟩ := exists_common_limit hf hi U r A (fun y hy γ => by
    have h3 : {i | γ ∈ D i}.Finite := Set.Subsingleton.finite fun i hi j hj => by
      by_contra hij
      exact (hD hij).le_bot ⟨hi, hj⟩
    filter_upwards [hy, hU.trans inf_le_left h3.compl_mem_cofinite] with i h4 h5
    exact h i _ h4 γ h5) L w (hw.mono fun _ h => h.1)
  have h3 := h1.mul h2.inv
  rw [mul_inv_cancel] at h3
  obtain ⟨i, h4, h5⟩ := ((h3.eventually_mem hV).and (hw.mono fun _ h => h.2)).exists
  exact h5 h4

variable [Nonempty X]

/-- The induction hypothesis for a model `N`: countably many sets which converge to `1`, consist of
words in points with support in `N`, and generate a subgroup whose closure contains `pts f N`. -/
def Good (f : X → Γ → ℝ) (N : Set Γ) : Prop :=
  ∃ S : ℕ → Set (FreeTopGroup X), (∀ n, Converges (S n)) ∧
    (∀ n, ∀ w ∈ S n, ∃ L, w ∈ letters {y | supp f y ⊆ N} ^ L) ∧
    ∀ y ∈ pts f N, .of y ∈ (Subgroup.closure (⋃ n, S n)).topologicalClosure

omit [CompactSpace X] in
theorem good_of_countable {N : Set Γ} (hN : Model f N) (hc : N.Countable) : Good f N := by
  obtain ⟨d, hd⟩ := (countable_pts (f := f) hc).exists_eq_range (pts_nonempty N)
  refine ⟨fun n => {.of (d n)}, fun n => .of_finite (finite_singleton _), ?_, ?_⟩
  · rintro n _ rfl
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact .inr (.inl ⟨d n, supp_subset_of_mem_pts hN (hd ▸ mem_range_self n), rfl⟩)
  · intro y hy
    rw [hd] at hy
    obtain ⟨n, rfl⟩ := hy
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (mem_iUnion.2 ⟨n, rfl⟩))

/-- The construction of the generators, by induction on the cardinality of the model. -/
theorem good_of_model (hf : Continuous f) (hi : Function.Injective f)
    (hs : ∀ y, (supp f y).Countable) (N : Set Γ) (hN : Model f N) : Good f N := by
  classical
  induction hμ : #N using WellFoundedLT.induction generalizing N with
  | ind μ ih =>
  by_cases hc : N.Countable
  · exact good_of_countable hN hc
  have hμ0 : ℵ₀ < μ := by
    rw [← hμ]; exact not_le.1 fun h => hc (le_aleph0_iff_set_countable.1 h)
  let J := μ.ord.ToType
  have hJ : #J = μ := mk_ord_toType μ
  obtain ⟨e⟩ : Nonempty (J ≃ N) := Cardinal.eq.1 (hJ.trans hμ.symm)
  let g : J → Γ := fun a => e a
  have hgN (B : Set J) : g '' B ⊆ N := by rintro _ ⟨a, -, rfl⟩; exact (e a).2
  let M : J → Set Γ := fun a => hull f (g '' Iio a)
  let M' : J → Set Γ := fun a => hull f (g '' Iic a)
  have hM'N a : M' a ⊆ N := hull_subset hN (hgN _)
  have hMM' {a b : J} (h : a < b) : M' a ⊆ M b :=
    hull_mono (image_mono fun c hc => (mem_Iic.1 hc).trans_lt h)
  have hcard a : #(M' a) < μ := by
    refine (mk_hull_le hs _).trans_lt (max_lt hμ0 (mk_image_le.trans_lt ?_))
    have := mk_Iic_lt a (by rw [hJ]; simp [J]) (by rw [hJ]; exact hμ0.le)
    rwa [hJ] at this
  choose S hS hSL hSd using fun a => ih _ (hcard a) (M' a) (model_hull _) rfl
  obtain ⟨S₀, hS₀, hSL₀, hSd₀⟩ := good_of_countable (f := f) (model_hull (∅ : Set Γ))
    (le_aleph0_iff_set_countable.1 ((mk_hull_le hs _).trans (by simp)))
  choose r hr hr1 hr0 hrcl using fun a => exists_retraction hf hi (model_hull (f := f) (g '' Iio a))
  let W : Set Γ → ℕ → Set (FreeTopGroup X) := fun N L => letters {y | supp f y ⊆ N} ^ L
  have hsupp a (y : X) : supp f (r a y) ⊆ supp f y := by
    intro γ hγ
    by_cases h : γ ∈ M a
    · change f y γ ≠ 0
      rw [← hr1 a y γ h]; exact hγ
    · exact (hγ (hr0 a y γ h)).elim
  let ψ : J → FreeTopGroup X → FreeTopGroup X := fun a w => w * (mapHom (r a) w)⁻¹
  have hψ a : Continuous (ψ a) := continuous_id.mul (continuous_mapHom (hr a)).inv
  let T : ℕ ⊕ ℕ × ℕ → Set (FreeTopGroup X) := Sum.elim S₀ fun p =>
    ⋃ a, ψ a '' (S a p.1 ∩ W (M' a) p.2)
  obtain ⟨T', hT', hT'U⟩ := exists_nat_family T
  refine ⟨T', fun n => ?_, fun n w hw => ?_, ?_⟩
  · obtain ⟨i, hn⟩ := hT' n
    rw [hn]
    rcases i with n | ⟨n, L⟩
    · exact hS₀ n
    intro V hV
    have h1 : {a | ∃ w ∈ W (M' a) L, ψ a w ∉ V}.Finite := by
      refine finite_bad hf hi r (fun a => {y | supp f y ⊆ M' a}) (fun a => M' a \ M a) ?_ ?_ L hV
      · intro a b hab
        rcases lt_or_gt_of_ne hab with h | h
        · exact disjoint_left.2 fun γ h1 h2 => h2.2 (hMM' h h1.1)
        · exact disjoint_left.2 fun γ h1 h2 => h1.2 (hMM' h h2.1)
      · intro a y hy γ hγ
        by_cases h : γ ∈ M a
        · exact hr1 a y γ h
        · rw [hr0 a y γ h]
          by_contra h2
          exact hγ ⟨hy (Ne.symm h2), h⟩
    refine (h1.biUnion fun a _ => (hS a n).image (hψ a) (by simp [ψ]) V hV).subset ?_
    rintro w ⟨hw, hwV⟩
    obtain ⟨a, w, ⟨hw1, hw2⟩, rfl⟩ := mem_iUnion.1 hw
    exact mem_biUnion (x := a) ⟨w, hw2, hwV⟩ ⟨⟨w, hw1, rfl⟩, hwV⟩
  · obtain ⟨i, hn⟩ := hT' n
    rw [hn] at hw
    rcases i with n | ⟨n, L⟩
    · obtain ⟨L, hL⟩ := hSL₀ n w hw
      exact ⟨L, Set.pow_subset_pow_left (letters_mono fun y hy =>
        subset_trans hy (hull_subset hN (empty_subset _))) hL⟩
    · obtain ⟨a, w, ⟨-, hw'⟩, rfl⟩ := mem_iUnion.1 hw
      have h1 : w ∈ letters {y | supp f y ⊆ N} ^ L :=
        Set.pow_subset_pow_left (letters_mono fun y hy => subset_trans hy (hM'N a)) hw'
      refine ⟨L + L, ?_⟩
      rw [pow_add]
      refine mul_mem_mul h1 ?_
      rw [← letters_inv]
      exact Set.inv_mem_inv.2 (mapHom_mem_letters (fun y hy => (hsupp a y).trans hy) h1)
  · rw [hT'U]
    set H := (Subgroup.closure (⋃ i, T i)).topologicalClosure with hH
    have hHc : IsClosed (H : Set (FreeTopGroup X)) := Subgroup.isClosed_topologicalClosure _
    have hTH i : T i ⊆ H := (subset_iUnion T i).trans
      (Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _))
    have hbase : ∀ y ∈ pts f (hull f ∅), .of y ∈ H := fun y hy => by
      refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_) (hSd₀ y hy)
      exact iUnion_subset fun n => subset_iUnion T (.inl n)
    have hstep (B : Set J) (hB : ∀ b ∈ B, ∀ y ∈ pts f (M' b), .of y ∈ H) :
        ∀ y ∈ pts f (hull f (g '' B)), .of y ∈ H := by
      rintro _ ⟨G, hG, rfl⟩
      obtain ⟨C, hC, hCf, hGC⟩ := exists_finite_hull hG
      obtain ⟨C, hCB, rfl⟩ := subset_image_iff.1 hC
      have hCf := hCf.of_finite_image (fun a _ b _ h => e.injective (Subtype.ext h))
      rcases C.eq_empty_or_nonempty with rfl | hne
      · rw [image_empty] at hGC
        exact hbase _ ⟨G, hGC, rfl⟩
      · obtain ⟨b, hb, hmax⟩ := hCf.exists_maximal hne
        have h1 : C ⊆ Iic b := fun c hc => (le_total c b).elim id fun h => hmax hc h
        exact hB b (hCB hb) _ ⟨G, fun p hp => hull_mono (image_mono h1) (hGC p hp), rfl⟩
    have hall : ∀ a, ∀ y ∈ pts f (M' a), .of y ∈ H := by
      intro a
      induction a using WellFoundedLT.induction with
      | ind a iha =>
      have h1 (y : X) : .of (r a y) ∈ H :=
        (hHc.preimage FreeTopGroup.continuous_of).closure_subset_iff.2
          (hstep (Iio a) iha) (hrcl a y)
      have h2 (w : FreeTopGroup X) : mapHom (r a) w ∈ H := by
        have h3 : (⊤ : Subgroup (FreeTopGroup X)) ≤ H.comap (mapHom (r a)) := by
          rw [← FreeTopGroup.closure_range_of, Subgroup.closure_le]
          rintro _ ⟨y, rfl⟩
          change mapHom (r a) (.of y) ∈ H
          rw [mapHom_of]
          exact h1 y
        exact h3 (Subgroup.mem_top w)
      have h4 : (Subgroup.closure (⋃ n, S a n)).topologicalClosure ≤ H := by
        refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hHc
        refine iUnion_subset fun n w hw => ?_
        obtain ⟨L, hL⟩ := hSL a n w hw
        have h5 : ψ a w ∈ H := hTH (.inr (n, L)) (mem_iUnion.2 ⟨a, w, ⟨hw, hL⟩, rfl⟩)
        have h6 := H.mul_mem h5 (h2 w)
        rwa [inv_mul_cancel_right] at h6
      exact fun y hy => h4 (hSd a y hy)
    have hNg : N = hull f (g '' univ) := by
      refine (hull_subset hN (hgN _)).antisymm' fun γ hγ => ?_
      refine subset_hull f _ ⟨e.symm ⟨γ, hγ⟩, mem_univ _, ?_⟩
      simp [g]
    rw [hNg]
    exact hstep univ fun b _ => hall b

end Main

/-- **Theorem 4.** If `X` is a Corson compact space, then `F(X)` and `A(X)` have suitable sets. -/
theorem theorem_4 (X : Type u) [TopologicalSpace X] (h : IsCorson.{u, v} X) :
    (∃ S : Set (FreeTopGroup X), IsSuitable S) ∧ ∃ S : Set (FreeTopAbGroup X), IsSuitable S := by
  obtain ⟨hX, Γ, f, hf, hs⟩ := h
  have hT2 : T2Space X := hf.t2Space
  rcases isEmpty_or_nonempty X with hE | hE
  · refine exists_isSuitable_of_pieces (fun _ => ∅) (fun _ => .of_finite finite_empty) ?_
    have : Subsingleton (FreeTopGroup X) := inferInstanceAs (Subsingleton (FreeGroup X))
    exact fun g => subset_closure (Subsingleton.elim 1 g ▸ Subgroup.one_mem _)
  have huniv : Model f univ := fun _ _ => subset_univ _
  obtain ⟨S, hS, -, hd⟩ := good_of_model hf.continuous hf.injective hs univ huniv
  refine exists_isSuitable_of_pieces S hS fun g => ?_
  set H := (Subgroup.closure (⋃ n, S n)).topologicalClosure with hH
  have hHc : IsClosed (H : Set (FreeTopGroup X)) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨r, -, h1, -, h2⟩ := exists_retraction hf.continuous hf.injective huniv
  have h3 (y : X) : .of y ∈ H := by
    have h4 : r y = y := hf.injective (funext fun γ => h1 y γ (mem_univ _))
    exact (hHc.preimage FreeTopGroup.continuous_of).closure_subset_iff.2 hd (h4 ▸ h2 y)
  have h5 : (⊤ : Subgroup (FreeTopGroup X)) ≤ H := by
    rw [← FreeTopGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨y, rfl⟩
    exact h3 y
  exact h5 (Subgroup.mem_top g)

/-- **Theorem 4 for Eberlein compact spaces.** -/
theorem theorem_4_eberlein (X : Type u) [TopologicalSpace X] (h : IsEberlein.{u, v} X) :
    (∃ S : Set (FreeTopGroup X), IsSuitable S) ∧ ∃ S : Set (FreeTopAbGroup X), IsSuitable S :=
  theorem_4 X h.isCorson

end FreeGroupsSuitableSets
