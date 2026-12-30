import Conjectures.AmenableNonElementaryGroup.Elementary
import Conjectures.AmenableNonElementaryGroup.Reiter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Amenable totally disconnected locally compact groups

`Amenable G` says that there is a left-invariant mean on the bounded continuous real functions on
`G`.  For a compact open subgroup `U` this holds if and only if the discrete `G`-set `G ⧸ U` has an
invariant mean (`amenable_iff`).  The file proves that amenability passes to closed subgroups,
Hausdorff quotients and directed unions of open subgroups, and that compact groups are amenable.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise MeasureTheory BoundedContinuousFunction

universe u v

/-- The left translate `x ↦ f (g * x)` of a bounded continuous function. -/
def ltrans {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) (f : G →ᵇ ℝ) :
    G →ᵇ ℝ :=
  f.compContinuous ⟨fun x => g * x, continuous_const_mul g⟩

/-- A topological group is amenable if there is a left-invariant mean on the bounded continuous
real functions on it. -/
def Amenable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∃ m : (G →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f : G →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧ m 1 = 1 ∧
    ∀ (g : G) (f : G →ᵇ ℝ), m (ltrans g f) = m f

section Compact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem finiteIndex_of_compact_open {A B : Subgroup G} (hA : IsCompact (A : Set G))
    (hB : IsOpen (B : Set G)) : (B.subgroupOf A).FiniteIndex := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : Finite (A ⧸ B.subgroupOf A) :=
    Subgroup.quotient_finite_of_isOpen _ (hB.preimage continuous_subtype_val)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finite_image_mk {U : Subgroup G} (hU : IsOpen (U : Set G)) {K : Set G} (hK : IsCompact K) :
    ((QuotientGroup.mk : G → G ⧸ U) '' K).Finite := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  exact (hK.image QuotientGroup.continuous_mk).finite_of_discrete

theorem finOrb_of_compact {U S : Subgroup G} (hU : IsOpen (U : Set G))
    (hS : IsCompact (S : Set G)) : FinOrb S (G ⧸ U) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine (finite_image_mk hU (hS.image (continuous_mul_const g))).subset ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨s * g, ⟨s, s.2, rfl⟩, rfl⟩

theorem commensurated_of_compact_open {U : Subgroup G} (hU : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) : Commensurated U := by
  intro g
  have h1 : (U.map (MulAut.conj g).toMonoidHom : Set G) = (fun x => g * x * g⁻¹) '' U := by
    ext; simp [MulAut.conj_apply]
  have h2 : IsCompact (U.map (MulAut.conj g).toMonoidHom : Set G) := by
    rw [h1]; exact hUc.image (by fun_prop)
  have h3 : IsOpen (U.map (MulAut.conj g).toMonoidHom : Set G) := by
    rw [h1]
    exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenMap _ hU
  exact ⟨finiteIndex_of_compact_open hUc (hU.inter h3),
    finiteIndex_of_compact_open h2 (hU.inter h3)⟩

end Compact

section Main

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For a compact open subgroup `U`, amenability of `G` means that `G ⧸ U` has an invariant
mean. -/
theorem amenable_iff [IsTopologicalGroup G] {U : Subgroup G} (hU : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) : Amenable G ↔ HasInvMean G (G ⧸ U) := by
  classical
  constructor
  · rintro ⟨m, hnn, hone, hinv⟩
    have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
    let p : ∀ f : G ⧸ U → ℝ, Bdd f → G →ᵇ ℝ := fun f h =>
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x)
        (continuous_of_discreteTopology.comp QuotientGroup.continuous_mk) h.choose
        fun x => h.choose_spec _
    let M : Mean (G ⧸ U) :=
      { val := fun f => if h : Bdd f then m (p f h) else 0
        add := fun f g hf hg => by
          simp only [hf, hg, hf.add hg, dite_true]
          rw [← map_add]
          exact congrArg m (by ext; rfl)
        smul := fun c f hf => by
          simp only [hf, hf.smul c, dite_true]
          rw [← smul_eq_mul, ← map_smul]
          exact congrArg m (by ext; rfl)
        nonneg := fun f hf h => by
          simp only [hf, dite_true]
          exact hnn _ fun x => h x
        one := by
          simp only [bdd_const, dite_true]
          refine Eq.trans ?_ hone
          exact congrArg m (by ext; rfl) }
    refine ⟨M, fun g f hf => ?_⟩
    simp only [M, hf, hf.comp, dite_true]
    refine Eq.trans ?_ (hinv g (p f hf))
    exact congrArg m (by ext; rfl)
  · rintro ⟨m, hm⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
    let _ : MeasurableSpace U := borel U
    have : BorelSpace U := ⟨rfl⟩
    let μ : Measure U := Measure.haarMeasure ⊤
    have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts U))⟩
    let I : (G →ᵇ ℝ) → G ⧸ U → ℝ := fun f => Quotient.lift (fun g => ∫ u : U, f (g * u) ∂μ) (by
      intro a b hab
      have h : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.1 hab
      change ∫ u : U, f (a * u) ∂μ = ∫ u : U, f (b * u) ∂μ
      rw [← integral_mul_left_eq_self (fun u : U => f (a * u)) (⟨_, h⟩ : U)]
      simp [← mul_assoc])
    have hint : ∀ (f : G →ᵇ ℝ) (g : G), Integrable (fun u : U => f (g * u)) μ := fun f g =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    have hI : ∀ f, Bdd (I f) := fun f => ⟨‖f‖, fun x => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
        (Eventually.of_forall fun u => f.norm_coe_le_norm _)).trans (by simp)⟩
    refine ⟨⟨⟨fun f => m.val (I f), fun f g => ?_⟩, fun c f => ?_⟩, fun f hf => ?_, ?_, fun g f => ?_⟩
    · rw [← m.add _ _ (hI f) (hI g)]
      refine congrArg m.val (funext fun x => ?_)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact integral_add (hint f x) (hint g x)
    · change m.val (I (c • f)) = c * m.val (I f)
      rw [← m.smul _ _ (hI f)]
      refine congrArg m.val (funext fun x => ?_)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact integral_const_mul c _
    · refine m.nonneg _ (hI f) fun x => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact integral_nonneg fun u => hf _
    · refine Eq.trans (congrArg m.val (funext fun x => ?_)) m.one
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      change ∫ u : U, (1 : ℝ) ∂μ = 1
      simp
    · refine Eq.trans (congrArg m.val (funext fun x => ?_)) (hm g _ (hI f))
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      change ∫ u : U, f (g * (x * u)) ∂μ = ∫ u : U, f (g * x * u) ∂μ
      simp_rw [mul_assoc]

variable {H : Type v} [Group H] [TopologicalSpace H]

/-- Amenability passes to closed subgroups. -/
theorem Amenable.of_isClosedEmbedding [TDLC G] [TDLC H] (h : Amenable G) (i : H →* G)
    (hi : IsClosedEmbedding i) : Amenable H := by
  classical
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  obtain ⟨V, hV, hVc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : H))
  obtain ⟨m, hm⟩ := (amenable_iff hU hUc).1 h
  rw [amenable_iff hV hVc]
  let _ : MulAction H (G ⧸ U) := MulAction.compHom _ i
  have hsm : ∀ (h : H) (x : G ⧸ U), h • x = i h • x := fun _ _ => rfl
  have hY : HasInvMean H (G ⧸ U) := ⟨m, fun h => hm (i h)⟩
  let rep : G ⧸ U → G ⧸ U := fun y => (Quotient.mk (MulAction.orbitRel H (G ⧸ U)) y).out
  have hrep : ∀ y, ∃ h : H, h • rep y = y := fun y =>
    MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq
      (Quotient.mk (MulAction.orbitRel H (G ⧸ U)) y)).symm)
  have hrep' : ∀ (h : H) y, rep (h • y) = rep y := fun h y => by
    have : Quotient.mk (MulAction.orbitRel H (G ⧸ U)) (h • y) = Quotient.mk _ y :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, rfl⟩)
    simp only [rep, this]
  let T : G ⧸ U → Set (H ⧸ V) := fun y => (fun h : H => (h : H ⧸ V)) '' {h | h • rep y = y}
  have hT : ∀ y, (T y).Finite := by
    intro y
    refine finite_image_mk hV ?_
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (rep y)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective y
    have hK : IsCompact ((fun u => b * u * a⁻¹) '' (U : Set G)) := hUc.image (by fun_prop)
    convert hi.isCompact_preimage hK using 1
    ext h
    rw [Set.mem_ofPred_eq, hsm, ← ha, ← hb]
    simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
    change ((i h * a : G) : G ⧸ U) = b ↔ _
    rw [eq_comm, QuotientGroup.eq]
    constructor
    · exact fun h' => ⟨_, h', by group⟩
    · rintro ⟨u, hu, h'⟩
      rw [← h']
      simpa [mul_assoc] using hu
  refine hY.of_finsets (fun y => (hT y).toFinset) (fun y => ?_) fun g y x hx => ?_
  · obtain ⟨h, hh⟩ := hrep y
    exact ⟨h, (hT y).mem_toFinset.2 ⟨h, hh, rfl⟩⟩
  · obtain ⟨h, hh, rfl⟩ := (hT y).mem_toFinset.1 hx
    refine (hT _).mem_toFinset.2 ⟨g * h, ?_, rfl⟩
    change (g * h) • rep (g • y) = g • y
    rw [hrep', mul_smul, show h • rep y = y from hh]

theorem Amenable.subgroup [TDLC G] (h : Amenable G) {A : Subgroup G} (hA : IsClosed (A : Set G)) :
    Amenable A :=
  have := TDLC.of_isClosed hA
  h.of_isClosedEmbedding A.subtype hA.isClosedEmbedding_subtypeVal

/-- Amenability passes to Hausdorff quotients. -/
theorem Amenable.of_quotient [TDLC G] [IsTopologicalGroup H] (h : Amenable G) (q : G →* H)
    (hq : IsOpenQuotientMap q) : Amenable H := by
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  have hV : IsOpen (U.map q : Set H) := isOpen_map hq.isOpenMap hU
  have hVc : IsCompact (U.map q : Set H) := by
    rw [Subgroup.coe_map]; exact hUc.image hq.continuous
  obtain ⟨m, hm⟩ := (amenable_iff hU hUc).1 h
  rw [amenable_iff hV hVc]
  let φ : G ⧸ U → H ⧸ U.map q := Quotient.lift (fun g => (q g : H ⧸ U.map q)) (by
    intro a b hab
    have h : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.1 hab
    exact QuotientGroup.eq.2 ⟨_, h, by simp⟩)
  refine ⟨m.map φ, fun h f hf => ?_⟩
  obtain ⟨g, rfl⟩ := hq.surjective h
  refine Eq.trans (congrArg m.val (funext fun x => ?_)) (hm g _ (hf.comp φ))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  change f (((q g * q x : H)) : H ⧸ U.map q) = f ((q (g * x) : H) : H ⧸ U.map q)
  rw [map_mul]

/-- A directed union of amenable open subgroups is amenable. -/
theorem Amenable.of_directed [TDLC G] {ι : Type*} (O : ι → Subgroup G)
    (hO : ∀ i, IsOpen (O i : Set G)) (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i)
    (h : ∀ i, Amenable (O i)) : Amenable G := by
  classical
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  rw [amenable_iff hU hUc]
  have h1 : ∀ i, ∃ m : Mean (G ⧸ U), ∀ g ∈ O i, InvUnder m g := by
    intro i
    have hV : IsOpen (U.subgroupOf (O i) : Set (O i)) := hU.preimage continuous_subtype_val
    have hVc : IsCompact (U.subgroupOf (O i) : Set (O i)) :=
      ((O i).isClosed_of_isOpen (hO i)).isClosedEmbedding_subtypeVal.isCompact_preimage hUc
    obtain ⟨m, hm⟩ := (amenable_iff hV hVc).1 (h i)
    let φ : O i ⧸ U.subgroupOf (O i) → G ⧸ U := Quotient.lift (fun g => ((g : G) : G ⧸ U)) (by
      intro a b hab
      have h : a⁻¹ * b ∈ U.subgroupOf (O i) := QuotientGroup.leftRel_apply.1 hab
      exact QuotientGroup.eq.2 h)
    refine ⟨m.map φ, fun g hg f hf => ?_⟩
    refine Eq.trans (congrArg m.val (funext fun x => ?_)) (hm ⟨g, hg⟩ _ (hf.comp φ))
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  choose m hm using h1
  choose j hj using hu
  have hF : ∀ F : Finset G, ∃ i, ∀ g ∈ F, g ∈ O i := by
    intro F
    have : Nonempty ι := ⟨j 1⟩
    obtain ⟨i, hi⟩ := hd.finset_le (F.image j)
    exact ⟨i, fun g hg => hi _ (Finset.mem_image_of_mem j hg) (hj g)⟩
  choose k hk using hF
  let u : Ultrafilter (Finset G) := Ultrafilter.of atTop
  refine ⟨Mean.ultralimit u fun F => m (k F), fun g f hf => ?_⟩
  refine tendsto_nhds_unique (Mean.ultralimit_tendsto u _ (hf.comp (g • ·))) ?_
  refine (Mean.ultralimit_tendsto u _ hf).congr' ?_
  have : ∀ᶠ F : Finset G in atTop, g ∈ F :=
    (eventually_ge_atTop ({g} : Finset G)).mono fun F hF => hF (Finset.mem_singleton_self g)
  exact Ultrafilter.of_le _ (this.mono fun F hF => (hm _ g (hk F g hF) f hf).symm)

theorem Amenable.of_compact [IsTopologicalGroup G] [CompactSpace G] : Amenable G := by
  rw [amenable_iff (U := ⊤) isOpen_univ isCompact_univ]
  exact hasInvMean_of_fixed ((1 : G) : G ⧸ (⊤ : Subgroup G)) fun g =>
    Quotient.sound (QuotientGroup.leftRel_apply.2 trivial)

end Main

end AmenableNonElementaryGroup
