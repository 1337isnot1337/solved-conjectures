import Conjectures.AmenableNonElementaryGroup.AmenableExtension
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The class of amenable elementary groups

`ClassA G` is the class `𝒜` of the written proof, the elementary groups that are amenable, and the file
proves its closure properties.  `hasInvMean_of_comm`: a commutative group has an invariant mean.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise

universe u v

section Discrete

theorem exists_mean_finset {G : Type*} [Group G] (hG : ∀ a b : G, a * b = b * a) (F : Finset G) :
    ∃ m : Mean G, ∀ g ∈ F, InvUnder m g := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨.dirac 1, by simp⟩
  | insert g F _ ih =>
    obtain ⟨m, hm⟩ := ih
    let s : ℕ → Finset ℕ := fun n => Finset.range (n + 1)
    let P : ℕ → (G → ℝ) → G → ℝ := fun n f x => favg (s n) fun j => f (g ^ j * x)
    have hs : ∀ n, (s n).Nonempty := fun n => ⟨0, by simp [s]⟩
    have hP : ∀ n f, Bdd f → Bdd (P n f) := fun n f ⟨C, hC⟩ =>
      ⟨C, fun x => abs_favg_le _ (fun j => hC _) 0⟩
    let μ : ℕ → Mean G := fun n => m.comap (P n) (fun f f' _ _ x => favg_add _ _ _)
      (fun c f _ x => favg_smul _ _ _) (hP n) (fun f _ h x => favg_nonneg _ fun j => h _)
      fun x => favg_one (hs n)
    let u : Ultrafilter ℕ := Ultrafilter.of atTop
    refine ⟨Mean.ultralimit u μ, fun h hh f hf => ?_⟩
    have h1 := Mean.ultralimit_tendsto u μ hf
    have h2 := Mean.ultralimit_tendsto u μ (hf.comp (h • ·))
    rcases Finset.mem_insert.1 hh with rfl | hh
    · obtain ⟨C, hC⟩ := id hf
      have h3 : Tendsto (fun n => (μ n).val (fun x => f (h • x)) - (μ n).val f) u (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => 2 * C * (1 / ((n : ℝ) + 1))) u (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C)
            |>.mono_left (Ultrafilter.of_le _)
        refine squeeze_zero_norm (fun n => ?_) h0
        have hx : ∀ x, P n (fun x => f (h • x)) x - P n f x =
            (f (h ^ (n + 1) * x) - f x) * (1 / ((n : ℝ) + 1)) := by
          intro x
          have h4 : ∑ j ∈ Finset.range (n + 1), f (h ^ (j + 1) * x) -
              ∑ j ∈ Finset.range (n + 1), f (h ^ j * x) = f (h ^ (n + 1) * x) - f x := by
            rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => f (h ^ j * x))]
            simp
          simp only [P, favg, s, Finset.card_range, smul_eq_mul, ← mul_assoc, ← pow_succ']
          rw [← sub_div, h4]
          push_cast
          ring
        change ‖m.val (P n fun x => f (h • x)) - m.val (P n f)‖ ≤ _
        rw [← m.sub (hP n _ (hf.comp _)) (hP n f hf)]
        refine m.abs_le fun x => ?_
        rw [hx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := abs_sub (f (h ^ (n + 1) * x)) (f x)
        linarith [hC (h ^ (n + 1) * x), hC x]
      exact sub_eq_zero.1 (tendsto_nhds_unique (h2.sub h1) h3)
    · refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
      change m.val (P n f) = m.val (P n fun x => f (h • x))
      rw [← hm h hh _ (hP n f hf)]
      refine congrArg m.val (funext fun x => ?_)
      simp only [P, smul_eq_mul]
      refine congrArg _ (funext fun j => ?_)
      rw [← mul_assoc, ← mul_assoc, hG (g ^ j) h]

theorem hasInvMean_of_comm {G : Type*} [Group G] (hG : ∀ a b : G, a * b = b * a) :
    HasInvMean G G := by
  classical
  choose m hm using exists_mean_finset hG
  let u : Ultrafilter (Finset G) := Ultrafilter.of atTop
  refine ⟨Mean.ultralimit u m, fun g f hf => ?_⟩
  refine tendsto_nhds_unique (Mean.ultralimit_tendsto u _ (hf.comp (g • ·))) ?_
  refine (Mean.ultralimit_tendsto u _ hf).congr' ?_
  have : ∀ᶠ F : Finset G in atTop, g ∈ F :=
    (eventually_ge_atTop ({g} : Finset G)).mono fun F hF => hF (Finset.mem_singleton_self g)
  exact Ultrafilter.of_le _ (this.mono fun F hF => (hm F g hF f hf).symm)

instance (priority := 100) TDLC.of_discrete {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : TDLC G where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
  toTotallyDisconnectedSpace := inferInstance

instance (priority := 100) TDLCSC.of_discrete {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] : TDLCSC G where
  toTDLC := inferInstance
  toSecondCountableTopology := inferInstance

end Discrete

/-- The class `𝒜`: the elementary groups that are amenable. -/
structure ClassA (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  tdlcsc : TDLCSC G
  elementary : Elementary G
  amenable : Amenable G

section ClassA

variable {G H Q : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group Q] [TopologicalSpace Q]

theorem ClassA.of_compact [TDLCSC G] [CompactSpace G] : ClassA G :=
  ⟨inferInstance, .profinite G, .of_compact⟩

theorem ClassA.of_discrete [DiscreteTopology G] [Countable G] (h : Amenable G) : ClassA G :=
  ⟨inferInstance, .discrete G, h⟩

theorem ClassA.of_isClosedEmbedding [TDLCSC H] (h : ClassA G) (i : H →* G)
    (hi : IsClosedEmbedding i) : ClassA H :=
  have := h.tdlcsc
  ⟨inferInstance, .closedSubgroup H G i hi h.elementary, h.amenable.of_isClosedEmbedding i hi⟩

theorem ClassA.subgroup (h : ClassA G) {A : Subgroup G} (hA : IsClosed (A : Set G)) : ClassA A :=
  have := h.tdlcsc
  have := TDLCSC.of_isClosed hA
  h.of_isClosedEmbedding A.subtype hA.isClosedEmbedding_subtypeVal

theorem ClassA.of_quotient (h : ClassA G) [IsTopologicalGroup Q] [T2Space Q] (q : G →* Q)
    (hq : IsOpenQuotientMap q) : ClassA Q :=
  have := h.tdlcsc
  have := TDLCSC.of_quotient q hq
  ⟨inferInstance, .quotient G Q q hq h.elementary, h.amenable.of_quotient q hq⟩

/-- A continuous surjective homomorphism of t.d.l.c.s.c. groups is open. -/
theorem isOpenQuotientMap_of_surjective [TDLCSC G] [TDLC Q] (q : G →* Q) (hq : Continuous q)
    (hs : Function.Surjective q) : IsOpenQuotientMap q :=
  ⟨hs, hq, MonoidHom.isOpenMap_of_sigmaCompact q hs hq⟩

/-- The class `𝒜` is closed under extensions. -/
theorem ClassA.of_extension [TDLCSC G] (q : G →* Q) (hq : Continuous q)
    (hs : Function.Surjective q) (hN : ClassA q.ker) (hQ : ClassA Q) : ClassA G :=
  have := hQ.tdlcsc
  have hq' := isOpenQuotientMap_of_surjective q hq hs
  have hc : IsClosed (q.ker : Set G) := isClosed_singleton.preimage hq
  ⟨inferInstance, .extension q.ker G Q q.ker.subtype q hc.isClosedEmbedding_subtypeVal hq'
    (Subgroup.range_subtype _) hN.elementary hQ.elementary,
    .of_extension q hq' hN.amenable hQ.amenable⟩

theorem ClassA.of_normal [TDLCSC G] {N : Subgroup G} [N.Normal] (_hN : IsClosed (N : Set G))
    (h : ClassA N) (hq : ClassA (G ⧸ N)) : ClassA G := by
  refine .of_extension (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N) ?_ hq
  rwa [QuotientGroup.ker_mk']

/-- An extension of a group in `𝒜` by a compact group. -/
theorem ClassA.of_compact_quotient [TDLCSC G] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (h : ClassA N) {K : Set G} (hK : IsCompact K)
    (hKN : ∀ g : G, ∃ k ∈ K, k⁻¹ * g ∈ N) : ClassA G := by
  have := TDLCSC.quotient N hN
  have : CompactSpace (G ⧸ N) := by
    refine ⟨?_⟩
    convert hK.image (QuotientGroup.continuous_mk (N := N))
    symm
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk, hkg⟩ := hKN g
    exact ⟨k, hk, QuotientGroup.eq.2 hkg⟩
  exact .of_normal hN h .of_compact

/-- A directed union of open subgroups in `𝒜`. -/
theorem ClassA.of_directed [TDLCSC G] {ι : Type u} (O : ι → Subgroup G)
    (hO : ∀ i, IsOpen (O i : Set G)) (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i)
    (h : ∀ i, ClassA (O i)) : ClassA G :=
  ⟨inferInstance, .directedUnion G ι O hO hd hu fun i => (h i).elementary,
    .of_directed O hO hd hu fun i => (h i).amenable⟩

/-- If `G = D ⬝ H` with a compact normal subgroup `D` and the image `H` of a group in `𝒜`, then `G`
is in `𝒜`. -/
theorem ClassA.of_compact_normal [TDLCSC G] {D : Subgroup G} [D.Normal]
    (hD : IsCompact (D : Set G)) (h : ClassA H) (i : H →* G) (hi : Continuous i)
    (hG : ∀ g : G, ∃ x : H, (i x)⁻¹ * g ∈ D) : ClassA G := by
  have := h.tdlcsc
  have := TDLCSC.quotient D hD.isClosed
  have := TDLCSC.of_isClosed hD.isClosed
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  refine .of_normal hD.isClosed .of_compact (h.of_quotient ((QuotientGroup.mk' D).comp i)
    (isOpenQuotientMap_of_surjective _ (QuotientGroup.continuous_mk.comp hi) fun x => ?_))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨x, hx⟩ := hG g
  exact ⟨x, QuotientGroup.eq.2 hx⟩

end ClassA

end AmenableNonElementaryGroup
