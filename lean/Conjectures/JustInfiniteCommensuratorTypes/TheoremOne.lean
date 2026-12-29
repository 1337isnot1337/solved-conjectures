import Conjectures.JustInfiniteCommensuratorTypes.Linear
import Conjectures.JustInfiniteCommensuratorTypes.TowerOne

/-!
# Theorem 1 and Questions 5 and 6

`theorem_one` is Theorem 1 of the written proof.  `question_five_no` and `question_six_no` are the
negative answers to Questions 5 and 6 of Barnea, Ershov and Weigel.
-/

namespace JustInfiniteCommensuratorTypes

open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank JustInfiniteDenseNormalSubgroup
  Topology Filter

/-- A compact open subgroup of the group of a tower has no injective continuous homomorphism to a
group `GL_n(K)` over a nonarchimedean local field `K`. -/
theorem Tower.not_linear {𝒯 : Tower} {G : Subgroup 𝒯.M} (hG : IsOpen (G : Set 𝒯.M))
    (hGc : IsCompact (G : Set 𝒯.M)) (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) (f : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  have : T2Space K := inferInstance
  have := profin hGc
  obtain ⟨p, hp, U, hU, h⟩ := exists_nhds_tendsto_pow K (Fin n)
  have := Fact.mk hp
  have h1 : f ⁻¹' U ∈ 𝓝 (1 : G) := hf.continuousAt (by rwa [map_one])
  obtain ⟨t, ht, hto, h1t⟩ := mem_nhds_iff.1 h1
  obtain ⟨N, hN⟩ := exists_openNormal_le hto h1t
  obtain ⟨_, ⟨x, hx, rfl⟩, m, hm⟩ := exists_pow_notMem p (U := N.toSubgroup.map G.subtype)
    (hG.isOpenMap_subtype_val _ N.isOpen')
  -- the image of the complement of `B_m` is a closed set that does not contain 1
  let Z : Set G := (Subtype.val ⁻¹' (𝒯.B m : Set 𝒯.M))ᶜ
  have hZ : IsClosed (f '' Z) :=
    (((𝒯.isOpen_B m).preimage continuous_subtype_val).isClosed_compl.isCompact.image hf).isClosed
  have h2 : (f '' Z)ᶜ ∈ 𝓝 (1 : Matrix.GeneralLinearGroup (Fin n) K) :=
    hZ.isOpen_compl.mem_nhds (by
      rintro ⟨z, hz, hz1⟩
      exact hz ((hinj (hz1.trans (map_one f).symm)) ▸ (𝒯.B m).one_mem))
  obtain ⟨k, hk⟩ := ((h _ (ht (hN hx))).eventually h2).exists
  exact hk ⟨x ^ p ^ k, hm k, map_pow _ _ _⟩

/-- The group `G = B_0` of Theorem 1. -/
abbrev GOne : Type := towerOne.B 0

theorem hereditarilyJustInfinite_GOne : HereditarilyJustInfinite GOne :=
  Tower.hereditarilyJustInfinite (towerOne.isOpen_B 0) (towerOne.isCompact_B 0)

theorem virtualCenter_GOne : virtualCenter GOne = ⊥ := Tower.virtualCenter_sub (towerOne.isOpen_B 0)

theorem isOpenEmbedding_GOne : IsOpenEmbedding (towerOne.B 0).subtype :=
  (towerOne.isOpen_B 0).isOpenEmbedding_subtypeVal

theorem GOne_le_small : towerOne.B 0 ≤ small := Tower.B_le_sub 0

theorem simpleType_GOne : SimpleType GOne :=
  simpleType_of_envelope hereditarilyJustInfinite_GOne virtualCenter_GOne isOpenEmbedding_GOne
    topologicallySimple_big

/-- **Theorem 1.**  There is a hereditarily just infinite profinite group `G` of simple type that is
not virtually procyclic and not virtually pro-`p` for any prime `p`, and `G` has a topologically
simple envelope `M'` with a proper open subgroup `M` that contains `G` and is also topologically
simple. -/
theorem theorem_one : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Profin G),
    HereditarilyJustInfinite G ∧ ¬ VirtuallyProcyclic G ∧ SimpleType G ∧
    (∀ p : ℕ, p.Prime → ∀ U : Subgroup G, IsOpen (U : Set G) → ¬ ProP p U) ∧
    ∃ (M' : Type) (_ : Group M') (_ : TopologicalSpace M') (_ : IsTopologicalGroup M')
      (η : G →* M'), IsOpenEmbedding η ∧ TopologicallySimple M' ∧
      ∃ M : Subgroup M', η.range ≤ M ∧ M ≠ ⊤ ∧ IsOpen (M : Set M') ∧ TopologicallySimple M := by
  refine ⟨GOne, inferInstance, inferInstance, inferInstance, hereditarilyJustInfinite_GOne, ?_,
    simpleType_GOne, fun p hp U hU => ?_, towerOne.M, inferInstance, inferInstance, inferInstance,
    (towerOne.B 0).subtype, isOpenEmbedding_GOne, topologicallySimple_big, small, ?_,
    small_ne_top, isOpen_small, topologicallySimple_small⟩
  · rw [virtuallyProcyclic_iff hereditarilyJustInfinite_GOne, not_not]
    exact virtualCenter_GOne
  · have := Fact.mk hp
    exact Tower.not_virtually_proP (towerOne.isOpen_B 0) p U hU
  · rw [Subgroup.range_subtype]
    exact GOne_le_small

/-- The two envelopes `M ⊂ M'` of Theorem 1 are not compactly generated. -/
theorem not_compactlyGenerated : (∀ K : Set towerOne.M, IsCompact K → Subgroup.closure K ≠ ⊤) ∧
    ∀ K : Set small, IsCompact K → Subgroup.closure K ≠ ⊤ :=
  ⟨fun _ hK => Tower.not_compactlyGenerated (fun j => alt_simple (stageOne j).card) hK,
    fun K hK => Tower.not_compactlyGenerated_sub (fun j => (stageOne j).simpleQ) K hK⟩

/-- The answer to Question 5 of Barnea, Ershov and Weigel is no.  Some hereditarily just infinite
profinite group of simple type is not isomorphic to a compact subgroup of a linear group over a
nonarchimedean local field; in particular it is not of Lie type. -/
theorem question_five_no : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Profin G),
    HereditarilyJustInfinite G ∧ SimpleType G ∧
    ∀ (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      (n : ℕ) (f : G →* Matrix.GeneralLinearGroup (Fin n) K), Continuous f →
      ¬ Function.Injective f :=
  ⟨GOne, inferInstance, inferInstance, inferInstance, hereditarilyJustInfinite_GOne,
    simpleType_GOne, fun K _ _ _ _ n f hf =>
      Tower.not_linear (towerOne.isOpen_B 0) (towerOne.isCompact_B 0) K n f hf⟩

/-- The answer to Question 6 of Barnea, Ershov and Weigel is no.  Some hereditarily just infinite
profinite group `G` of simple type has a topologically simple envelope whose canonical image in
`Comm G` is not `Onc (Comm G)`. -/
theorem question_six_no : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Profin G),
    HereditarilyJustInfinite G ∧ SimpleType G ∧
    ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L) (_ : IsTopologicalGroup L) (η : G →* L)
      (hη : IsOpenEmbedding η), TopologicallySimple L ∧ (envMap hη).range ≠ Onc (Comm G) := by
  let η : GOne →* small := (towerOne.B 0).subtype.codRestrict small fun g => GOne_le_small g.2
  have hη : IsOpenEmbedding η :=
    .of_comp η isOpen_small.isOpenEmbedding_subtypeVal isOpenEmbedding_GOne
  refine ⟨GOne, inferInstance, inferInstance, inferInstance, hereditarilyJustInfinite_GOne,
    simpleType_GOne, small, inferInstance, inferInstance, inferInstance, η, hη,
    topologicallySimple_small, fun h => small_ne_top (eq_top_iff.2 fun g _ => ?_)⟩
  have h1 : envMap isOpenEmbedding_GOne g ∈ (envMap hη).range := h ▸
    range_envMap_le_Onc hereditarilyJustInfinite_GOne virtualCenter_GOne isOpenEmbedding_GOne
      topologicallySimple_big ⟨g, rfl⟩
  obtain ⟨m, hm⟩ := h1
  have h2 : envMap hη m = envMap isOpenEmbedding_GOne (m : towerOne.M) :=
    commOf_eq fun u v huv => by
      rw [envIso_rel] at huv ⊢
      exact congrArg Subtype.val huv
  rw [h2] at hm
  exact envMap_injective isOpenEmbedding_GOne towerOne.virtualCenter_M hm ▸ m.2

end JustInfiniteCommensuratorTypes
