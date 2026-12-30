import Conjectures.AmenableNonElementaryGroup.Elementary
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Instances.Discrete

/-!
# Topologically perfect groups and topological semidirect products

`TopPerfect G` says that the commutator subgroup of `G` is dense.  For topological groups `N` and `G`
and a continuous action `φ` of `G` on `N`, the semidirect product `N ⋊[φ] G` carries the product
topology.  The file proves that the semidirect product is a t.d.l.c.s.c. group, is elementary, or is
topologically perfect if both factors have the property.
-/

namespace SimpleElementaryGroupsRank

open Topology AmenableNonElementaryGroup

universe u

section TopPerfect

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- A topological group is topologically perfect if its commutator subgroup is dense. -/
def TopPerfect (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  Dense (commutator G : Set G)

/-- The closure of the commutator subgroup. -/
def clComm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subgroup G :=
  (commutator G).topologicalClosure

instance : (clComm G).Normal := Subgroup.is_normal_topologicalClosure _

theorem isClosed_clComm : IsClosed (clComm G : Set G) := Subgroup.isClosed_topologicalClosure _

theorem commutator_mem_clComm (x y : G) : x * y * x⁻¹ * y⁻¹ ∈ clComm G :=
  Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
    (Subgroup.mem_top y))

theorem topPerfect_iff : TopPerfect G ↔ clComm G = ⊤ := by
  rw [TopPerfect, dense_iff_closure_eq, clComm, ← Subgroup.coe_eq_univ,
    Subgroup.topologicalClosure_coe]

/-- The image of a topologically perfect group lies in the closure of the commutator subgroup. -/
theorem TopPerfect.map_mem (h : TopPerfect G) (f : G →* H) (hf : Continuous f) (g : G) :
    f g ∈ clComm H := by
  have h1 : clComm G ≤ (clComm H).comap f := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_clComm.preimage hf)
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_trans ?_ (Subgroup.le_topologicalClosure _)
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact h1 (by rw [topPerfect_iff.1 h]; trivial)

omit [IsTopologicalGroup G] in
theorem topPerfect_of_isPerfect [Group.IsPerfect G] : TopPerfect G := by
  rw [TopPerfect, Group.IsPerfect.commutator_eq_top, Subgroup.coe_top]
  exact dense_univ

omit [IsTopologicalGroup H] in
/-- The closed subgroup of `H` that contains the commutators of the elements of a subgroup `f(G)` with
`G` topologically perfect contains `f(G)`. -/
theorem TopPerfect.map_mem_of_commutators (h : TopPerfect G) (f : G →* H) (hf : Continuous f)
    {R : Subgroup H} (hR : IsClosed (R : Set H))
    (hc : ∀ a b : G, f (a * b * a⁻¹ * b⁻¹) ∈ R) (g : G) : f g ∈ R := by
  have h1 : clComm G ≤ R.comap f := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hR.preimage hf)
    rw [commutator_def, Subgroup.commutator_le]
    exact fun a _ b _ => hc a b
  exact h1 (by rw [topPerfect_iff.1 h]; trivial)

end TopPerfect

section Semidirect

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  {φ : G →* MulAut N}

/-- The product topology on a semidirect product. -/
scoped instance : TopologicalSpace (N ⋊[φ] G) :=
  .induced SemidirectProduct.equivProd inferInstance

/-- The underlying space of a semidirect product is the product. -/
def homeoProd (φ : G →* MulAut N) : N ⋊[φ] G ≃ₜ N × G :=
  SemidirectProduct.equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

theorem continuous_left : Continuous fun x : N ⋊[φ] G => x.left :=
  continuous_fst.comp (homeoProd φ).continuous

theorem continuous_right : Continuous fun x : N ⋊[φ] G => x.right :=
  continuous_snd.comp (homeoProd φ).continuous

theorem continuous_semidirect {X : Type*} [TopologicalSpace X] {f : X → N ⋊[φ] G}
    (h1 : Continuous fun x => (f x).left) (h2 : Continuous fun x => (f x).right) : Continuous f :=
  (homeoProd φ).isInducing.continuous_iff.2 (h1.prodMk h2)

theorem continuous_inl : Continuous (SemidirectProduct.inl : N →* N ⋊[φ] G) :=
  continuous_semidirect continuous_id continuous_const

theorem continuous_inr : Continuous (SemidirectProduct.inr : G →* N ⋊[φ] G) :=
  continuous_semidirect continuous_const continuous_id

theorem isTopologicalGroup_semidirect [IsTopologicalGroup N] [IsTopologicalGroup G]
    (hφ : Continuous fun p : G × N => φ p.1 p.2) : IsTopologicalGroup (N ⋊[φ] G) where
  continuous_mul := by
    refine continuous_semidirect ?_ ?_
    · exact (continuous_left.comp continuous_fst).mul (hφ.comp
        ((continuous_right.comp continuous_fst).prodMk (continuous_left.comp continuous_snd)))
    · exact (continuous_right.comp continuous_fst).mul (continuous_right.comp continuous_snd)
  continuous_inv := by
    refine continuous_semidirect ?_ ?_
    · exact hφ.comp (continuous_right.inv.prodMk continuous_left.inv)
    · exact continuous_right.inv

/-- A semidirect product of t.d.l.c.s.c. groups is a t.d.l.c.s.c. group. -/
theorem tdlcsc_semidirect [TDLCSC N] [TDLCSC G] (hφ : Continuous fun p : G × N => φ p.1 p.2) :
    TDLCSC (N ⋊[φ] G) := by
  have := isTopologicalGroup_semidirect hφ
  have e := homeoProd φ
  have : LocallyCompactSpace (N ⋊[φ] G) := e.isClosedEmbedding.locallyCompactSpace
  have : T2Space (N ⋊[φ] G) := e.isEmbedding.t2Space
  have : TotallyDisconnectedSpace (N ⋊[φ] G) :=
    e.isEmbedding.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : SecondCountableTopology (N ⋊[φ] G) := e.isEmbedding.secondCountableTopology
  exact { }

/-- A semidirect product of elementary groups is elementary. -/
theorem elementary_semidirect {N G : Type u} [Group N] [Group G] [TopologicalSpace N]
    [TopologicalSpace G] {φ : G →* MulAut N} (hN : Elementary N) (hG : Elementary G)
    (hφ : Continuous fun p : G × N => φ p.1 p.2) : Elementary (N ⋊[φ] G) := by
  have := hN.tdlcsc
  have := hG.tdlcsc
  have := tdlcsc_semidirect hφ
  refine (Ranked.of_ker SemidirectProduct.rightHom continuous_right hG.ranked ?_).elementary
  refine hN.ranked.of_injective ⟨⟨fun x => x.1.left, rfl⟩, fun x y => ?_⟩
    (continuous_left.comp continuous_subtype_val) fun x y hxy => ?_
  · have : x.1.right = 1 := x.2
    simp [this]
  · refine Subtype.ext (SemidirectProduct.ext hxy ?_)
    exact (show x.1.right = 1 from x.2).trans (show y.1.right = 1 from y.2).symm

theorem tdlcsc_of_discrete (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Countable G] : TDLCSC G := by
  have : IsTopologicalGroup G := inferInstance
  have : LocallyCompactSpace G := ⟨fun x n hn => ⟨{x}, by simp, by simpa using mem_of_mem_nhds hn,
    isCompact_singleton⟩⟩
  have : SecondCountableTopology G := inferInstance
  exact { toTDLC := { } }

/-- The extension of an elementary group by a countable discrete group is elementary. -/
theorem elementary_semidirect_discrete {N : Type u} {G : Type} [Group N] [Group G]
    [TopologicalSpace N] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
    {φ : G →* MulAut N} (hN : Elementary N) (hφ : Continuous fun p : G × N => φ p.1 p.2) :
    Elementary (N ⋊[φ] G) := by
  have := hN.tdlcsc
  have := tdlcsc_of_discrete G
  have := tdlcsc_semidirect hφ
  have := tdlcsc_of_discrete (ULift.{u} G)
  let d : N ⋊[φ] G →* ULift.{u} G := ⟨⟨fun x => ULift.up x.right, rfl⟩, fun _ _ => rfl⟩
  refine (Ranked.of_ker d (continuous_uliftUp.comp continuous_right) ranked_of_discrete
    ?_).elementary
  have hr : ∀ x : d.ker, x.1.right = 1 := fun x => congrArg ULift.down x.2
  refine hN.ranked.of_injective ⟨⟨fun x => x.1.left, rfl⟩, fun x y => ?_⟩
    (continuous_left.comp continuous_subtype_val) fun x y hxy => ?_
  · simp [hr x]
  · exact Subtype.ext (SemidirectProduct.ext hxy ((hr x).trans (hr y).symm))

/-- A semidirect product of topologically perfect groups is topologically perfect. -/
theorem topPerfect_semidirect [IsTopologicalGroup N] [IsTopologicalGroup G]
    (hφ : Continuous fun p : G × N => φ p.1 p.2) (hN : TopPerfect N) (hG : TopPerfect G) :
    TopPerfect (N ⋊[φ] G) := by
  have := isTopologicalGroup_semidirect hφ
  refine topPerfect_iff.2 (eq_top_iff.2 fun x _ => ?_)
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem _ (hN.map_mem _ continuous_inl _) (hG.map_mem _ continuous_inr _)

/-- The normal factor is open if the other factor is discrete. -/
theorem isOpenEmbedding_inl [DiscreteTopology G] :
    IsOpenEmbedding (SemidirectProduct.inl : N →* N ⋊[φ] G) := by
  refine .of_continuous_injective_isOpenMap continuous_inl SemidirectProduct.inl_injective ?_
  intro W hW
  have : (SemidirectProduct.inl : N →* N ⋊[φ] G) '' W =
      (fun x => x.left) ⁻¹' W ∩ (fun x => x.right) ⁻¹' {1} := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x.left, h1, SemidirectProduct.ext rfl h2.symm⟩
  rw [this]
  exact (hW.preimage continuous_left).inter ((isOpen_discrete _).preimage continuous_right)

/-- An action on a discrete group by automorphisms is continuous if the stabilisers are open. -/
theorem continuous_action_of_discrete [DiscreteTopology N] [IsTopologicalGroup G]
    (h : ∀ n : N, {g : G | φ g n = n} ∈ 𝓝 1) : Continuous fun p : G × N => φ p.1 p.2 := by
  refine continuous_prod_of_discrete_right.2 fun n => ?_
  refine continuous_discrete_rng.2 fun m => ?_
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have h1 : (fun x => g⁻¹ * x) ⁻¹' {g : G | φ g n = n} ∈ 𝓝 g :=
    (by fun_prop : ContinuousAt (fun x => g⁻¹ * x) g).preimage_mem_nhds (by simpa using h n)
  filter_upwards [h1] with x hx
  have hx : φ (g⁻¹ * x) n = n := hx
  have hg : φ g n = m := hg
  change φ x n = m
  rw [← hg]
  conv_rhs => rw [← hx]
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]

end Semidirect

end SimpleElementaryGroupsRank
