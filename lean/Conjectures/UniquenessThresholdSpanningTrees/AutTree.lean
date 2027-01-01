import Conjectures.MinimalSpanningForests
import Conjectures.UniquenessThresholdSpanningTrees.Average
import Mathlib.Algebra.Order.Group.End

/-!
# Invariance under all automorphisms

The last paragraph of Section 2: if a Cayley graph of a finitely generated group has a random spanning
tree whose law is invariant under the group, then it also has one whose law is invariant under all
automorphisms of the graph (`hasAutInvariantSpanningTree_iff`).

The automorphism group has the topology of pointwise convergence. The stabilizer of a vertex is a
compact open subgroup, and the law is averaged over the quotient by the group.
-/

open MeasureTheory Set Topology
open MinimalSpanningForests (HasInvariantSpanningTree cayTr pull sub_pull measurable_pull
  measurableSet_isTree)
open WiredMinimalSpanningForestEnds (sub LocallyFinite DegreeLE ball_finite_and_card_le)

namespace UniquenessThresholdSpanningTrees

/-- There is a random spanning tree of `G` whose law is invariant under all automorphisms. -/
def HasAutInvariantSpanningTree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ ν : Measure (Set G.edgeSet), IsProbabilityMeasure ν ∧ (∀ᵐ A ∂ν, (sub G A).IsTree) ∧
    ∀ t : G ≃g G, ν.map (pull t) = ν

section Topology

variable {V : Type*} [TopologicalSpace V] [DiscreteTopology V] {G : SimpleGraph V}

/-- An automorphism and its inverse as functions. -/
def autMap (h : G ≃g G) : (V → V) × (V → V) := (⇑h, ⇑h.symm)

/-- The topology of pointwise convergence of automorphisms and their inverses. -/
@[instance_reducible] def autTop : TopologicalSpace (G ≃g G) := .induced autMap inferInstance

attribute [local instance] autTop

omit [DiscreteTopology V] in
lemma autMap_inducing : IsInducing (autMap (G := G)) := ⟨rfl⟩

omit [DiscreteTopology V] in
lemma continuous_aut (x : V) : Continuous fun h : G ≃g G ↦ h x :=
  (continuous_apply x).comp (continuous_fst.comp autMap_inducing.continuous)

omit [DiscreteTopology V] in
lemma continuous_aut_symm (x : V) : Continuous fun h : G ≃g G ↦ h.symm x :=
  (continuous_apply x).comp (continuous_snd.comp autMap_inducing.continuous)

lemma isTopologicalGroup_aut : IsTopologicalGroup (G ≃g G) where
  continuous_mul := by
    have h1 : Continuous fun p : (G ≃g G) × V ↦ p.1 p.2 :=
      continuous_prod_of_discrete_right.2 continuous_aut
    have h2 : Continuous fun p : (G ≃g G) × V ↦ p.1.symm p.2 :=
      continuous_prod_of_discrete_right.2 continuous_aut_symm
    refine autMap_inducing.continuous_iff.2 (.prodMk (continuous_pi fun x ↦ ?_)
      (continuous_pi fun x ↦ ?_))
    · exact h1.comp (continuous_fst.prodMk ((continuous_aut x).comp continuous_snd))
    · exact h2.comp (continuous_snd.prodMk ((continuous_aut_symm x).comp continuous_fst))
  continuous_inv := autMap_inducing.continuous_iff.2
    (.prodMk (continuous_pi continuous_aut_symm) (continuous_pi continuous_aut))

lemma secondCountable_aut [Countable V] : SecondCountableTopology (G ≃g G) :=
  autMap_inducing.secondCountableTopology

/-- The stabilizer of a vertex. -/
def stab (G : SimpleGraph V) (x : V) : Subgroup (G ≃g G) where
  carrier := {h | h x = x}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b x) = x
    rw [show b x = x from hb]; exact ha
  inv_mem' {a} ha := by
    change a.symm x = x
    rw [RelIso.symm_apply_eq]; exact (show a x = x from ha).symm

lemma isOpen_stab (x : V) : IsOpen (stab G x : Set (G ≃g G)) :=
  (isOpen_discrete {x}).preimage (continuous_aut x)

omit [TopologicalSpace V] [DiscreteTopology V] in
lemma dist_le_of_stab (hc : G.Connected) {x : V} {h : G ≃g G} (hh : h x = x) (y : V) :
    G.dist x (h y) ≤ G.dist x y := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
  have h1 := SimpleGraph.dist_le (w.map h.toHom)
  rw [SimpleGraph.Walk.length_map, hw] at h1
  rwa [show h.toHom x = x from hh] at h1

lemma isCompact_stab {d : ℕ} (hc : G.Connected) (hd : DegreeLE G d) (x : V) :
    IsCompact (stab G x : Set (G ≃g G)) := by
  rw [autMap_inducing.isCompact_iff]
  have hB : IsCompact (Set.pi univ fun y : V ↦ {z | G.dist x z ≤ G.dist x y}) :=
    isCompact_univ_pi fun y ↦ (ball_finite_and_card_le hc hd x _).1.isCompact
  refine (hB.prod hB).of_isClosed_subset ?_ ?_
  · have h1 : autMap '' (stab G x : Set (G ≃g G)) = {q : (V → V) × (V → V) | q.1 x = x} ∩
        ((⋂ y, {q | q.1 (q.2 y) = y}) ∩ ((⋂ y, {q | q.2 (q.1 y) = y}) ∩
          ⋂ y, ⋂ z, {q | G.Adj (q.1 y) (q.1 z) ↔ G.Adj y z})) := by
      ext q
      simp only [mem_inter_iff, mem_iInter, mem_image]
      constructor
      · rintro ⟨h, h0, rfl⟩
        exact ⟨h0, h.apply_symm_apply, h.symm_apply_apply, fun _ _ ↦ h.map_rel_iff'⟩
      · rintro ⟨h0, h1, h2, h3⟩
        exact ⟨⟨⟨q.1, q.2, h2, h1⟩, h3 _ _⟩, h0, rfl⟩
    rw [h1]
    have he : Continuous fun p : (V → V) × V ↦ p.1 p.2 :=
      continuous_prod_of_discrete_right.2 continuous_apply
    have c1 : ∀ y, Continuous fun q : (V → V) × (V → V) ↦ q.1 y := fun y ↦
      (continuous_apply y).comp continuous_fst
    have c2 : ∀ y, Continuous fun q : (V → V) × (V → V) ↦ q.2 y := fun y ↦
      (continuous_apply y).comp continuous_snd
    have c3 : ∀ y, Continuous fun q : (V → V) × (V → V) ↦ q.1 (q.2 y) := fun y ↦
      he.comp (continuous_fst.prodMk (c2 y))
    have c4 : ∀ y, Continuous fun q : (V → V) × (V → V) ↦ q.2 (q.1 y) := fun y ↦
      he.comp (continuous_snd.prodMk (c1 y))
    exact ((isClosed_discrete {x}).preimage (c1 x)).inter
      ((isClosed_iInter fun y ↦ (isClosed_discrete {y}).preimage (c3 y)).inter
        ((isClosed_iInter fun y ↦ (isClosed_discrete {y}).preimage (c4 y)).inter
          (isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
            (isClosed_discrete {r : V × V | G.Adj r.1 r.2 ↔ G.Adj y z}).preimage
              ((c1 y).prodMk (c1 z)))))
  · rintro _ ⟨h, h0, rfl⟩
    exact ⟨fun y _ ↦ dist_le_of_stab hc h0 y,
      fun y _ ↦ dist_le_of_stab hc (inv_mem (show h ∈ stab G x from h0)) y⟩

/-- The action of automorphisms on sets of edges is jointly measurable. -/
lemma measurable_act [Countable V] [MeasurableSpace (G ≃g G)] [BorelSpace (G ≃g G)] :
    Measurable fun p : (G ≃g G) × Set G.edgeSet ↦ pull p.1.symm p.2 := by
  refine measurable_set_iff.2 fun e ↦ measurableSet_setOfPred.1 ?_
  have : {p : (G ≃g G) × Set G.edgeSet | e ∈ pull p.1.symm p.2} =
      ⋃ f : G.edgeSet, {h : G ≃g G | h.symm.mapEdgeSet e = f} ×ˢ {A : Set G.edgeSet | f ∈ A} := by
    ext p
    simp only [mem_iUnion]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨f, h1, h2⟩ ↦ by
      change p.1.symm.mapEdgeSet e ∈ p.2
      rw [show p.1.symm.mapEdgeSet e = f from h1]; exact h2⟩
  rw [this]
  refine .iUnion fun f ↦ .prod ?_ (measurableSet_setOfPred.2 (measurable_set_mem f))
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
  have h1 : {h : G ≃g G | h.symm.mapEdgeSet ⟨s(a, b), he⟩ = f} =
      (fun h : G ≃g G ↦ (h.symm a, h.symm b)) ⁻¹' {r : V × V | s(r.1, r.2) = f.1} := by
    ext h; exact Subtype.ext_iff
  rw [h1]
  exact ((isOpen_discrete _).preimage
    ((continuous_aut_symm a).prodMk (continuous_aut_symm b))).measurableSet

end Topology

lemma pull_pull {V : Type*} {G : SimpleGraph V} (s t : G ≃g G) (A : Set G.edgeSet) :
    pull t (pull s A) = pull (s * t) A := by
  ext ⟨e, he⟩
  have : s.mapEdgeSet (t.mapEdgeSet ⟨e, he⟩) = (s * t).mapEdgeSet ⟨e, he⟩ :=
    Subtype.ext (Sym2.map_map (f := t) (g := s) e)
  change s.mapEdgeSet (t.mapEdgeSet ⟨e, he⟩) ∈ A ↔ (s * t).mapEdgeSet ⟨e, he⟩ ∈ A
  rw [this]

/-- The translations as a homomorphism. -/
def cayHom {Γ : Type*} [Group Γ] (S : Set Γ) :
    Γ →* (SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S) where
  toFun := cayTr S
  map_one' := RelIso.ext one_mul
  map_mul' a b := RelIso.ext (mul_assoc a b)

lemma degreeLE_mulCayley {Γ : Type*} [Group Γ] {S : Set Γ} (hS : S.Finite) :
    ∃ d, DegreeLE (SimpleGraph.mulCayley S) d := by
  have hF : (S ∪ S⁻¹).Finite := hS.union hS.inv
  have h : ∀ v, (SimpleGraph.mulCayley S).neighborSet v ⊆ (v * ·) '' (S ∪ S⁻¹) := by
    intro v w hw
    obtain ⟨-, g, hg, rfl | rfl⟩ := (SimpleGraph.mulCayley_adj' _ _ _).1 hw
    · exact ⟨g, Or.inl hg, rfl⟩
    · exact ⟨g⁻¹, Or.inr (Set.inv_mem_inv.2 hg), mul_inv_cancel_right _ _⟩
  exact ⟨_, fun v ↦ ⟨(hF.image _).subset (h v), (ncard_le_ncard (h v) (hF.image _)).trans
    (ncard_image_le hF)⟩⟩

/-- Invariance under all automorphisms implies invariance under the group. -/
lemma HasAutInvariantSpanningTree.hasInvariantSpanningTree {Γ : Type*} [Group Γ] {S : Set Γ}
    (h : HasAutInvariantSpanningTree (SimpleGraph.mulCayley S)) : HasInvariantSpanningTree S := by
  obtain ⟨ν, h1, h2, h3⟩ := h
  exact ⟨ν, h1, h2, fun _ ↦ h3 _⟩

/-- **The last paragraph of Section 2.** A connected Cayley graph for a finite set has a random
spanning tree whose law is invariant under the group if and only if it has one whose law is invariant
under all automorphisms. -/
theorem hasAutInvariantSpanningTree_iff {Γ : Type*} [Group Γ] {S : Set Γ} (hS : S.Finite)
    (hc : (SimpleGraph.mulCayley S).Connected) :
    HasAutInvariantSpanningTree (SimpleGraph.mulCayley S) ↔ HasInvariantSpanningTree S := by
  refine ⟨fun h ↦ h.hasInvariantSpanningTree, fun ⟨ν, _, h2, h3⟩ ↦ ?_⟩
  obtain ⟨d, hd⟩ := degreeLE_mulCayley hS
  have : Countable Γ :=
    WiredMinimalSpanningForestEnds.countable_of_connected hc hd.locallyFinite
  let H := SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let _ : TopologicalSpace H := autTop
  have : IsTopologicalGroup H := isTopologicalGroup_aut
  have : SecondCountableTopology H := secondCountable_aut
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let K := stab (SimpleGraph.mulCayley S) 1
  obtain ⟨m, hm, hF⟩ := exists_average K (isCompact_stab hc hd 1) (isOpen_stab 1) (cayHom S)
    fun h ↦ ⟨h.symm 1, by
      change h (h.symm 1 * 1) = 1
      rw [mul_one]; exact h.apply_symm_apply 1, fun γ hγ ↦ by
      have h1 : h (γ * 1) = 1 := hγ
      rw [mul_one] at h1
      exact ((RelIso.symm_apply_eq h).2 h1.symm).symm⟩
  have hp : IsProbabilityMeasure (m.restrict K) := ⟨by rw [Measure.restrict_apply_univ, hm]⟩
  let T : H × Set (SimpleGraph.mulCayley S).edgeSet → Set (SimpleGraph.mulCayley S).edgeSet :=
    fun p ↦ pull p.1.symm p.2
  have mT : Measurable T := measurable_act
  let F : Set (Set (SimpleGraph.mulCayley S).edgeSet) → H → ENNReal :=
    fun E h ↦ ν ((fun A ↦ pull h.symm A) ⁻¹' E)
  have mF : ∀ {E}, MeasurableSet E → Measurable (F E) := fun hE ↦
    measurable_measure_prodMk_left (mT hE)
  have hT : ∀ {E}, MeasurableSet E → (((m.restrict K).prod ν).map T) E = ∫⁻ h in K, F E h ∂m :=
    fun hE ↦ by rw [Measure.map_apply mT hE, Measure.prod_apply (mT hE)]; rfl
  refine ⟨((m.restrict K).prod ν).map T,
    (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 inferInstance, ?_, fun t ↦ ?_⟩
  · have mE : MeasurableSet {A : Set (SimpleGraph.mulCayley S).edgeSet |
        (sub (SimpleGraph.mulCayley S) A).IsTree}ᶜ := measurableSet_isTree.compl
    refine (hT mE).trans ?_
    have h0 : ∀ h, F {A | (sub (SimpleGraph.mulCayley S) A).IsTree}ᶜ h = 0 := fun h ↦ by
      refine (congrArg ν (Set.ext fun A ↦ not_congr ?_)).trans h2
      let e : sub (SimpleGraph.mulCayley S) (pull h.symm A) ≃g sub (SimpleGraph.mulCayley S) A :=
        ⟨h.symm.toEquiv, fun {a b} ↦ (sub_pull h.symm A a b).symm⟩
      exact e.isTree_iff
    simp only [h0]; exact lintegral_zero
  · refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply (measurable_pull t) hE, hT (measurable_pull t hE), hT hE]
    have h1 : ∀ h, F (pull t ⁻¹' E) h = F E (t⁻¹ * h) := fun h ↦ by
      refine congrArg ν (Set.ext fun A ↦ ?_)
      change pull t (pull h.symm A) ∈ E ↔ pull (t⁻¹ * h).symm A ∈ E
      rw [pull_pull]; rfl
    simp only [h1]
    refine hF (F E) (mF hE) (fun h γ ↦ ?_) t⁻¹
    have h4 : (fun A ↦ pull (h * cayHom S γ).symm A) ⁻¹' E =
        pull (cayTr S γ⁻¹) ⁻¹' ((fun A ↦ pull h.symm A) ⁻¹' E) := by
      ext A
      change pull (h * cayHom S γ).symm A ∈ E ↔ pull h.symm (pull (cayTr S γ⁻¹) A) ∈ E
      rw [pull_pull]
      have : (h * cayHom S γ).symm = cayTr S γ⁻¹ * h.symm := by
        change (h * cayHom S γ)⁻¹ = cayHom S γ⁻¹ * h⁻¹
        rw [mul_inv_rev, map_inv]
      rw [this]
    change ν _ = ν _
    rw [h4, ← Measure.map_apply (measurable_pull _) (measurable_pull h.symm hE), h3]

end UniquenessThresholdSpanningTrees
