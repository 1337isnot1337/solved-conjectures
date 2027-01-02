import Conjectures.ChromaticTuranSecondLayer.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Forests of missing pairs and the adjacency rule

The vertices of a forest `T` index the parts and its edges are the exceptional vertices. A regular
vertex has a root in the forest and a set of missed edges. The rule joins two regular vertices
exactly when one of them misses an edge of the path between the two roots, that is, when deleting
all edges missed by either disconnects the roots.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P : Type*}

/-- The roots `i` and `j` are joined in `T` by a path using no edge of `S`. -/
def Avoid (T : SimpleGraph P) (S : Finset (Sym2 P)) (i j : P) : Prop :=
  (T.deleteEdges (S : Set (Sym2 P))).Reachable i j

section Avoid

variable {T : SimpleGraph P} {S S' : Finset (Sym2 P)} {i j l : P}

@[refl] lemma Avoid.refl (i : P) : Avoid T S i i := SimpleGraph.Reachable.refl i

lemma Avoid.symm (h : Avoid T S i j) : Avoid T S j i := SimpleGraph.Reachable.symm h

lemma Avoid.trans (h : Avoid T S i j) (h' : Avoid T S j l) : Avoid T S i l :=
  SimpleGraph.Reachable.trans h h'

lemma Avoid.mono (hS : S ⊆ S') (h : Avoid T S' i j) : Avoid T S i j :=
  SimpleGraph.Reachable.mono (SimpleGraph.deleteEdges_anti (by exact_mod_cast hS)) h

lemma Avoid.reachable (h : Avoid T S i j) : T.Reachable i j :=
  SimpleGraph.Reachable.mono (SimpleGraph.deleteEdges_le _) h

lemma Avoid.of_adj (h : T.Adj i j) (hS : s(i, j) ∉ S) : Avoid T S i j :=
  SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨h, by exact_mod_cast hS⟩)

lemma avoid_empty : Avoid T ∅ i j ↔ T.Reachable i j := by simp [Avoid]

/-- In a forest the path between two roots decides which edge sets separate them. -/
lemma avoid_iff (hT : T.IsAcyclic) {p : T.Walk i j} (hp : p.IsPath) :
    Avoid T S i j ↔ ∀ e ∈ p.edges, e ∉ S := by
  constructor
  · rintro h
    obtain ⟨q, hq⟩ := h.exists_isPath
    have h1 : (q.mapLe (SimpleGraph.deleteEdges_le _)).IsPath := hq.mapLe _
    have h2 := congrArg Subtype.val ((hT.subsingleton_path i j).elim ⟨p, hp⟩ ⟨_, h1⟩)
    simp only at h2
    intro e he hS
    rw [h2, SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have := q.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    exact this.2 (by exact_mod_cast hS)
  · intro h
    exact ⟨p.toDeleteEdges _ fun e he hS => h e he (by exact_mod_cast hS)⟩

lemma avoid_union (hT : T.IsAcyclic) :
    Avoid T (S ∪ S') i j ↔ Avoid T S i j ∧ Avoid T S' i j := by
  refine ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨p, hp⟩ := h1.reachable.exists_isPath
  rw [avoid_iff hT hp] at h1 h2 ⊢
  intro e he h
  rcases mem_union.1 h with h | h
  · exact h1 e he h
  · exact h2 e he h

/-- Two edges at the same vertex cannot both separate it from another vertex. -/
lemma avoid_singleton_or (hT : T.IsAcyclic) {a b : P} (ha : T.Adj i a) (hb : T.Adj i b)
    (hab : a ≠ b) (hij : T.Reachable i j) : Avoid T {s(i, a)} i j ∨ Avoid T {s(i, b)} i j := by
  obtain ⟨p, hp⟩ := hij.exists_isPath
  rw [avoid_iff hT hp, avoid_iff hT hp]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨e, he, he'⟩, e', he1, he1'⟩ := hcon
  rw [mem_singleton] at he' he1'
  subst he' he1'
  exact hab ((hT.eq_snd_of_adj_start hp ha (p.snd_mem_support_of_mem_edges he)).trans
    (hT.eq_snd_of_adj_start hp hb (p.snd_mem_support_of_mem_edges he1)).symm)

/-- Adjacent vertices are separated by an edge set only if it contains the edge. -/
lemma avoid_adj_iff (hT : T.IsAcyclic) (h : T.Adj i j) : Avoid T S i j ↔ s(i, j) ∉ S := by
  rw [avoid_iff hT (p := h.toWalk) (by simpa using h.ne)]
  simp

end Avoid

section Count

variable [Fintype P] {T : SimpleGraph P}

/-- The component of a vertex. -/
noncomputable def comp (T : SimpleGraph P) (i : P) : Finset P := univ.filter fun j => T.Reachable i j

lemma mem_comp {i j : P} : j ∈ comp T i ↔ T.Reachable i j := by simp [comp]

lemma comp_eq {i j : P} (h : T.Reachable i j) : comp T i = comp T j := by
  ext l; rw [mem_comp, mem_comp]; exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma sum_degree_comp (hT : T.IsAcyclic) (i : P) :
    ∑ j ∈ comp T i, T.degree j = 2 * (#(comp T i) - 1) := by
  set c := T.connectedComponentMk i with hc
  have htree := hT.isTree_connectedComponent c
  have h1 := htree.card_edgeFinset
  have h2 := c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hmem : ∀ j, j ∈ comp T i ↔ j ∈ c := fun j => by
    rw [show j ∈ c ↔ T.connectedComponentMk j = c from Iff.rfl, mem_comp, hc,
      SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have h3 : Fintype.card c = #(comp T i) := Fintype.card_of_subtype _ hmem
  have h4 : ∑ j ∈ comp T i, T.degree j = ∑ j : c, c.toSimpleGraph.degree j := by
    rw [sum_subtype (comp T i) hmem]
    refine sum_congr rfl fun j _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine card_bij (fun (a : c) _ => (a : P)) (fun a ha => ?_)
      (fun a _ b _ h => Subtype.ext h) fun b hb => ?_
    · rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact ha
    · rw [SimpleGraph.mem_neighborFinset] at hb
      have : b ∈ c := (hmem b).1 (mem_comp.2 ((mem_comp.1 ((hmem j).2 j.2)).trans hb.reachable))
      refine ⟨⟨b, this⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]; exact hb
  rw [h4]
  convert h2 using 2
  omega

/-- The components of a forest, as sets of roots. -/
noncomputable def comps (T : SimpleGraph P) : Finset (Finset P) := univ.image (comp T)

lemma comp_self (i : P) : i ∈ comp T i := mem_comp.2 (SimpleGraph.Reachable.refl i)

lemma comp_eq_iff {i j : P} : comp T i = comp T j ↔ T.Reachable i j :=
  ⟨fun h => mem_comp.1 (h ▸ comp_self j), comp_eq⟩

lemma sum_comps {M : Type*} [AddCommMonoid M] (f : P → M) :
    ∑ C ∈ comps T, ∑ i ∈ C, f i = ∑ i, f i := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := comps T) (g := comp T)
    fun i _ => mem_image_of_mem _ (mem_univ i)]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hC
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_comp, comp_eq_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma comps_pos {C : Finset P} (hC : C ∈ comps T) : 0 < #C := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hC
  exact card_pos.2 ⟨i, comp_self i⟩

lemma sum_degree_comps (hT : T.IsAcyclic) {C : Finset P} (hC : C ∈ comps T) :
    ∑ j ∈ C, T.degree j = 2 * (#C - 1) := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hC
  exact sum_degree_comp hT i

lemma card_comps (hT : T.IsAcyclic) : #(comps T) + #T.edgeFinset = Fintype.card P := by
  have h1 : ∑ C ∈ comps T, #C = Fintype.card P := by
    have := sum_comps (T := T) fun _ => 1
    simpa using this
  have h2 : ∑ C ∈ comps T, 2 * (#C - 1) = 2 * #T.edgeFinset := by
    rw [← T.sum_degrees_eq_twice_card_edges, ← sum_comps (T := T)]
    exact sum_congr rfl fun C hC => (sum_degree_comps hT hC).symm
  have h3 : ∑ C ∈ comps T, 2 * #C = ∑ C ∈ comps T, 2 * (#C - 1) + 2 * #(comps T) := by
    rw [mul_comm 2 #(comps T), ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun C hC => by have := comps_pos hC; omega
  rw [← mul_sum, h1, h2] at h3
  omega

/-- Roots in different components of a forest, together with its edges, number at most the
number of roots. -/
lemma card_transversal (hT : T.IsAcyclic) (X : Finset P)
    (hX : ∀ i ∈ X, ∀ j ∈ X, T.Reachable i j → i = j) :
    #X + #T.edgeFinset ≤ Fintype.card P := by
  rw [← card_comps hT]
  refine Nat.add_le_add_right ?_ _
  exact card_le_card_of_injOn (comp T) (fun i _ => mem_image_of_mem _ (mem_univ i))
    fun i hi j hj h => hX i hi j hj (comp_eq_iff.1 h)

end Count

section Rule

variable {R : Type*}

/-- The adjacency rule on regular vertices, with roots and missed sets, and the forest edges. -/
def ruleGraph (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) :
    SimpleGraph (R ⊕ T.edgeSet) where
  Adj
    | Sum.inl x, Sum.inl y => ¬ Avoid T (S x ∪ S y) (root x) (root y)
    | Sum.inl x, Sum.inr e => e.1 ∉ S x
    | Sum.inr e, Sum.inl x => e.1 ∉ S x
    | Sum.inr e, Sum.inr e' => e ≠ e'
  symm := ⟨by
    rintro (x | e) (y | e') h
    · intro h'; rw [union_comm] at h'; exact h h'.symm
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (x | e) h
    · exact h (Avoid.refl _)
    · exact h rfl⟩

variable {T : SimpleGraph P} {root : R → P} {S : R → Finset (Sym2 P)}

lemma rule_inl_inl (x y : R) : (ruleGraph T root S).Adj (Sum.inl x) (Sum.inl y) ↔
    ¬ Avoid T (S x ∪ S y) (root x) (root y) := Iff.rfl

lemma rule_inl_inr (x : R) (e : T.edgeSet) :
    (ruleGraph T root S).Adj (Sum.inl x) (Sum.inr e) ↔ e.1 ∉ S x := Iff.rfl

lemma rule_inr_inr (e e' : T.edgeSet) :
    (ruleGraph T root S).Adj (Sum.inr e) (Sum.inr e') ↔ e ≠ e' := Iff.rfl

/-- **The rule forbids a clique with more members than there are roots.** -/
theorem ruleGraph_cliqueFree [Fintype P] (hT : T.IsAcyclic) :
    (ruleGraph T root S).CliqueFree (Fintype.card P + 1) := by
  intro Q hQ
  set A : Finset (Sym2 P) := (Q.toRight).image Subtype.val with hA
  set T' : SimpleGraph P := SimpleGraph.fromEdgeSet (A : Set (Sym2 P)) with hT'
  have hAT : ∀ e ∈ A, e ∈ T.edgeSet := fun e he => by
    obtain ⟨e, -, rfl⟩ := mem_image.1 he; exact e.2
  have hle : T' ≤ T := by
    intro a b h
    rw [hT', SimpleGraph.fromEdgeSet_adj] at h
    exact hAT _ (by exact_mod_cast h.1)
  have hE : T'.edgeFinset = A := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hT', SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨fun h => by exact_mod_cast h.1, fun h => ⟨by exact_mod_cast h,
      SimpleGraph.not_isDiag_of_mem_edgeSet _ (hAT e h)⟩⟩
  have hmiss : ∀ x, Sum.inl x ∈ Q → ∀ e ∈ A, e ∉ S x := by
    intro x hx e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    exact hQ.1 hx (mem_toRight.1 he') (by simp)
  have hinj : ∀ x ∈ Q.toLeft, ∀ y ∈ Q.toLeft, T'.Reachable (root x) (root y) → x = y := by
    intro x hx y hy h
    by_contra hne
    refine hQ.1 (mem_toLeft.1 hx) (mem_toLeft.1 hy) (fun h => hne (Sum.inl_injective h)) ?_
    refine SimpleGraph.Reachable.mono ?_ h
    intro a b hab
    have hab' := hab
    rw [hT', SimpleGraph.fromEdgeSet_adj] at hab
    have hab1 : s(a, b) ∈ A := by exact_mod_cast hab.1
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hle hab', fun h => ?_⟩
    rcases mem_union.1 (show s(a, b) ∈ S x ∪ S y by exact_mod_cast h) with h | h
    · exact hmiss x (mem_toLeft.1 hx) _ hab1 h
    · exact hmiss y (mem_toLeft.1 hy) _ hab1 h
  have h1 := card_transversal (hT.anti hle) (Q.toLeft.image root) fun i hi j hj h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
    rw [hinj x hx y hy h]
  replace h1 : #(Q.toLeft.image root) + #A ≤ Fintype.card P := by
    rw [← hE]; convert h1
  rw [hA, card_image_of_injective _ Subtype.val_injective, card_image_of_injOn
    fun x hx y hy h => hinj x hx y hy (by rw [h])] at h1
  have h2 := hQ.2
  rw [← card_toLeft_add_card_toRight] at h2
  omega

end Rule

end ChromaticTuranSecondLayer
