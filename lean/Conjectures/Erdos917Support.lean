import Conjectures.Erdos917Edges

/-! # Every proper subgraph of the unpadded graph is colorable -/

noncomputable section
namespace Erdos917
open SimpleGraph
open scoped Classical

variable {α : Type} {q t m : ℕ}

/-- Here vertex deletions are allowed as well as edge deletions. -/
def Strong (G : SimpleGraph α) (q : ℕ) : Prop :=
  G.chromaticNumber = (q : ℕ∞) + 1 ∧
    ∀ K : G.Subgraph, K < ⊤ → K.coe.Colorable q

theorem restrict_support {G : SimpleGraph α} [NeZero q] (h : Critical G q) :
    Strong (G.induce G.support) q := by
  let S := G.support
  let H := G.induce S
  have hc := chromaticNumber_eq_iff_colorable_not_colorable.mp h.1
  constructor
  · apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
    refine ⟨hc.1.of_hom (Embedding.induce _).toHom, ?_⟩
    intro hq
    have hq' : H.spanningCoe.Colorable q := hq.map (Function.Embedding.subtype _)
    rw [show H.spanningCoe = G from G.spanningCoe_induce_support] at hq'
    exact hc.2 hq'
  intro K hK
  have hdiff : K.spanningCoe ≠ H := by
    intro he
    apply hK.ne
    have hverts : K.verts = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y,hy⟩ := G.mem_support.mp x.property
      let z : G.support := ⟨y,G.mem_support.mpr ⟨x,hy.symm⟩⟩
      have ha : K.spanningCoe.Adj x z := by
        rw [he]
        exact hy
      exact K.edge_vert ha
    apply Subgraph.verts_spanningCoe_injective
    exact Prod.ext hverts he
  have hlt : K.spanningCoe.spanningCoe < G := by
    refine lt_of_le_of_ne (map_le_of_le_comap K.spanningCoe_le) ?_
    intro he
    have hh := congrArg (fun L : SimpleGraph α => L.induce G.support) he
    exact hdiff (induce_spanningCoe.symm.trans hh)
  have hcol := h.2 _ hlt
  exact (hcol.of_hom (Embedding.spanningCoe K.spanningCoe).toHom).of_hom
    K.coeEmbeddingSpanningCoe.toHom

theorem card_support_edges (G : SimpleGraph α) :
    (G.induce G.support).edgeSet.ncard = G.edgeSet.ncard := by
  have h := congrArg (fun L : SimpleGraph α => L.edgeSet.ncard) G.spanningCoe_induce_support
  change (SimpleGraph.map (Function.Embedding.subtype G.support)
    (G.induce G.support)).edgeSet.ncard = G.edgeSet.ncard at h
  rw [edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.sym2Map _).injective] at h
  exact h

theorem grid_cells_survive [Fintype α] {G : SimpleGraph α} {e : V t m ↪ α}
    (hj : Joined e G) (s : Spares t) : t * m^2 ≤ Nat.card G.support := by
  let f : Cell t m → G.support := fun a =>
    ⟨e (cell a), G.mem_support.mpr ⟨_,hj a (s.get a.1 true,a.2) (s.avoid a.1 true).symm⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    exact cell_injective (e.injective (congrArg Subtype.val h))
  simpa [Cell, sq, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf

def order (t m : ℕ) := t * (m^2+2*m+3)+5

def Realized (q n e : ℕ) : Prop :=
  ∃ (β : Type) (_ : Finite β) (G : SimpleGraph β),
    Strong G q ∧ Nat.card β = n ∧ G.edgeSet.ncard = e

theorem strong_sample (ht : 3 ≤ t) (hm : 0 < m) :
    ∃ n e, Realized (t+3) n e ∧ t*m^2 ≤ n ∧ n ≤ order t m ∧
      t*(t-1)*m^4 ≤ 2*e ∧ 2*e + t*m^4 ≤ order t m ^ 2 := by
  obtain ⟨s⟩ := spares_exists ht
  let f := Function.Embedding.refl (V t m)
  obtain ⟨H,hH,hc,hj⟩ := extract f s ht hm
  refine ⟨Nat.card H.support,H.edgeSet.ncard,⟨_,inferInstance,H.induce H.support,
      restrict_support hc,rfl,card_support_edges H⟩, grid_cells_survive hj s,?_,
      lower_count f hj,?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq vertex_count
  · simpa only [vertex_count, order] using upper_count f hH hm

theorem padded_sample {n : ℕ} (ht : 3 ≤ t) (hm : 0 < m) (hn : order t m ≤ n) :
    ∃ H : SimpleGraph (Fin n), Critical H (t+3) ∧ t*(t-1)*m^4 ≤ 2 * H.edgeSet.ncard := by
  obtain ⟨s⟩ := spares_exists ht
  have hle : Fintype.card (V t m) ≤ Fintype.card (Fin n) := by
    rw [vertex_count, Fintype.card_fin]
    exact hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨H,_,hc,hj⟩ := extract f s ht hm
  exact ⟨H,hc,lower_count f hj⟩

end Erdos917
