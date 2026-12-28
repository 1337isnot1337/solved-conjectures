import Conjectures.KaulReinigerGraphPacking.Basic
import Conjectures.ZakSelfEmbedding.Basic
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Self-embeddings: edge counts, sparse graphs and completion

* `selfPacks_of_degree`: the self-packing case `2Δ² < n` of the Sauer–Spencer theorem, taken from
  the degree-sum packing theorem in the shared package;
* `selfPacks_of_size`: every graph with at most `n - 2` edges embeds in its complement;
* `exists_completion`: edges can be added below a degree cap until a prescribed size is reached or
  the vertices below the cap form a clique.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The number of edges, independently of any decidability instance. -/
noncomputable def esz (F : SimpleGraph V) : ℕ := F.edgeSet.ncard

omit [Fintype V] in
lemma esz_eq (F : SimpleGraph V) [Fintype F.edgeSet] : esz F = F.edgeFinset.card := by
  rw [esz, ← coe_edgeFinset, Set.ncard_coe_finset]

lemma card_del (s : Finset V) : Fintype.card {x // x ∉ s} = Fintype.card V - s.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

lemma degree_del_le (F : SimpleGraph V) (s : Finset V) (x : {x // x ∉ s}) :
    (del F s).degree x ≤ F.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
  rw [mem_coe, mem_neighborFinset] at hy ⊢
  exact hy

/-- Edges meeting `s` disappear when `s` is deleted. -/
lemma edges_del (F : SimpleGraph V) (s : Finset V) (I : Finset (Sym2 V))
    (hI : I ⊆ F.edgeFinset) (hs : ∀ e ∈ I, ∃ x ∈ s, x ∈ e) :
    esz (del F s) + I.card ≤ esz F := by
  rw [esz_eq, esz_eq]
  set J := (del F s).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ with hJ
  have hd : Disjoint J I := by
    rw [Finset.disjoint_left]
    intro e he heI
    obtain ⟨x, hx, hxe⟩ := hs e heI
    obtain ⟨e', _, rfl⟩ := mem_map.mp he
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hxe
    exact y.2 (hy ▸ hx)
  have hsub : J ∪ I ⊆ F.edgeFinset := by
    refine union_subset (fun e he => ?_) hI
    obtain ⟨e', he', rfl⟩ := mem_map.mp he
    induction e' using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at he'
      simpa using he'
  have := card_le_card hsub
  rwa [card_union_of_disjoint hd, hJ, card_map] at this

lemma edges_del_of_mem (F : SimpleGraph V) {s : Finset V} {v : V} (hv : v ∈ s) :
    esz (del F s) + F.degree v ≤ esz F := by
  have := edges_del F s (F.incidenceFinset v) (F.incidenceFinset_subset v) fun e he =>
    ⟨v, hv, (mem_incidenceFinset.mp he).2⟩
  rwa [card_incidenceFinset_eq_degree] at this

/-- Deleting a component `K₂` together with one more vertex. -/
lemma edges_del_edge (F : SimpleGraph V) {p q v : V} (hpq : F.Adj p q) (hvp : v ≠ p)
    (hvq : v ≠ q) :
    esz (del F {p, q, v}) + F.degree v + 1 ≤ esz F := by
  have hn : s(p, q) ∉ F.incidenceFinset v := by
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
    rintro ⟨_, h | h⟩
    · exact hvp h
    · exact hvq h
  have := edges_del F {p, q, v} (insert s(p, q) (F.incidenceFinset v)) (by
      refine insert_subset (by simpa using hpq) (F.incidenceFinset_subset v)) fun e he => by
      rcases mem_insert.mp he with rfl | he
      · exact ⟨p, by simp, by simp⟩
      · exact ⟨v, by simp, (mem_incidenceFinset.mp he).2⟩
  rwa [card_insert_of_notMem hn, card_incidenceFinset_eq_degree, ← add_assoc] at this

/-- The self-packing case of the Sauer–Spencer theorem. -/
lemma selfPacks_of_degree {F : SimpleGraph V} {D : ℕ} (hD : ∀ x, F.degree x ≤ D)
    (hn : 2 * D * D < Fintype.card V) : SelfPacks F := by
  have hm : F.maxDegree ≤ D := F.maxDegree_le_of_forall_degree_le _ hD
  have hs : ∀ k ≤ D, KaulReinigerGraphPacking.topSum F k ≤ D * D := fun k hk =>
    KaulReinigerGraphPacking.topSum_le F fun s hs =>
      (sum_le_card_nsmul s _ D fun x _ => hD x).trans (by
        rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hs.trans hk))
  obtain ⟨f, hf⟩ := KaulReinigerGraphPacking.packs_of_topSum_lt F F rfl D
    (fun s hs => by
      obtain ⟨x, hx⟩ := hs
      exact ⟨x, hx, (KaulReinigerGraphPacking.filter_adj_card_le_degree F s x).trans (hD x)⟩)
    (by
      have h1 := hs _ hm
      have h2 := hs D le_rfl
      have e : 2 * D * D = D * D + D * D := by ring
      omega)
  exact ⟨f, hf⟩

lemma no_adj_of_degree_eq_zero {F : SimpleGraph V} {z : V} (h : F.degree z = 0) (y : V) :
    ¬ F.Adj z y := fun hy => by
  have := (F.degree_pos_iff_exists_adj z).mpr ⟨y, hy⟩
  omega

lemma exists_leaf_nbr {F : SimpleGraph V} {u : V} (h : F.degree u = 1) :
    ∃ w, F.Adj u w ∧ ∀ y, F.Adj u y → y = w := by
  obtain ⟨w, hw⟩ := card_eq_one.mp ((F.card_neighborFinset_eq_degree u).trans h)
  have : ∀ y, F.Adj u y ↔ y = w := fun y => by
    rw [← mem_neighborFinset, hw, mem_singleton]
  exact ⟨w, (this w).mpr rfl, fun y => (this y).mp⟩

/-- **The size theorem.** Every graph with at most `n - 2` edges embeds in its complement. -/
theorem selfPacks_of_size (F : SimpleGraph V) (h : esz F + 2 ≤ Fintype.card V) :
    SelfPacks F := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  subst hn
  by_cases h0 : esz F = 0
  · refine selfPacks_of_no_edges fun x y hxy => ?_
    have : s(x, y) ∈ F.edgeFinset := by simpa using hxy
    rw [esz_eq] at h0
    rw [card_eq_zero.mp h0] at this
    exact absurd this (notMem_empty _)
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := F.exists_maximal_degree_vertex
  by_cases hD : F.maxDegree ≤ 1
  · exact selfPacks_of_degree (D := 1) (fun x => (F.degree_le_maxDegree x).trans hD) (by omega)
  by_cases hz : ∃ z, F.degree z = 0
  · obtain ⟨z, hz⟩ := hz
    have hvz : v ≠ z := by rintro rfl; omega
    have h1 := edges_del_of_mem F (s := {v, z}) (v := v) (by simp)
    have h2 := card_del ({v, z} : Finset V)
    rw [card_pair hvz] at h2
    exact selfPacks_of_isolated (no_adj_of_degree_eq_zero hz)
      (packOff_of_del
      (ih _ (by rw [h2]; omega) (del F {v, z}) (by rw [h2]; omega) rfl))
  push Not at hz
  have hsum := F.sum_degrees_eq_twice_card_edges
  rw [← esz_eq] at hsum
  have hleaf : ∃ u, F.degree u = 1 := by
    by_contra hc
    push Not at hc
    have : ∑ x : V, 2 ≤ ∑ x, F.degree x := sum_le_sum fun x _ => by
      have := hz x; have := hc x; omega
    rw [sum_const, card_univ, smul_eq_mul] at this
    omega
  by_cases hgood : ∃ u w, F.degree u = 1 ∧ F.Adj u w ∧ 2 * F.degree w ≠ Fintype.card V
  · obtain ⟨u, w, hu, huw, hw⟩ := hgood
    obtain ⟨w', _, hall⟩ := exists_leaf_nbr hu
    have hall' : ∀ y, F.Adj u y → y = w := fun y hy => (hall y hy).trans (hall w huw).symm
    have h1 := edges_del_of_mem F (s := {u}) (v := u) (by simp)
    have h2 := card_del ({u} : Finset V)
    rw [card_singleton] at h2
    exact selfPacks_of_leaf huw hall' hw (packOff_of_del
      (ih _ (by rw [h2]; omega) (del F {u}) (by rw [h2]; omega) rfl))
  push Not at hgood
  obtain ⟨u, hu⟩ := hleaf
  obtain ⟨w, huw, _⟩ := exists_leaf_nbr hu
  have hw := hgood u w hu huw
  have hbound : ∀ x, 2 ≤ F.degree x + (if F.Adj w x then 1 else 0) := by
    intro x
    have h1 := hz x
    by_cases hx : F.degree x = 1
    · obtain ⟨w', hxw, _⟩ := exists_leaf_nbr hx
      have hw' := hgood x w' hx hxw
      by_cases e : w' = w
      · subst e; rw [ite_eq_left hxw.symm]; omega
      · exfalso
        have h2 : ∑ y ∈ (univ.erase w).erase w', 1 ≤ ∑ y ∈ (univ.erase w).erase w', F.degree y :=
          sum_le_sum fun y _ => Nat.one_le_iff_ne_zero.mpr (hz y)
        have m1 : w' ∈ (univ : Finset V).erase w := by simp [e]
        have h3 := add_sum_erase _ (fun x => F.degree x) m1
        have h4 := add_sum_erase univ (fun x => F.degree x) (mem_univ w)
        rw [sum_const, card_erase_of_mem m1, card_erase_of_mem (mem_univ _), card_univ,
          smul_eq_mul] at h2
        omega
    · omega
  have h6 : ∑ x, (if F.Adj w x then 1 else 0) = F.degree w := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  have h8 : ∑ x ∈ univ.erase w, 2 ≤
      ∑ x ∈ univ.erase w, (F.degree x + (if F.Adj w x then 1 else 0)) :=
    sum_le_sum fun x _ => hbound x
  have h9 := add_sum_erase univ (fun x => F.degree x + (if F.Adj w x then 1 else 0)) (mem_univ w)
  have h10 := sum_add_distrib (s := (univ : Finset V)) (f := fun x => F.degree x)
    (g := fun x => if F.Adj w x then 1 else 0)
  rw [h6] at h10
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul] at h8
  simp only [F.irrefl, ite_false] at h9
  omega

/-! ## Completion below a degree cap -/

lemma degree_sup_edge_le (F : SimpleGraph V) (x y z : V) :
    (F ⊔ edge x y).degree z ≤ F.degree z + (if z = x ∨ z = y then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hz : z = x ∨ z = y
  · rw [ite_eq_left hz]
    have : (F ⊔ edge x y).neighborFinset z ⊆
        insert (if z = x then y else x) (F.neighborFinset z) := by
      intro a ha
      rw [mem_neighborFinset, sup_adj, edge_adj] at ha
      rw [mem_insert, mem_neighborFinset]
      rcases ha with ha | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact Or.inr ha
      · left; simp
      · left
        split_ifs with e
        · exact e.symm
        · rfl
    exact (card_le_card this).trans (card_insert_le _ _)
  · rw [ite_eq_right hz, add_zero]
    refine card_le_card fun a ha => ?_
    rw [mem_neighborFinset, sup_adj, edge_adj] at ha
    rw [mem_neighborFinset]
    rcases ha with ha | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · exact ha
    · exact absurd (Or.inl h1) hz
    · exact absurd (Or.inr h1) hz

/-- Edges can be added below the degree cap `D` until there are `t` edges or the vertices of
degree below `D` form a clique. -/
lemma exists_maximal (F : SimpleGraph V) {D t : ℕ} (hD : ∀ x, F.degree x ≤ D)
    (ht : esz F ≤ t) :
    ∃ F' : SimpleGraph V, F ≤ F' ∧ (∀ x, F'.degree x ≤ D) ∧ esz F' ≤ t ∧
      (esz F' = t ∨
        ∀ x y, x ≠ y → F'.degree x < D → F'.degree y < D → F'.Adj x y) := by
  induction hk : t - esz F using Nat.strong_induction_on generalizing F with
  | _ k ih =>
  by_cases hc : esz F = t ∨
      ∀ x y, x ≠ y → F.degree x < D → F.degree y < D → F.Adj x y
  · exact ⟨F, le_rfl, hD, ht, hc⟩
  push Not at hc
  obtain ⟨hne, x, y, hxy, hx, hy, hadj⟩ := hc
  have hcard : esz (F ⊔ edge x y) = esz F + 1 := by
    rw [esz_eq, esz_eq]
    convert F.card_edgeFinset_sup_edge hadj hxy
  obtain ⟨F', h1, h2⟩ := ih _ (by rw [hcard]; omega) (F ⊔ edge x y) (fun z => by
      have := degree_sup_edge_le F x y z
      convert this.trans ?_
      split_ifs with hz
      · rcases hz with rfl | rfl <;> omega
      · exact hD z) (by rw [hcard]; omega) rfl
  exact ⟨F', le_sup_left.trans h1, h2⟩

/-- Completion to exactly `t` edges. -/
lemma exists_completion (F : SimpleGraph V) {D t : ℕ} (hD : ∀ x, F.degree x ≤ D)
    (ht : esz F ≤ t) (hn : (D + 1) ^ 2 + 8 * t < 4 * (Fintype.card V * D) + 8) :
    ∃ F' : SimpleGraph V, F ≤ F' ∧ (∀ x, F'.degree x ≤ D) ∧ esz F' = t := by
  obtain ⟨F', h1, h2, h3, h4⟩ := exists_maximal F hD ht
  by_cases h5 : esz F' = t
  · exact ⟨F', h1, h2, h5⟩
  exfalso
  have hcl := h4.resolve_left h5
  set Q := univ.filter (fun x => F'.degree x < D) with hQ
  have hq : ∀ x ∈ Q, D - F'.degree x + Q.card ≤ D + 1 := by
    intro x hx
    have h6 : Q.erase x ⊆ F'.neighborFinset x := by
      intro y hy
      rw [mem_erase] at hy
      rw [mem_neighborFinset]
      exact hcl x y hy.1.symm (mem_filter.mp hx).2 (mem_filter.mp hy.2).2
    have h7 := card_le_card h6
    rw [card_erase_of_mem hx, card_neighborFinset_eq_degree] at h7
    have h8 := (mem_filter.mp hx).2
    have : 0 < Q.card := card_pos.mpr ⟨x, hx⟩
    omega
  have h6 : ∑ x, (D - F'.degree x) = ∑ x ∈ Q, (D - F'.degree x) := by
    rw [hQ, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · omega
  have h7 : ∑ x, (D - F'.degree x) + ∑ x, F'.degree x = Fintype.card V * D := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (h2 x)
  rw [F'.sum_degrees_eq_twice_card_edges, ← esz_eq] at h7
  have h8 : 4 * ∑ x ∈ Q, (D - F'.degree x) ≤ (D + 1) ^ 2 := by
    rcases Q.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; simp
    have h9 : ∑ x ∈ Q, (D - F'.degree x) ≤ Q.card * (D + 1 - Q.card) := by
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have := hq x hx
      omega
    have h10 : Q.card ≤ D + 1 := by have := hq x hx; omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h10
    rw [hc, Nat.add_sub_cancel_left] at h9
    rw [hc]
    nlinarith [Nat.mul_le_mul_left 4 h9, sq_nonneg ((Q.card : ℤ) - c),
      two_mul_le_add_sq Q.card c]
  omega

end ZakSelfEmbedding
