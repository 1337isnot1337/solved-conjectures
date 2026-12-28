import Conjectures.ListColourUniversal.Gadgets
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The number of edges of 2-choosable graphs

In a connected 2-choosable graph the number of edges of a finite subgraph exceeds the number of its
vertices by at most a constant, which may depend on the graph. This replaces the classification of
the 2-choosable graphs in the written proof.
-/

namespace ListColourUniversal

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Ordered pairs of adjacent vertices, the first in `S` and the second in `T`. -/
noncomputable def adjPairs (G : SimpleGraph V) (S T : Finset V) : Finset (V × V) := by
  classical
  exact (S ×ˢ T).filter fun q => G.Adj q.1 q.2

lemma mem_adjPairs {S T : Finset V} {q : V × V} :
    q ∈ adjPairs G S T ↔ q.1 ∈ S ∧ q.2 ∈ T ∧ G.Adj q.1 q.2 := by
  simp [adjPairs, and_assoc]

/-- A finite forest has at most as many edges as vertices minus components. Every edge is counted
twice. -/
lemma forest_bound {α : Type*} [Fintype α] {K : SimpleGraph α} [Fintype K.ConnectedComponent]
    [DecidableRel K.Adj] (hK : K.IsAcyclic) :
    #{q : α × α | K.Adj q.1 q.2} + 2 * Fintype.card K.ConnectedComponent ≤
      2 * Fintype.card α := by
  classical
  let root : α → α := fun v => (K.connectedComponentMk v).out
  have hroot : ∀ v, K.Reachable (root v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (K.connectedComponentMk v))
  have hadj : ∀ {u v}, K.Adj u v → root u = root v := fun {u v} h => by
    simp only [root, SimpleGraph.ConnectedComponent.sound h.reachable]
  let down : Finset (α × α) := univ.filter fun q =>
    K.Adj q.1 q.2 ∧ K.dist (root q.1) q.1 = K.dist (root q.1) q.2 + 1
  have hdown : #down + Fintype.card K.ConnectedComponent ≤ Fintype.card α := by
    have hinj : Set.InjOn Prod.fst (down : Set (α × α)) := by
      rintro ⟨u, v⟩ h ⟨u', v'⟩ h' (rfl : u = u')
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 h)
      obtain ⟨-, h1', h2'⟩ := mem_filter.1 (mem_coe.1 h')
      simp only at h1 h2 h1' h2'
      have key : ∀ x, K.Adj u x → K.dist (root u) u = K.dist (root u) x + 1 →
          ∃ p : K.Walk (root u) u, p.IsPath ∧ p.penultimate = x := by
        intro x hx hd
        obtain ⟨p, -, hp⟩ := ((hroot u).trans hx.reachable).exists_path_of_dist
        refine ⟨p.concat hx.symm, SimpleGraph.Walk.isPath_of_length_eq_dist _ ?_, by simp⟩
        rw [SimpleGraph.Walk.length_concat, hp, hd]
      obtain ⟨p, hp, hpv⟩ := key v h1 h2
      obtain ⟨p', hp', hpv'⟩ := key v' h1' h2'
      have := congrArg Subtype.val ((hK.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨p', hp'⟩)
      simp only at this
      subst this
      rw [← hpv, ← hpv']
    have h1 : #(down.image Prod.fst) = #down := card_image_of_injOn hinj
    have h2 : #((univ : Finset K.ConnectedComponent).image fun c => c.out) =
        Fintype.card K.ConnectedComponent := by
      refine (card_image_of_injective _ fun a b h => ?_).trans card_univ
      exact (Quot.out_eq a).symm.trans ((congrArg _ h).trans (Quot.out_eq b))
    rw [← h1, ← h2, ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro u hu hu'
      obtain ⟨⟨u', v⟩, hq, rfl⟩ := mem_image.1 hu
      obtain ⟨-, -, hd⟩ := mem_filter.1 hq
      obtain ⟨c, -, hc⟩ := mem_image.1 hu'
      simp only at hc hd
      have : root u' = u' := by
        have h3 : K.connectedComponentMk u' = c := by rw [← hc]; exact Quot.out_eq c
        simp only [root, h3]
        exact hc
      rw [this, SimpleGraph.dist_self] at hd
      omega
  have hsub : (univ.filter fun q : α × α => K.Adj q.1 q.2) ⊆ down ∪ down.image Prod.swap := by
    rintro ⟨u, v⟩ h
    have h : K.Adj u v := (mem_filter.1 h).2
    rcases hK.dist_eq_dist_add_one_of_adj_of_reachable (root u) h (hroot u) with h1 | h1
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, h1⟩)
    · refine mem_union_right _ (mem_image.2 ⟨(v, u), mem_filter.2 ⟨mem_univ _, h.symm, ?_⟩, rfl⟩)
      simpa only [← hadj h] using h1
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : #(down.image Prod.swap) ≤ #down := card_image_le
  omega

/-- A path inside a component of an induced subgraph. -/
lemma exists_path_in {F : Finset V} {s t : F}
    (h : (G.induce (F : Set V)).Reachable s t) :
    ∃ w : G.Walk s t, w.IsPath ∧ ∀ x ∈ w.support, ∃ hx : x ∈ F,
      (G.induce (F : Set V)).connectedComponentMk ⟨x, hx⟩ =
        (G.induce (F : Set V)).connectedComponentMk s := by
  classical
  obtain ⟨p, hp⟩ := h.exists_isPath
  let φ := (SimpleGraph.Embedding.induce (G := G) (F : Set V)).toHom
  refine ⟨p.map φ, hp.map Subtype.val_injective, fun x hx => ?_⟩
  have hx : x ∈ p.support.map φ := SimpleGraph.Walk.support_map φ p ▸ hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y.2, SimpleGraph.ConnectedComponent.sound (p.takeUntil y hy).reachable.symm⟩

/-- A finite set that meets all cycles, such that no component of the rest has two neighbours of
the same vertex of the set. -/
lemma exists_core (hG : Choosable G 2) (hconn : G.Connected) :
    ∃ C : Finset V, (∀ (q₀ : V) (c : G.Walk q₀ q₀), c.IsCycle → ∃ x ∈ c.support, x ∈ C) ∧
      ∀ p ∈ C, ∀ (u v : V) (w : G.Walk u v), w.IsPath → G.Adj p u → G.Adj p v →
        (∀ x ∈ w.support, x ∉ C) → u = v := by
  classical
  by_cases hac : G.IsAcyclic
  · exact ⟨∅, fun q₀ c hc => absurd hc (hac c), by simp⟩
  · simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hac
    obtain ⟨p₀, c, hc⟩ := hac
    refine ⟨c.support.toFinset, fun q₀ c' hc' => ?_, fun p hp u v w hw hu hv hwc => ?_⟩
    · by_contra! h
      exact cycles_meet hG hconn c hc c' hc' fun x hx hx' =>
        h x hx' (List.mem_toFinset.2 hx)
    · by_contra huv
      rw [List.mem_toFinset] at hp
      obtain ⟨u', v', w', hw', huv', hu', hv', hpw', hwc'⟩ := exists_loop c hc hp
      exact not_choosable_of_two_loops w w' hw hw' huv huv' hu hv hu' hv'
        (fun h => hwc p h (List.mem_toFinset.2 hp)) hpw'
        (fun x hx hx' => hwc x hx (List.mem_toFinset.2 (hwc' x hx'))) hG

/-- The number of edges in a finite set `S` of vertices of a connected 2-choosable graph is at most
`|S|` plus a constant that depends on the graph. Every edge is counted twice. -/
theorem exists_excess_bound (hG : Choosable G 2) (hconn : G.Connected) :
    ∃ K, ∀ S : Finset V, #(adjPairs G S S) ≤ 2 * #S + K := by
  classical
  obtain ⟨C, hcyc, hloop⟩ := exists_core hG hconn
  refine ⟨7 * #C ^ 2, fun S => ?_⟩
  set X := S ∩ C
  set F := S \ C
  set K := G.induce (F : Set V)
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  have hFC : ∀ x ∈ F, x ∉ C := fun x hx => (mem_sdiff.1 hx).2
  have hac : K.IsAcyclic := by
    intro v c hc
    let φ := (SimpleGraph.Embedding.induce (G := G) (F : Set V)).toHom
    obtain ⟨x, hx, hxC⟩ := hcyc _ (c.map φ) (hc.map Subtype.val_injective)
    have hx : x ∈ c.support.map φ := SimpleGraph.Walk.support_map φ c ▸ hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hFC _ y.2 hxC
  have hF : #(adjPairs G F F) + 2 * Fintype.card K.ConnectedComponent ≤ 2 * #F := by
    have h := forest_bound hac
    have hc : Fintype.card (F : Set V) = #F := by simp
    rw [hc] at h
    refine le_trans (Nat.add_le_add_right ?_ _) h
    refine card_le_card_of_surjOn (fun q : F × F => (q.1.1, q.2.1)) ?_
    rintro ⟨u, v⟩ hq
    obtain ⟨hu, hv, huv⟩ := mem_adjPairs.1 (mem_coe.1 hq)
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), by simpa [K] using huv, rfl⟩
  let att : V → K.ConnectedComponent → Prop := fun p c =>
    ∃ t : F, K.connectedComponentMk t = c ∧ G.Adj p t
  have hfour : ∀ p q, p ∈ C → q ∈ C → p ≠ q → #{c | att p c ∧ att q c} ≤ 3 := by
    intro p q hp hq hpq
    by_contra! hcon
    have hcard : Fintype.card (Fin 2 × Fin 2) ≤
        Fintype.card {c // c ∈ ({c | att p c ∧ att q c} : Finset K.ConnectedComponent)} := by
      rw [Fintype.card_coe]; exact hcon
    obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hφ := fun i => (mem_filter.1 (φ i).2).2
    choose s hs hps using fun i => (hφ i).1
    choose t ht hqt using fun i => (hφ i).2
    choose w hw hwF using fun i => exists_path_in
      (SimpleGraph.ConnectedComponent.exact ((hs i).trans (ht i).symm))
    refine not_choosable_of_four_paths hpq (fun i => s i) (fun i => t i) w hw hps hqt
      (fun i h => hFC _ (hwF i p h).choose hp) (fun i h => hFC _ (hwF i q h).choose hq)
      (fun i j x hi hj => ?_) hG
    obtain ⟨_, h1⟩ := hwF i x hi
    obtain ⟨_, h2⟩ := hwF j x hj
    exact φ.injective (Subtype.ext ((hs i).symm.trans (h1.symm.trans (h2.trans (hs j)))))
  have hcross : #(adjPairs G X F) ≤ Fintype.card K.ConnectedComponent + 3 * #C ^ 2 := by
    have h1 : #(adjPairs G X F) ≤ ∑ c : K.ConnectedComponent, #(C.filter fun p => att p c) := by
      rw [← card_sigma]
      refine card_le_card_of_forall_subsingleton
        (fun q s => s.2 = q.1 ∧ ∃ h : q.2 ∈ F, K.connectedComponentMk ⟨q.2, h⟩ = s.1)
        (fun q hq => ?_) fun s _ q hq q' hq' => ?_
      · obtain ⟨hp, ht, hadj⟩ := mem_adjPairs.1 hq
        exact ⟨⟨K.connectedComponentMk ⟨q.2, ht⟩, q.1⟩, mem_sigma.2 ⟨mem_univ _,
          mem_filter.2 ⟨(mem_inter.1 hp).2, ⟨q.2, ht⟩, rfl, hadj⟩⟩, rfl, ht, rfl⟩
      · obtain ⟨hq, h1, h2, h3⟩ := hq
        obtain ⟨hq', h1', h2', h3'⟩ := hq'
        obtain ⟨hp, -, hadj⟩ := mem_adjPairs.1 hq
        obtain ⟨-, -, hadj'⟩ := mem_adjPairs.1 hq'
        obtain ⟨w, hw, hwF⟩ := exists_path_in
          (SimpleGraph.ConnectedComponent.exact (h3.trans h3'.symm))
        refine Prod.ext (h1.symm.trans h1') (hloop q.1 (mem_inter.1 hp).2 _ _ w hw hadj ?_
          fun x hx => hFC x (hwF x hx).choose)
        rw [← h1, h1']
        exact hadj'
    have h2 : ∀ c, #(C.filter fun p => att p c) ≤
        1 + ∑ q ∈ C.offDiag, if att q.1 c ∧ att q.2 c then 1 else 0 := by
      intro c
      rw [← card_filter]
      have : (C.filter fun p => att p c).offDiag ⊆
          C.offDiag.filter fun q => att q.1 c ∧ att q.2 c := by
        intro q hq
        simp only [mem_offDiag, mem_filter] at hq ⊢
        tauto
      have h := card_le_card this
      rw [offDiag_card] at h
      rcases Nat.lt_or_ge (#(C.filter fun p => att p c)) 2 with h3 | h3
      · omega
      · have : 2 * #(C.filter fun p => att p c) ≤
            #(C.filter fun p => att p c) * #(C.filter fun p => att p c) :=
          Nat.mul_le_mul_right _ h3
        omega
    calc _ ≤ _ := h1
      _ ≤ ∑ c : K.ConnectedComponent,
          (1 + ∑ q ∈ C.offDiag, if att q.1 c ∧ att q.2 c then 1 else 0) :=
        sum_le_sum fun c _ => h2 c
      _ = Fintype.card K.ConnectedComponent +
          ∑ q ∈ C.offDiag, #{c | att q.1 c ∧ att q.2 c} := by
        rw [sum_add_distrib, sum_comm]
        simp_rw [card_filter]
        simp
      _ ≤ Fintype.card K.ConnectedComponent + #C.offDiag * 3 := by
        refine Nat.add_le_add_left (sum_le_card_nsmul _ _ 3 fun q hq => ?_) _
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
        exact hfour _ _ h1 h2 h3
      _ ≤ _ := by
        have : #C.offDiag ≤ #C ^ 2 := by rw [offDiag_card, sq]; omega
        omega
  have hXX : #(adjPairs G X X) ≤ #C ^ 2 := by
    calc _ ≤ #(C ×ˢ C) := card_le_card fun q hq => by
          obtain ⟨h1, h2, -⟩ := mem_adjPairs.1 hq
          exact mem_product.2 ⟨(mem_inter.1 h1).2, (mem_inter.1 h2).2⟩
      _ = _ := by rw [card_product, sq]
  have hsub : adjPairs G S S ⊆ (adjPairs G X X ∪ adjPairs G F F) ∪
      (adjPairs G X F ∪ (adjPairs G X F).image Prod.swap) := by
    rintro ⟨u, v⟩ hq
    obtain ⟨hu, hv, huv⟩ := mem_adjPairs.1 hq
    simp only [mem_union, mem_image, mem_adjPairs, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
      X, F, mem_inter, mem_sdiff]
    simp only at hu hv huv
    by_cases h1 : u ∈ C <;> by_cases h2 : v ∈ C
    · exact Or.inl (Or.inl ⟨⟨hu, h1⟩, ⟨hv, h2⟩, huv⟩)
    · exact Or.inr (Or.inl ⟨⟨hu, h1⟩, ⟨hv, h2⟩, huv⟩)
    · exact Or.inr (Or.inr ⟨v, u, ⟨⟨hv, h2⟩, ⟨hu, h1⟩, huv.symm⟩, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨hu, h1⟩, ⟨hv, h2⟩, huv⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (adjPairs G X X ∪ adjPairs G F F)
    (adjPairs G X F ∪ (adjPairs G X F).image Prod.swap)
  have h3 := card_union_le (adjPairs G X X) (adjPairs G F F)
  have h4 := card_union_le (adjPairs G X F) ((adjPairs G X F).image Prod.swap)
  have h5 : #((adjPairs G X F).image Prod.swap) ≤ #(adjPairs G X F) := card_image_le
  have h6 : #F ≤ #S := card_le_card sdiff_subset
  omega

end ListColourUniversal
