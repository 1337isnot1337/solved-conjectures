import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Graphs that are given by a list of edges

A graph is described by two functions `f g : E → V` that give the ends of each edge. This file
relates cuts to connectivity.

* `isEdgeConnected_three`: if every cut has at least three edges, the graph is 3-edge-connected.
* `isVertexConnected_three`: if the graph is also cubic, it is 3-connected.
* `cut_of_projection`: a criterion for graphs in which some vertices of a smaller graph have
  been replaced by larger pieces (Lemma 1 of the written proof).
* `exists_meeting`: the edges of a connected subgraph cannot be divided into two sets without a
  common vertex.
-/

namespace ConnectedEdgePartitions

open Finset

/-- A graph is `k`-connected if it has more than `k` vertices and stays connected when fewer
than `k` vertices are removed. -/
def IsVertexConnected {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  (k : ℕ∞) < ENat.card V ∧ ∀ S : Set V, S.encard < k → (G.induce Sᶜ).Connected

section

variable {V E : Type*} {f g : E → V}

/-- The graph with the edges `s(f e, g e)`. -/
def edgeGraph (f g : E → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range fun e => s(f e, g e))

theorem edgeGraph_adj (hne : ∀ e, f e ≠ g e) {u v : V} :
    (edgeGraph f g).Adj u v ↔ ∃ e, s(f e, g e) = s(u, v) := by
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · exact fun h => h.1
  · rintro ⟨e, he⟩
    refine ⟨⟨e, he⟩, ?_⟩
    rintro rfl
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne e (h1.trans h2.symm)

theorem edgeGraph_edgeSet (hne : ∀ e, f e ≠ g e) :
    (edgeGraph f g).edgeSet = Set.range fun e => s(f e, g e) := by
  ext x
  induction x with
  | h u v => rw [SimpleGraph.mem_edgeSet, edgeGraph_adj hne]; rfl

/-- The graph is cubic if the function `inc` lists three different edges at every vertex. -/
theorem edgeGraph_regular [Fintype V] [DecidableRel (edgeGraph f g).Adj] (hne : ∀ e, f e ≠ g e)
    (hinj : ∀ e e', s(f e, g e) = s(f e', g e') → e = e') (inc : V → Fin 3 → E)
    (hinc : ∀ v, Function.Injective (inc v))
    (hspec : ∀ v e, (f e = v ∨ g e = v) ↔ ∃ t, inc v t = e) :
    (edgeGraph f g).IsRegularOfDegree 3 := by
  classical
  intro v
  have h1 : (edgeGraph f g).incidenceFinset v =
      univ.image fun t => s(f (inc v t), g (inc v t)) := by
    ext x
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, edgeGraph_edgeSet hne]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, rfl⟩, hv⟩
      obtain ⟨t, rfl⟩ := (hspec v e).1 ((Sym2.mem_iff.1 hv).imp Eq.symm Eq.symm)
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨_, rfl⟩, Sym2.mem_iff.2 (((hspec v _).2 ⟨t, rfl⟩).imp Eq.symm Eq.symm)⟩
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, h1,
    card_image_of_injective _ fun t t' h => hinc v (hinj _ _ h), card_univ, Fintype.card_fin]

/-- The edges of a connected subgraph cannot be divided into two nonempty sets without a common
vertex. -/
theorem exists_meeting (hne : ∀ e, f e ≠ g e) {H : (edgeGraph f g).Subgraph} (hH : H.Connected)
    (Z : E → Prop) {e e' : E} (he : s(f e, g e) ∈ H.edgeSet) (he' : s(f e', g e') ∈ H.edgeSet)
    (hz : Z e) (hz' : ¬ Z e') :
    ∃ h h' v, s(f h, g h) ∈ H.edgeSet ∧ s(f h', g h') ∈ H.edgeSet ∧ Z h ∧ ¬ Z h' ∧
      (f h = v ∨ g h = v) ∧ (f h' = v ∨ g h' = v) := by
  by_contra hno
  let X : Set H.verts := {v | ∃ h, s(f h, g h) ∈ H.edgeSet ∧ Z h ∧ (f h = v ∨ g h = v)}
  have hu : (⟨f e, H.edge_vert he⟩ : H.verts) ∈ X := ⟨e, he, hz, .inl rfl⟩
  have hv : (⟨f e', H.edge_vert he'⟩ : H.verts) ∉ X := by
    rintro ⟨h, h1, h2, h3⟩
    exact hno ⟨h, e', f e', h1, he', h2, hz', h3, .inl rfl⟩
  obtain ⟨w⟩ := hH.preconnected ⟨f e, H.edge_vert he⟩ ⟨f e', H.edge_vert he'⟩
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart X hu hv
  have hadj : H.Adj d.fst d.snd := d.adj
  obtain ⟨h, hh⟩ := (edgeGraph_adj hne).1 (H.adj_sub hadj)
  have hmem : s(f h, g h) ∈ H.edgeSet := by rw [hh]; exact hadj
  have hends : (f h = d.fst ∨ g h = d.fst) ∧ (f h = d.snd ∨ g h = d.snd) := by
    rcases Sym2.eq_iff.1 hh with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨.inl h3, .inr h4⟩
    · exact ⟨.inr h4, .inl h3⟩
  by_cases hZ : Z h
  · exact h2 ⟨h, hmem, hZ, hends.2⟩
  · obtain ⟨h', h3, h4, h5⟩ := h1
    exact hno ⟨h', h, d.fst, h3, hmem, h4, hZ, h5, hends.1⟩

variable [Fintype E]

open scoped Classical in
/-- The number of edges with exactly one end in `X`. -/
noncomputable def cut (f g : E → V) (X : V → Prop) : ℕ := #{e | ¬ (X (f e) ↔ X (g e))}

theorem cut_le (X : V → Prop) (T : Finset E) (h : ∀ e, ¬ (X (f e) ↔ X (g e)) → e ∈ T) :
    cut f g X ≤ #T := by
  classical
  exact card_le_card fun e he => h e (mem_filter.1 he).2

/-- Every cut has at least three edges. -/
def CutThree (f g : E → V) : Prop :=
  ∀ X : V → Prop, (∃ v, X v) → (∃ v, ¬ X v) → 3 ≤ cut f g X

/-- **3-edge-connectivity from cuts.** -/
theorem isEdgeConnected_three (hne : ∀ e, f e ≠ g e)
    (hinj : ∀ e e', s(f e, g e) = s(f e', g e') → e = e') (h : CutThree f g) :
    (edgeGraph f g).IsEdgeConnected 3 := by
  classical
  rw [SimpleGraph.isEdgeConnected_iff]
  intro s hs u v
  by_contra hno
  set G' := (edgeGraph f g).deleteEdges s with hG'
  have h3 := h (fun w => G'.Reachable u w) ⟨u, .rfl⟩ ⟨v, hno⟩
  have hsub : (fun e => s(f e, g e)) '' {e | ¬ (G'.Reachable u (f e) ↔ G'.Reachable u (g e))} ⊆
      s := by
    rintro _ ⟨e, he, rfl⟩
    by_contra hes
    refine he ?_
    have hadj : G'.Adj (f e) (g e) := by
      rw [hG', SimpleGraph.deleteEdges_adj]
      exact ⟨(edgeGraph_adj hne).2 ⟨e, rfl⟩, hes⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  have h4 := Set.encard_le_encard hsub
  rw [Set.InjOn.encard_image (fun e _ e' _ h => hinj e e' h)] at h4
  have h5 : {e | ¬ (G'.Reachable u (f e) ↔ G'.Reachable u (g e))}.encard =
      (cut f g fun w => G'.Reachable u w : ℕ) := by
    rw [cut, ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext e
    simp
  rw [h5] at h4
  have h6 : ((cut f g fun w => G'.Reachable u w : ℕ) : ℕ∞) < (3 : ℕ) := h4.trans_lt hs
  rw [Nat.cast_lt] at h6
  omega

/-! ### Edges between classes of vertices -/

/-- The indicator of an edge between the classes `i` and `j`. -/
def ind (i j a b : Fin 4) : ℕ := if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

/-- The number of edges between the classes `i` and `j`. -/
def between (f g : E → V) (cl : V → Fin 4) (i j : Fin 4) : ℕ :=
  ∑ e, ind i j (cl (f e)) (cl (g e))

/-- A cut that is a union of classes. -/
theorem cut_classes (cl : V → Fin 4) (T : Fin 4 → Bool) (X : V → Prop)
    (hX : ∀ v, X v ↔ T (cl v) = true) (l : List (Fin 4 × Fin 4))
    (hl : ∀ a b, (if T a ≠ T b then 1 else 0) = (l.map fun p => ind p.1 p.2 a b).sum) :
    cut f g X = (l.map fun p => between f g cl p.1 p.2).sum := by
  classical
  have h1 : ∀ l : List (Fin 4 × Fin 4), (l.map fun p => between f g cl p.1 p.2).sum =
      ∑ e, (l.map fun p => ind p.1 p.2 (cl (f e)) (cl (g e))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, between]
  rw [h1, cut, card_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [← hl]
  refine if_congr (not_congr ?_) rfl rfl
  rw [hX, hX, ← Bool.eq_iff_iff]

theorem between_eq_zero (cl : V → Fin 4) (i j : Fin 4) (h : ∀ v, cl v ≠ i) :
    between f g cl i j = 0 := by
  refine sum_eq_zero fun e _ => ?_
  simp [ind, h]

theorem between_comm (cl : V → Fin 4) (i j : Fin 4) :
    between f g cl i j = between f g cl j i := by
  refine sum_congr rfl fun e _ => ?_
  simp only [ind, or_comm]

/-- **3-connectivity from cuts, for cubic graphs.** The function `inc` lists the three edges at a
vertex. -/
theorem isVertexConnected_three [Fintype V] (hne : ∀ e, f e ≠ g e) (inc : V → Fin 3 → E)
    (hinc : ∀ v e, (f e = v ∨ g e = v) → ∃ t, inc v t = e) (hcard : 3 < Fintype.card V)
    (h : CutThree f g) : IsVertexConnected 3 (edgeGraph f g) := by
  classical
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard, fun S hS => ?_⟩
  -- the set `S` is contained in a pair
  obtain ⟨z, z', hzz⟩ : ∃ z z', ∀ v ∈ S, v = z ∨ v = z' := by
    have h1 : #S.toFinset < 3 := by
      rw [Set.encard_eq_coe_toFinset_card] at hS
      exact_mod_cast hS
    obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    interval_cases h2 : #S.toFinset
    · have : S = ∅ := Set.toFinset_eq_empty.1 (card_eq_zero.1 h2)
      exact ⟨x, x, by simp [this]⟩
    · obtain ⟨z, hz⟩ := card_eq_one.1 h2
      exact ⟨z, z, fun v hv => by
        have : v ∈ S.toFinset := by simpa using hv
        rw [hz] at this
        exact .inl (by simpa using this)⟩
    · obtain ⟨z, z', -, hz⟩ := card_eq_two.1 h2
      exact ⟨z, z', fun v hv => by
        have : v ∈ S.toFinset := by simpa using hv
        rw [hz] at this
        simpa using this⟩
  have hex : ∃ x, x ∉ S := by
    by_contra hno
    push Not at hno
    have h1 : (univ : Finset V) ⊆ {z, z'} := fun v _ => by simpa using hzz v (hno v)
    have := (card_le_card h1).trans card_le_two
    rw [card_univ] at this
    omega
  obtain ⟨x, hx⟩ := hex
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hx⟩, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨⟨y, hy⟩, hxy⟩ := hno
  -- `0`: the component of `x`, `1`: the other vertices outside `S`, `2` and `3`: `S`
  let X : V → Prop := fun v => ∃ hv : v ∈ Sᶜ, ((edgeGraph f g).induce Sᶜ).Reachable ⟨x, hx⟩ ⟨v, hv⟩
  let cl : V → Fin 4 := fun v => if X v then 0 else if v ∈ S then (if v = z then 2 else 3) else 1
  have hx0 : cl x = 0 := by
    have : X x := ⟨hx, .rfl⟩
    simp [cl, this]
  have hy1 : cl y = 1 := by
    have h1 : ¬ X y := fun ⟨_, h⟩ => hxy h
    have h2 : y ∉ S := hy
    simp [cl, h1, h2]
  have hcl0 : ∀ v, cl v = 0 → X v := by
    intro v hv
    by_contra h1
    simp only [cl, h1, ite_false] at hv
    split_ifs at hv <;> exact absurd hv (by decide)
  have hcl1 : ∀ v, cl v = 1 → ¬ X v ∧ v ∉ S := by
    intro v hv
    simp only [cl] at hv
    split_ifs at hv with h1 h2 <;> first | exact ⟨h1, h2⟩ | exact absurd hv (by decide)
  have hcl2 : ∀ v, cl v = 2 → v = z := by
    intro v hv
    simp only [cl] at hv
    split_ifs at hv with h1 h2 h3 <;> first | exact h3 | exact absurd hv (by decide)
  have hcl3 : ∀ v, cl v = 3 → v = z' := by
    intro v hv
    simp only [cl] at hv
    split_ifs at hv with h1 h2 h3 <;>
      first | exact (hzz v h2).resolve_left h3 | exact absurd hv (by decide)
  have h01 : between f g cl 0 1 = 0 := by
    have key : ∀ v w, (edgeGraph f g).Adj v w → cl v = 0 → cl w = 1 → False := by
      intro v w hadj hv hw
      obtain ⟨h1, h2⟩ := hcl0 v hv
      obtain ⟨h3, h4⟩ := hcl1 w hw
      refine h3 ⟨h4, h2.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact hadj
    refine sum_eq_zero fun e _ => ?_
    have hadj : (edgeGraph f g).Adj (f e) (g e) := (edgeGraph_adj hne).2 ⟨e, rfl⟩
    rw [ind, ite_eq_right]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact key _ _ hadj h1 h2
    · exact key _ _ hadj.symm h2 h1
  have hdeg : ∀ i w, (∀ v, cl v = i → v = w) →
      ∑ e, (if cl (f e) = i ∨ cl (g e) = i then 1 else 0) ≤ 3 := by
    intro i w hw
    rw [← card_filter]
    have hsub : (univ.filter fun e => cl (f e) = i ∨ cl (g e) = i) ⊆ univ.image (inc w) := by
      intro e he
      obtain ⟨t, ht⟩ := hinc w e ((mem_filter.1 he).2.imp (hw _) (hw _))
      exact mem_image.2 ⟨t, mem_univ _, ht⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  have hd2 : between f g cl 0 2 + between f g cl 1 2 + between f g cl 2 3 ≤ 3 := by
    refine le_trans ?_ (hdeg 2 z hcl2)
    rw [between, between, between, ← sum_add_distrib, ← sum_add_distrib]
    have : ∀ a b : Fin 4, ind 0 2 a b + ind 1 2 a b + ind 2 3 a b ≤
      if a = 2 ∨ b = 2 then 1 else 0 := by decide
    exact sum_le_sum fun e _ => this _ _
  have hd3 : between f g cl 0 3 + between f g cl 1 3 + between f g cl 2 3 ≤ 3 := by
    refine le_trans ?_ (hdeg 3 z' hcl3)
    rw [between, between, between, ← sum_add_distrib, ← sum_add_distrib]
    have : ∀ a b : Fin 4, ind 0 3 a b + ind 1 3 a b + ind 2 3 a b ≤
      if a = 3 ∨ b = 3 then 1 else 0 := by decide
    exact sum_le_sum fun e _ => this _ _
  have c0 := h (fun v => (cl v == 0) = true) ⟨x, by simp [hx0]⟩ ⟨y, by simp [hy1]⟩
  have c1 := h (fun v => (cl v == 1) = true) ⟨y, by simp [hy1]⟩ ⟨x, by simp [hx0]⟩
  have c2 := h (fun v => (cl v == 0 || cl v == 2) = true) ⟨x, by simp [hx0]⟩ ⟨y, by simp [hy1]⟩
  have c3 := h (fun v => (cl v == 0 || cl v == 3) = true) ⟨x, by simp [hx0]⟩ ⟨y, by simp [hy1]⟩
  rw [cut_classes cl (fun a => a == 0) _ (fun _ => Iff.rfl) [(0, 1), (0, 2), (0, 3)]
    (by decide)] at c0
  rw [cut_classes cl (fun a => a == 1) _ (fun _ => Iff.rfl) [(0, 1), (1, 2), (1, 3)]
    (by decide)] at c1
  rw [cut_classes cl (fun a => a == 0 || a == 2) _ (fun _ => Iff.rfl)
    [(0, 1), (0, 3), (1, 2), (2, 3)] (by decide)] at c2
  rw [cut_classes cl (fun a => a == 0 || a == 3) _ (fun _ => Iff.rfl)
    [(0, 1), (0, 2), (1, 3), (2, 3)] (by decide)] at c3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h01] at c0 c1 c2 c3
  omega

/-- **Lemma 1, for several substitutions at once.** The map `π` sends every vertex to the vertex
of a smaller graph that it replaces. Suppose that

* every cut that is a union of fibres of `π` has at least three edges,
* every nonempty part of a fibre, other than the whole fibre, is left by at least three edges,
* at most three edges leave a fibre with more than one vertex.

Then every cut has at least three edges. -/
theorem cut_of_projection {W : Type*} (π : V → W)
    (hsat : ∀ Y : W → Prop, (∃ v, Y (π v)) → (∃ v, ¬ Y (π v)) → 3 ≤ cut f g fun v => Y (π v))
    (hfib : ∀ w (X : V → Prop), (∀ v, X v → π v = w) → (∃ v, X v) → (∃ v, π v = w ∧ ¬ X v) →
      3 ≤ cut f g X)
    (hout : ∀ w u v, π u = w → π v = w → u ≠ v → cut f g (fun v => π v = w) ≤ 3) :
    CutThree f g := by
  classical
  intro X hX hX'
  -- a fibre that is split by `X`
  let cl : W → V → Fin 4 := fun w v =>
    if π v = w then (if X v then 0 else 1) else if X v then 2 else 3
  have key : ∀ w u v, π u = w → π v = w → X u → ¬ X v →
      3 ≤ between f g (cl w) 0 1 + between f g (cl w) 0 2 + between f g (cl w) 0 3 ∧
      3 ≤ between f g (cl w) 0 1 + between f g (cl w) 1 2 + between f g (cl w) 1 3 ∧
      between f g (cl w) 0 2 + between f g (cl w) 0 3 + between f g (cl w) 1 2 +
        between f g (cl w) 1 3 ≤ 3 := by
    intro w u v hu hv hXu hXv
    have c0 := hfib w (fun v => (cl w v == 0) = true)
      (by intro v hv; by_contra h1; by_cases h2 : X v <;> simp [cl, h1, h2] at hv)
      ⟨u, by simp [cl, hu, hXu]⟩ ⟨v, hv, by simp [cl, hv, hXv]⟩
    have c1 := hfib w (fun v => (cl w v == 1) = true)
      (by intro v hv; by_contra h1; by_cases h2 : X v <;> simp [cl, h1, h2] at hv)
      ⟨v, by simp [cl, hv, hXv]⟩ ⟨u, hu, by simp [cl, hu, hXu]⟩
    have c2 := hout w u v hu hv (by rintro rfl; exact hXv hXu)
    rw [cut_classes (cl w) (fun a => a == 0) _ (fun _ => Iff.rfl) [(0, 1), (0, 2), (0, 3)]
      (by decide)] at c0
    rw [cut_classes (cl w) (fun a => a == 1) _ (fun _ => Iff.rfl) [(0, 1), (1, 2), (1, 3)]
      (by decide)] at c1
    rw [cut_classes (cl w) (fun a => a == 0 || a == 1) _
      (by intro v; by_cases h1 : π v = w <;> by_cases h2 : X v <;> simp [cl, h1, h2])
      [(0, 2), (0, 3), (1, 2), (1, 3)] (by decide)] at c2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c0 c1 c2
    omega
  by_cases hsplit : ∃ u v, π u = π v ∧ X u ∧ ¬ X v
  · obtain ⟨u, v, huv, hu, hv⟩ := hsplit
    have h1 := key (π v) u v huv rfl hu hv
    rw [cut_classes (cl (π v)) (fun a => a == 0 || a == 2) X
      (by intro v'; by_cases h1 : π v' = π v <;> by_cases h2 : X v' <;> simp [cl, h1, h2])
      [(0, 1), (0, 3), (1, 2), (2, 3)] (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h2 : ∃ v', cl (π v) v' = 2
    · by_cases h3 : ∃ v', cl (π v) v' = 3
      · have h23 : 1 ≤ between f g (cl (π v)) 2 3 := by
          by_cases hs : ∃ a b, π a = π b ∧ π b ≠ π v ∧ X a ∧ ¬ X b
          · obtain ⟨a, b, hab, hbv, ha, hb⟩ := hs
            have h4 := key (π b) a b hab rfl ha hb
            have h5 : between f g (cl (π b)) 0 1 ≤ between f g (cl (π v)) 2 3 := by
              refine sum_le_sum fun e _ => ?_
              have h6 : ∀ x, cl (π b) x = 0 → cl (π v) x = 2 := by
                intro x hx
                by_cases h7 : π x = π b <;> by_cases h8 : X x <;> simp [cl, h7, h8] at hx
                simp [cl, h7, hbv, h8]
              have h7 : ∀ x, cl (π b) x = 1 → cl (π v) x = 3 := by
                intro x hx
                by_cases h7 : π x = π b <;> by_cases h8 : X x <;> simp [cl, h7, h8] at hx
                simp [cl, h7, hbv, h8]
              unfold ind
              split_ifs with h8 h9
              · exact le_rfl
              · exact absurd (h8.imp (fun h => ⟨h6 _ h.1, h7 _ h.2⟩)
                  fun h => ⟨h7 _ h.1, h6 _ h.2⟩) h9
              · exact Nat.zero_le _
              · exact le_rfl
            omega
          · push Not at hs
            obtain ⟨a, ha⟩ := h2
            obtain ⟨b, hb⟩ := h3
            have ha' : π a ≠ π v ∧ X a := by
              by_cases h7 : π a = π v <;> by_cases h8 : X a <;> simp [cl, h7, h8] at ha
              exact ⟨h7, h8⟩
            have hb' : π b ≠ π v ∧ ¬ X b := by
              by_cases h7 : π b = π v <;> by_cases h8 : X b <;> simp [cl, h7, h8] at hb
              exact ⟨h7, h8⟩
            let Y : W → Prop := fun w => w ≠ π v ∧ ∃ x, π x = w ∧ X x
            let Y' : W → Prop := fun w => w ≠ π v ∧ ∃ x, π x = w ∧ ¬ X x
            have c2 := hsat Y ⟨a, ha'.1, a, rfl, ha'.2⟩ ⟨v, fun h => h.1 rfl⟩
            have c3 := hsat Y' ⟨b, hb'.1, b, rfl, hb'.2⟩ ⟨v, fun h => h.1 rfl⟩
            rw [cut_classes (cl (π v)) (fun a => a == 2) _ (by
              intro x
              by_cases h7 : π x = π v
              · by_cases h8 : X x <;> simp [cl, Y, h7, h8]
              · by_cases h8 : X x
                · simp only [cl, Y, h7, h8, ne_eq, not_false_eq_true, true_and, ite_true,
                    ite_false, beq_self_eq_true, iff_true]
                  exact ⟨x, rfl, h8⟩
                · have : ¬ ∃ y, π y = π x ∧ X y := fun ⟨y, hy, hy'⟩ => h8 (hs y x hy h7 hy')
                  simp [cl, Y, h7, h8, this])
              [(0, 2), (1, 2), (2, 3)] (by decide)] at c2
            rw [cut_classes (cl (π v)) (fun a => a == 3) _ (by
              intro x
              by_cases h7 : π x = π v
              · by_cases h8 : X x <;> simp [cl, Y', h7, h8]
              · by_cases h8 : X x
                · have : ¬ ∃ y, π y = π x ∧ ¬ X y := fun ⟨y, hy, hy'⟩ =>
                    hy' (hs x y hy.symm (hy ▸ h7) h8)
                  simp only [cl, Y', h7, h8, this, and_false, ite_true, ite_false, false_iff]
                  decide
                · simp only [cl, Y', h7, h8, ne_eq, not_false_eq_true, true_and,
                    ite_false, beq_self_eq_true, iff_true]
                  exact ⟨x, rfl, h8⟩)
              [(0, 3), (1, 3), (2, 3)] (by decide)] at c3
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c2 c3
            omega
        omega
      · push Not at h3
        have e1 := between_eq_zero (f := f) (g := g) (cl (π v)) 3 0 h3
        have e2 := between_eq_zero (f := f) (g := g) (cl (π v)) 3 1 h3
        rw [between_comm] at e1 e2
        omega
    · push Not at h2
      have e1 := between_eq_zero (f := f) (g := g) (cl (π v)) 2 0 h2
      have e2 := between_eq_zero (f := f) (g := g) (cl (π v)) 2 1 h2
      rw [between_comm] at e1 e2
      omega
  · push Not at hsplit
    have h1 : ∀ v, X v ↔ ∃ u, π u = π v ∧ X u :=
      fun v => ⟨fun h => ⟨v, rfl, h⟩, fun ⟨u, h2, h3⟩ => hsplit u v h2 h3⟩
    have h2 : X = fun v => ∃ u, π u = π v ∧ X u := funext fun v => propext (h1 v)
    rw [h2]
    refine hsat (fun w => ∃ u, π u = w ∧ X u) ?_ ?_
    · obtain ⟨v, hv⟩ := hX
      exact ⟨v, (h1 v).1 hv⟩
    · obtain ⟨v, hv⟩ := hX'
      exact ⟨v, fun h => hv ((h1 v).2 h)⟩

end

end ConnectedEdgePartitions
