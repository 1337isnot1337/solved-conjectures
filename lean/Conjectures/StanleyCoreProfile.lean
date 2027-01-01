import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# The joint cut profile of a weighted core

Let `Q` be a finite graph, the core, and let `w v ≥ 2`. The graph `corona w Q` attaches `w v - 1`
pendant leaves to every core vertex `v`. `subsetTypes G` is the multiset, over all sets of edges of
`G`, of the multisets of component sizes. For a tree it carries the same information as the
chromatic symmetric function, by Stanley's power sum expansion.

`coreProfile w Q` collects a multiset over all core edge subsets. Each entry is a multiset of
pairs (component weight, number of core vertices).

The main result `joint_profile` recovers `coreProfile w Q` from `subsetTypes (corona w Q)` when all
weights are multiples of a common `d` larger than the number of core vertices.
-/

namespace StanleyCoreProfile

open Finset MvPolynomial

noncomputable local instance {α : Type*} [Finite α] (G : SimpleGraph α) :
    Fintype G.ConnectedComponent := Fintype.ofFinite _

/-- The multiset of component sizes. -/
noncomputable def sizes {α : Type*} [Fintype α] (H : SimpleGraph α) : Multiset ℕ := by
  classical
  exact (univ : Finset H.ConnectedComponent).val.map fun c =>
    (univ.filter fun a => H.connectedComponentMk a = c).card

/-- The component sizes of all spanning subgraphs. -/
noncomputable def subsetTypes {α : Type*} [Fintype α] (G : SimpleGraph α) :
    Multiset (Multiset ℕ) := by
  classical
  exact G.edgeFinset.powerset.val.map fun S : Finset (Sym2 α) => sizes (SimpleGraph.fromEdgeSet (S : Set (Sym2 α)))

universe u

variable {V : Type u} (w : V → ℕ)

/-- The pendant leaves: `w v - 1` of them at the core vertex `v`. -/
abbrev Leaf := Σ v : V, Fin (w v - 1)

/-- The core `Q` with its pendant leaves. -/
def corona (Q : SimpleGraph V) : SimpleGraph (V ⊕ Leaf w) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl u, .inl v => Q.Adj u v
    | .inl u, .inr l => u = l.1
    | _, _ => False

/-- For each set of core edges, the multiset of (weight, order) of its components. -/
noncomputable def coreProfile [Fintype V] (Q : SimpleGraph V) : Multiset (Multiset (ℕ × ℕ)) := by
  classical
  exact Q.edgeFinset.powerset.val.map fun F : Finset (Sym2 V) =>
    (univ : Finset (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent).val.map
      fun c => (∑ v ∈ univ.filter fun v =>
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk v = c, w v,
        (univ.filter fun v =>
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk v = c).card)

section Core

variable [Fintype V] [DecidableEq V] (F : Finset (Sym2 V))

/-- The spanning subgraph of the core with edge set `F`. -/
abbrev H : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

noncomputable instance : DecidableEq (H F).ConnectedComponent := Classical.decEq _

/-- The vertices of a component. -/
noncomputable def verts (c : (H F).ConnectedComponent) : Finset V :=
  univ.filter fun v => (H F).connectedComponentMk v = c

/-- The weight of a component. -/
noncomputable def weight (c : (H F).ConnectedComponent) : ℕ := ∑ v ∈ verts F c, w v

/-- The number of vertices of a component. -/
noncomputable def order (c : (H F).ConnectedComponent) : ℕ := (verts F c).card

/-- The number of omitted leaves at a component. -/
noncomputable def omitted (O : Finset (Leaf w)) (c : (H F).ConnectedComponent) : ℕ :=
  (O.filter fun l => (H F).connectedComponentMk l.1 = c).card

/-- The (weight, number of omitted leaves) of all components. -/
noncomputable def key (O : Finset (Leaf w)) : Multiset (ℕ × ℕ) :=
  (univ : Finset (H F).ConnectedComponent).val.map fun c => (weight w F c, omitted w F O c)

/-- The (weight, order) of all components. -/
noncomputable def shape : Multiset (ℕ × ℕ) :=
  (univ : Finset (H F).ConnectedComponent).val.map fun c => (weight w F c, order F c)

omit [DecidableEq V] in
theorem sum_order : ∑ c, order F c = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := (H F).connectedComponentMk) (t := univ) (fun _ _ => mem_univ _)]
  rfl

omit [DecidableEq V] in
theorem sum_omitted (O : Finset (Leaf w)) : ∑ c, omitted w F O c = O.card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun l : Leaf w => (H F).connectedComponentMk l.1) (t := univ) (fun _ _ => mem_univ _)]
  rfl

omit [DecidableEq V] in
theorem order_pos (c : (H F).ConnectedComponent) : 0 < order F c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact card_pos.2 ⟨v, by simp [verts]⟩

omit [DecidableEq V] in
theorem order_le (c : (H F).ConnectedComponent) : order F c ≤ Fintype.card V :=
  card_le_univ _

omit [DecidableEq V] in
theorem two_mul_order_le (hw : ∀ v, 2 ≤ w v) (c : (H F).ConnectedComponent) :
    2 * order F c ≤ weight w F c := by
  have := Finset.card_nsmul_le_sum (verts F c) w 2 fun v _ => hw v
  simpa [order, weight, mul_comm] using this

/-- The leaves of a component. -/
noncomputable def leaves (c : (H F).ConnectedComponent) : Finset (Leaf w) :=
  univ.filter fun l => (H F).connectedComponentMk l.1 = c

omit [DecidableEq V] in
theorem card_leaves (hw : ∀ v, 2 ≤ w v) (c : (H F).ConnectedComponent) :
    (leaves w F c).card + order F c = weight w F c := by
  have e : leaves w F c = (verts F c).sigma fun v => (univ : Finset (Fin (w v - 1))) := by
    ext ⟨v, i⟩
    simp [leaves, verts]
  rw [e, card_sigma, order, weight, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have := hw v
  simp; omega

omit [DecidableEq V] in
theorem dvd_weight {d : ℕ} (hd : ∀ v, d ∣ w v) (c : (H F).ConnectedComponent) :
    d ∣ weight w F c :=
  Finset.dvd_sum fun v _ => hd v

/-! ### The component sizes of a spanning subgraph of the corona -/

/-- The edge set of the corona built from core edges `F` and omitted leaves `O`. -/
def edges (O : Finset (Leaf w)) : Finset (Sym2 (V ⊕ Leaf w)) :=
  F.image (Sym2.map Sum.inl) ∪ Oᶜ.image fun l => s(Sum.inl l.1, Sum.inr l)

theorem sizes_eq_of_reachable {α β : Type*} [Fintype α] [DecidableEq β] (G : SimpleGraph α)
    (f : α → β) (t : Finset β) (ht : univ.image f = t)
    (hf : ∀ a b, G.Reachable a b ↔ f a = f b) :
    sizes G = t.val.map fun y => (univ.filter fun a => f a = y).card := by
  classical
  have hwd : ∀ a b (p : G.Walk a b), p.IsPath → f a = f b := fun a b p _ =>
    (hf a b).1 p.reachable
  let g : G.ConnectedComponent → β := SimpleGraph.ConnectedComponent.lift f hwd
  have hg : ∀ a, g (G.connectedComponentMk a) = f a := fun _ => rfl
  have hinj : Function.Injective g := by
    intro c c' h
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h a =>
      induction c' using SimpleGraph.ConnectedComponent.ind with
      | h b =>
        rw [hg, hg] at h
        exact SimpleGraph.ConnectedComponent.sound ((hf a b).2 h)
  have himg : (univ : Finset G.ConnectedComponent).map ⟨g, hinj⟩ = t := by
    rw [← ht]
    ext y
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_image]
    constructor
    · rintro ⟨c, rfl⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h a => exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨G.connectedComponentMk a, rfl⟩
  rw [← himg, map_val, Multiset.map_map]
  unfold sizes
  refine Multiset.map_congr (by congr) fun c _ => ?_
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h a =>
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, hg]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and]
    rw [SimpleGraph.ConnectedComponent.eq, hf]

theorem sizes_edges (hw : ∀ v, 2 ≤ w v) (O : Finset (Leaf w)) :
    sizes (SimpleGraph.fromEdgeSet (edges w F O : Set (Sym2 (V ⊕ Leaf w)))) =
      Multiset.replicate O.card 1 + (key w F O).map fun p => p.1 - p.2 := by
  classical
  set G := SimpleGraph.fromEdgeSet (edges w F O : Set (Sym2 (V ⊕ Leaf w))) with hG
  let f : V ⊕ Leaf w → (H F).ConnectedComponent ⊕ Leaf w := fun a => match a with
    | .inl v => .inl ((H F).connectedComponentMk v)
    | .inr l => if l ∈ O then .inr l else .inl ((H F).connectedComponentMk l.1)
  have hadj : ∀ a b, G.Adj a b → f a = f b := by
    intro a b hab
    rw [hG, SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨hmem, hne⟩ := hab
    simp only [edges, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe,
      mem_compl] at hmem
    rcases hmem with ⟨e, he, heq⟩ | ⟨l, hl, heq⟩
    · induction e using Sym2.ind with
      | h u v =>
        rw [Sym2.map_mk] at heq
        have huv : u ≠ v → (H F).connectedComponentMk u = (H F).connectedComponentMk v := by
          intro n
          exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨he, n⟩))
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact congrArg Sum.inl (huv fun c => hne (by rw [c]))
        · exact congrArg Sum.inl (huv fun c => hne (by rw [c])).symm
    · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [f, hl]
      · simp [f, hl]
  have hleaf : ∀ l ∉ O, G.Reachable (.inr l) (.inl l.1) := by
    intro l hl
    refine SimpleGraph.Adj.reachable ?_
    rw [hG, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, by simp⟩
    simp only [edges, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe, mem_compl]
    exact Or.inr ⟨l, hl, Sym2.eq_swap⟩
  let φ : H F →g G :=
    { toFun := Sum.inl
      map_rel' := by
        intro u v h
        rw [SimpleGraph.fromEdgeSet_adj] at h
        rw [hG, SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, fun c => h.2 (Sum.inl_injective c)⟩
        simp only [edges, coe_union, coe_image, Set.mem_union, Set.mem_image]
        exact Or.inl ⟨s(u, v), h.1, Sym2.map_mk _ _ _⟩ }
  have hcore : ∀ u v, (H F).connectedComponentMk u = (H F).connectedComponentMk v →
      G.Reachable (.inl u) (.inl v) := fun u v h =>
    (SimpleGraph.ConnectedComponent.exact h).map φ
  have hf : ∀ a b, G.Reachable a b ↔ f a = f b := by
    intro a b
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    · intro h
      have down : ∀ a, (∃ l ∈ O, a = .inr l ∧ f a = .inr l) ∨
          ∃ v, G.Reachable a (.inl v) ∧ f a = .inl ((H F).connectedComponentMk v) := by
        rintro (v | l)
        · exact Or.inr ⟨v, SimpleGraph.Reachable.refl _, rfl⟩
        · by_cases hl : l ∈ O
          · exact Or.inl ⟨l, hl, rfl, by simp [f, hl]⟩
          · exact Or.inr ⟨l.1, hleaf l hl, by simp [f, hl]⟩
      rcases down a with ⟨l, -, rfl, ha⟩ | ⟨u, hu, ha⟩ <;>
        rcases down b with ⟨m, -, rfl, hb⟩ | ⟨v, hv, hb⟩
      · rw [ha, hb] at h
        rw [Sum.inr_injective h]
      · rw [ha, hb] at h; exact absurd h (by simp)
      · rw [ha, hb] at h; exact absurd h (by simp)
      · rw [ha, hb] at h
        exact hu.trans ((hcore u v (Sum.inl_injective h)).trans hv.symm)
  have himg : univ.image f = (univ : Finset (H F).ConnectedComponent).disjSum O := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_disjSum]
    constructor
    · rintro ⟨a, rfl⟩
      rcases a with v | l
      · exact Or.inl ⟨_, rfl⟩
      · by_cases hl : l ∈ O
        · exact Or.inr ⟨l, hl, by simp [f, hl]⟩
        · exact Or.inl ⟨(H F).connectedComponentMk l.1, by simp only [f, hl, ite_false]⟩
    · rintro (⟨c, rfl⟩ | ⟨l, hl, rfl⟩)
      · induction c using SimpleGraph.ConnectedComponent.ind with
        | h v => exact ⟨.inl v, rfl⟩
      · exact ⟨.inr l, by simp [f, hl]⟩
  rw [sizes_eq_of_reachable G f _ himg hf, val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map, add_comm]
  congr 1
  · rw [show O.card = Multiset.card O.val from rfl, ← Multiset.map_const']
    refine Multiset.map_congr rfl fun l hl => ?_
    have e : (univ.filter fun a => f a = .inr l) = {.inr l} := by
      ext a
      rcases a with v | m
      · simp [f]
      · by_cases hm : m ∈ O
        · simp [f, hm]
        · have : m ≠ l := fun c => hm (c ▸ hl)
          simp [f, hm, this]
    simp [e]
  · rw [key, Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ?_
    have e : (univ.filter fun a => f a = .inl c) =
        (verts F c).disjSum (leaves w F c \ O) := by
      ext a
      rcases a with v | l
      · simp [f, verts]
      · by_cases hl : l ∈ O <;> simp [f, leaves, hl]
    have h1 := card_leaves w F hw c
    have h2 : (leaves w F c ∩ O).card = omitted w F O c := by
      unfold omitted leaves
      congr 1
      ext l
      simp [and_comm]
    have h3 := card_sdiff_add_card_inter (leaves w F c) O
    simp only [Function.comp_apply, e, card_disjSum]
    change order F c + (leaves w F c \ O).card = weight w F c - omitted w F O c
    omega

end Core

/-! ### All spanning subgraphs -/

section Types

variable [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]

/-- All pairs of a set of core edges and a set of omitted leaves. -/
def choices : Finset (Finset (Sym2 V) × Finset (Leaf w)) :=
  Q.edgeFinset.powerset ×ˢ univ

omit [DecidableEq V] in
theorem mem_choices (p : Finset (Sym2 V) × Finset (Leaf w)) :
    p ∈ choices w Q ↔ p.1 ⊆ Q.edgeFinset := by
  simp [choices]

theorem subsetTypes_corona (hw : ∀ v, 2 ≤ w v) :
    subsetTypes (corona w Q) = (choices w Q).val.map fun p =>
      Multiset.replicate p.2.card 1 + (key w p.1 p.2).map fun q => q.1 - q.2 := by
  classical
  have hcore : ∀ (F : Finset (Sym2 V)) (O : Finset (Leaf w)) (u v : V),
      s(Sum.inl u, Sum.inl v) ∈ edges w F O ↔ s(u, v) ∈ F := by
    intro F O u v
    simp only [edges, mem_union, mem_image]
    constructor
    · rintro (⟨e, he, heq⟩ | ⟨l, -, heq⟩)
      · have : Sym2.map (Sum.inl : V → V ⊕ Leaf w) e = Sym2.map Sum.inl s(u, v) := by
          rw [heq, Sym2.map_mk]
        rwa [(Sym2.map.injective Sum.inl_injective).eq_iff.1 this] at he
      · rcases Sym2.eq_iff.1 heq with ⟨-, c⟩ | ⟨-, c⟩ <;> exact absurd c (by simp)
    · intro h
      exact Or.inl ⟨s(u, v), h, Sym2.map_mk _ _ _⟩
  have hpend : ∀ (F : Finset (Sym2 V)) (O : Finset (Leaf w)) (l : Leaf w),
      s(Sum.inl l.1, Sum.inr l) ∈ edges w F O ↔ l ∉ O := by
    intro F O l
    simp only [edges, mem_union, mem_image, mem_compl]
    constructor
    · rintro (⟨e, -, heq⟩ | ⟨m, hm, heq⟩)
      · induction e using Sym2.ind with
        | h u v =>
          rw [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.1 heq with ⟨-, c⟩ | ⟨c, -⟩ <;> exact absurd c (by simp)
      · rcases Sym2.eq_iff.1 heq with ⟨-, c⟩ | ⟨c, -⟩
        · exact Sum.inr_injective c ▸ hm
        · exact absurd c (by simp)
    · intro h
      exact Or.inr ⟨l, h, rfl⟩
  have hinj : Set.InjOn (fun p : Finset (Sym2 V) × Finset (Leaf w) => edges w p.1 p.2)
      (choices w Q) := by
    rintro ⟨F, O⟩ - ⟨F', O'⟩ - h
    simp only at h
    refine Prod.ext ?_ ?_
    · ext e
      induction e using Sym2.ind with
      | h u v => rw [← hcore F O, ← hcore F' O', h]
    · ext l
      exact not_iff_not.1 (by rw [← hpend F O, ← hpend F' O', h])
  have himg : (choices w Q).image (fun p => edges w p.1 p.2) =
      (corona w Q).edgeFinset.powerset := by
    ext S
    simp only [mem_image, mem_powerset, Prod.exists, mem_choices]
    constructor
    · rintro ⟨F, O, hF, rfl⟩ e he
      rw [SimpleGraph.mem_edgeFinset]
      simp only [edges, mem_union, mem_image, mem_compl] at he
      rcases he with ⟨d, hd, rfl⟩ | ⟨l, -, rfl⟩
      · induction d using Sym2.ind with
        | h u v =>
          have := SimpleGraph.mem_edgeFinset.1 (hF hd)
          rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
          rw [SimpleGraph.mem_edgeSet] at this
          exact ⟨fun c => this.ne (Sum.inl_injective c), Or.inl this⟩
      · rw [SimpleGraph.mem_edgeSet]
        exact ⟨by simp, Or.inl rfl⟩
    · intro hS
      refine ⟨Q.edgeFinset.filter fun e => Sym2.map Sum.inl e ∈ S,
        univ.filter fun l => s(Sum.inl l.1, Sum.inr l) ∉ S, filter_subset _ _, ?_⟩
      have key : ∀ a b : V ⊕ Leaf w, s(a, b) ∈ S → (corona w Q).Adj a b := fun a b h => by
        simpa using hS h
      ext e
      induction e using Sym2.ind with
      | h a b =>
        rcases a with u | l <;> rcases b with v | m
        · rw [hcore]
          simp only [mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rcases (key _ _ h).2 with c | c
          exacts [c, c.symm]
        · by_cases hum : u = m.1
          · subst hum
            rw [hpend]
            simp
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · simp only [edges, mem_union, mem_image, mem_compl] at h
              rcases h with ⟨d, -, hd⟩ | ⟨k, -, hk⟩
              · induction d using Sym2.ind with
                | h x y =>
                  rw [Sym2.map_mk] at hd
                  rcases Sym2.eq_iff.1 hd with ⟨-, c⟩ | ⟨c, -⟩ <;> exact absurd c (by simp)
              · rcases Sym2.eq_iff.1 hk with ⟨c1, c2⟩ | ⟨c, -⟩
                · exact absurd ((Sum.inl_injective c1).symm.trans
                    (by rw [Sum.inr_injective c2])) hum
                · exact absurd c (by simp)
            · rcases (key _ _ h).2 with c | c
              exacts [absurd c hum, c.elim]
        · rw [Sym2.eq_swap]
          by_cases hvl : v = l.1
          · subst hvl
            rw [hpend]
            simp
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · simp only [edges, mem_union, mem_image, mem_compl] at h
              rcases h with ⟨d, -, hd⟩ | ⟨k, -, hk⟩
              · induction d using Sym2.ind with
                | h x y =>
                  rw [Sym2.map_mk] at hd
                  rcases Sym2.eq_iff.1 hd with ⟨-, c⟩ | ⟨c, -⟩ <;> exact absurd c (by simp)
              · rcases Sym2.eq_iff.1 hk with ⟨c1, c2⟩ | ⟨c, -⟩
                · exact absurd ((Sum.inl_injective c1).symm.trans
                    (by rw [Sum.inr_injective c2])) hvl
                · exact absurd c (by simp)
            · rcases (key _ _ h).2 with c | c
              exacts [absurd c hvl, c.elim]
        · refine ⟨fun h => ?_, fun h => (key _ _ h).2.elim False.elim False.elim⟩
          simp only [edges, mem_union, mem_image, mem_compl] at h
          rcases h with ⟨d, -, hd⟩ | ⟨k, -, hk⟩
          · induction d using Sym2.ind with
            | h x y =>
              rw [Sym2.map_mk] at hd
              rcases Sym2.eq_iff.1 hd with ⟨c, -⟩ | ⟨c, -⟩ <;> exact absurd c (by simp)
          · rcases Sym2.eq_iff.1 hk with ⟨c, -⟩ | ⟨c, -⟩ <;> exact absurd c (by simp)
  unfold subsetTypes
  refine Eq.trans (b := (((choices w Q).image fun p => edges w p.1 p.2).val.map
    fun S : Finset (Sym2 (V ⊕ Leaf w)) =>
      sizes (SimpleGraph.fromEdgeSet (S : Set (Sym2 (V ⊕ Leaf w)))))) ?_ ?_
  · rw [himg]
  · rw [image_val_of_injOn hinj, Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => sizes_edges w p.1 hw p.2

end Types

/-! ### Triangular binomial inversion -/

/-- Choosing `a` elements of `m` which avoid a fixed set of `n`, by inclusion and exclusion. -/
theorem sum_neg_one_choose (a : ℕ) : ∀ m n : ℕ, n ≤ m →
    ∑ j ∈ range (a + 1), (-1 : ℤ) ^ j * n.choose j * (m - j).choose (a - j) =
      (m - n).choose a := by
  intro m n
  induction n generalizing m a with
  | zero =>
    intro _
    rw [sum_range_succ']
    simp
  | succ n ih =>
    intro h
    cases a with
    | zero => simp
    | succ a =>
      have h1 := ih (a + 1) m (by omega)
      have h2 := ih a (m - 1) (by omega)
      have split : ∑ j ∈ range (a + 1 + 1),
            (-1 : ℤ) ^ j * (n + 1).choose j * (m - j).choose (a + 1 - j) =
          ∑ j ∈ range (a + 1 + 1), (-1 : ℤ) ^ j * n.choose j * (m - j).choose (a + 1 - j) -
          ∑ j ∈ range (a + 1), (-1 : ℤ) ^ j * n.choose j * (m - 1 - j).choose (a - j) := by
        rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℤ) ^ j * n.choose j *
          (m - j).choose (a + 1 - j))]
        have e : ∀ j ∈ range (a + 1),
            (-1 : ℤ) ^ (j + 1) * (n + 1).choose (j + 1) * (m - (j + 1)).choose (a + 1 - (j + 1)) =
            (-1 : ℤ) ^ (j + 1) * n.choose (j + 1) * (m - (j + 1)).choose (a + 1 - (j + 1)) -
              (-1 : ℤ) ^ j * n.choose j * (m - 1 - j).choose (a - j) := by
          intro j _
          rw [Nat.choose_succ_succ', show a + 1 - (j + 1) = a - j by omega,
            show m - (j + 1) = m - 1 - j by omega]
          push_cast
          ring
        rw [sum_congr rfl e, sum_sub_distrib]
        simp only [Nat.choose_zero_right]
        ring
      rw [split, h1, h2]
      have e : (m - n).choose (a + 1) =
          (m - (n + 1)).choose a + (m - (n + 1)).choose (a + 1) := by
        rw [show m - n = (m - (n + 1)) + 1 by omega, Nat.choose_succ_succ']
      rw [e, show m - 1 - n = m - (n + 1) by omega]
      push_cast
      ring

/-- The linear form in the new variables attached to the variable of weight `W` and `j` omitted
leaves. -/
noncomputable def change (c : ℕ) (p : ℕ × ℕ) : MvPolynomial (ℕ × ℕ) ℤ :=
  ∑ a ∈ range c, C (if p.2 ≤ a then (-1) ^ p.2 * ((p.1 - 1 - p.2).choose (a - p.2) : ℤ) else 0) *
    X (p.1, a)

/-- The linear form attached to a component of weight `W` and order `s`. -/
noncomputable def factor (c : ℕ) (p : ℕ × ℕ) : MvPolynomial (ℕ × ℕ) ℤ :=
  ∑ a ∈ range c, C (((p.2 - 1).choose a : ℤ)) * X (p.1, a)

/-- Summing over the omitted leaves of one component turns the change of variables into the
linear form of the component. -/
theorem sum_change {c W s L : ℕ} (hL : L + s = W) (hs : 0 < s) :
    ∑ j ∈ range (L + 1), (L.choose j : ℤ) • change c (W, j) = factor c (W, s) := by
  unfold change factor
  simp only [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have e : ∑ j ∈ range (L + 1),
      (L.choose j : ℤ) * (if j ≤ a then (-1) ^ j * ((W - 1 - j).choose (a - j) : ℤ) else 0) =
      ((s - 1).choose a : ℤ) := by
    have h := sum_neg_one_choose a (W - 1) L (by omega)
    rw [show W - 1 - L = s - 1 by omega] at h
    rw [← h]
    set f : ℕ → ℤ := fun j => (-1) ^ j * L.choose j * (W - 1 - j).choose (a - j) with hf
    have e1 : ∀ j, (L.choose j : ℤ) *
        (if j ≤ a then (-1) ^ j * ((W - 1 - j).choose (a - j) : ℤ) else 0) =
        if j ≤ a then f j else 0 := by
      intro j
      split_ifs <;> simp only [hf, mul_zero]
      ring
    simp only [e1]
    rw [← sum_filter]
    refine sum_subset (fun j hj => ?_) fun j hj hn => ?_
    · simp only [mem_filter, mem_range] at hj ⊢; omega
    · simp only [mem_filter, mem_range, not_and] at hj hn
      have : L < j := by
        by_contra hc
        exact hn (by omega) (by omega)
      simp [hf, Nat.choose_eq_zero_of_lt this]
  simp only [← e, map_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, mul_assoc, ← smul_eq_C_mul (a := (L.choose j : ℤ))]

/-- Every monomial of a product of changed variables has at least the total number of omitted
leaves as its total index. -/
theorem weight_support_change (c : ℕ) (k : Multiset (ℕ × ℕ)) :
    ∀ n ∈ (k.map (change c)).prod.support, (k.map Prod.snd).sum ≤ (n.toMultiset.map Prod.snd).sum := by
  induction k using Multiset.induction_on with
  | empty => simp
  | cons p k ih =>
    intro n hn
    rw [Multiset.map_cons, Multiset.prod_cons] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hn)
    have hx' : p.2 ≤ (x.toMultiset.map Prod.snd).sum := by
      obtain ⟨a, -, ha⟩ := mem_biUnion.1 (support_sum hx)
      rw [C_mul_X_eq_monomial] at ha
      split_ifs at ha with h
      · have := support_monomial_subset ha
        rw [mem_singleton] at this
        subst this
        simpa using h
      · simp at ha
    have := ih y hy
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, Multiset.map_add, Multiset.sum_add]
    omega

theorem coeff_factor_nonneg (c : ℕ) (P : Multiset (ℕ × ℕ)) :
    ∀ n, 0 ≤ (P.map (factor c)).prod.coeff n := by
  induction P using Multiset.induction_on with
  | empty =>
    intro n
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> norm_num
  | cons p P ih =>
    intro n
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul]
    refine sum_nonneg fun x _ => mul_nonneg ?_ (ih _)
    rw [factor, coeff_sum]
    refine sum_nonneg fun a _ => ?_
    rw [coeff_C_mul, coeff_X]
    split_ifs <;> simp

/-- The monomial of the shape `P`. -/
noncomputable def mono (P : Multiset (ℕ × ℕ)) : ℕ × ℕ →₀ ℕ :=
  Multiset.toFinsupp (P.map fun p => (p.1, p.2 - 1))

theorem coeff_mono_pos (c : ℕ) (P : Multiset (ℕ × ℕ)) (h : ∀ p ∈ P, 0 < p.2 ∧ p.2 ≤ c) :
    0 < (P.map (factor c)).prod.coeff (mono P) := by
  induction P using Multiset.induction_on with
  | empty => simp [mono]
  | cons p P ih =>
    have hp := h p (Multiset.mem_cons_self _ _)
    have ih := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have e : mono (p ::ₘ P) = Finsupp.single (p.1, p.2 - 1) 1 + mono P := by
      rw [mono, Multiset.map_cons, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, mono]
    rw [Multiset.map_cons, Multiset.prod_cons, e, coeff_mul]
    have hf : ∀ n, 0 ≤ (factor c p).coeff n := by
      intro n
      have := coeff_factor_nonneg c {p} n
      simpa using this
    refine sum_pos' (fun x _ => mul_nonneg (hf _) (coeff_factor_nonneg c P _))
      ⟨(Finsupp.single (p.1, p.2 - 1) 1, mono P), mem_antidiagonal.2 rfl, mul_pos ?_ ih⟩
    rw [factor, coeff_sum]
    refine sum_pos' (fun a _ => ?_) ⟨p.2 - 1, mem_range.2 (by omega), ?_⟩
    · rw [coeff_C_mul, coeff_X]
      split_ifs <;> simp
    · simp

theorem rel_of_coeff_ne_zero (c : ℕ) (P : Multiset (ℕ × ℕ)) :
    ∀ n : ℕ × ℕ →₀ ℕ, (P.map (factor c)).prod.coeff n ≠ 0 →
      Multiset.Rel (fun p q => p.1 = q.1 ∧ q.2 ≤ p.2 - 1) P n.toMultiset := by
  induction P using Multiset.induction_on with
  | empty =>
    intro n hn
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one] at hn
    split_ifs at hn with h
    · subst h
      rw [map_zero]
      exact Multiset.Rel.zero
    · exact absurd rfl hn
  | cons p P ih =>
    intro n hn
    rw [Multiset.map_cons, Multiset.prod_cons] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 hn))
    obtain ⟨a, -, ha⟩ := mem_biUnion.1 (support_sum hx)
    rw [C_mul_X_eq_monomial] at ha
    have h0 : ((p.2 - 1).choose a : ℤ) ≠ 0 := by
      intro e
      rw [e] at ha
      simp at ha
    have hle : a ≤ p.2 - 1 := by
      by_contra hc
      exact h0 (by exact_mod_cast Nat.choose_eq_zero_of_lt (by omega))
    have := support_monomial_subset ha
    rw [mem_singleton] at this
    subst this
    rw [map_add, Finsupp.toMultiset_single, one_nsmul, Multiset.singleton_add]
    exact Multiset.Rel.cons ⟨rfl, hle⟩ (ih y (mem_support_iff.1 hy))

theorem eq_of_rel_sum {P R : Multiset (ℕ × ℕ)}
    (h : Multiset.Rel (fun p q => p.1 = q.1 ∧ q.2 ≤ p.2) P R) :
    (R.map Prod.snd).sum ≤ (P.map Prod.snd).sum ∧
      ((P.map Prod.snd).sum ≤ (R.map Prod.snd).sum → P = R) := by
  induction h with
  | zero => simp
  | cons hab _ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨h1, h2⟩ := hab
    refine ⟨by omega, fun hle => ?_⟩
    have := ih.1
    rw [ih.2 (by omega), Prod.ext h1 (by omega : _ = _)]

/-- Among shapes of the same total order, the monomial of `R` occurs only in the product of `R`
itself. -/
theorem coeff_mono_eq_zero (c : ℕ) {P R : Multiset (ℕ × ℕ)} (hP : ∀ p ∈ P, 0 < p.2)
    (hR : ∀ p ∈ R, 0 < p.2) (hsum : (P.map Prod.snd).sum = (R.map Prod.snd).sum) (hne : P ≠ R) :
    (P.map (factor c)).prod.coeff (mono R) = 0 := by
  by_contra h
  have h1 := rel_of_coeff_ne_zero c P _ h
  rw [mono, Multiset.toFinsupp_toMultiset, Multiset.rel_map_right] at h1
  refine hne ((eq_of_rel_sum (h1.mono fun p hp q hq hpq => ?_)).2 hsum.le)
  have := hP p hp
  have := hR q hq
  obtain ⟨a, b⟩ := hpq
  exact ⟨a, by simp only at b; omega⟩

/-! ### The inversion -/

section Inversion

variable [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]

/-- All (weight, omitted) records. -/
noncomputable def keys : Multiset (Multiset (ℕ × ℕ)) :=
  (choices w Q).val.map fun p => key w p.1 p.2

/-- Summing over the omitted leaves. -/
theorem sum_omitted_change (hw : ∀ v, 2 ≤ w v) (F : Finset (Sym2 V)) (c : ℕ) :
    ∑ O : Finset (Leaf w), ((key w F O).map (change c)).prod =
      ((shape w F).map (factor c)).prod := by
  classical
  let e : Leaf w ≃ Σ C : (H F).ConnectedComponent,
      {l : Leaf w // (H F).connectedComponentMk l.1 = C} :=
    (Equiv.sigmaFiberEquiv fun l : Leaf w => (H F).connectedComponentMk l.1).symm
  let E : Finset (Leaf w) ≃ ((C : (H F).ConnectedComponent) →
      Finset {l : Leaf w // (H F).connectedComponentMk l.1 = C}) :=
    { toFun := fun O C => O.subtype fun l => (H F).connectedComponentMk l.1 = C
      invFun := fun g => univ.filter fun l =>
        (⟨l, rfl⟩ : {m : Leaf w // (H F).connectedComponentMk m.1 =
          (H F).connectedComponentMk l.1}) ∈ g ((H F).connectedComponentMk l.1)
      left_inv := fun O => by
        ext l
        simp
      right_inv := fun g => by
        funext C
        ext ⟨l, hl⟩
        subst hl
        simp }
  have hsize : ∀ (O : Finset (Leaf w)) (C : (H F).ConnectedComponent),
      omitted w F O C = (E O C).card := by
    intro O C
    change _ = (O.subtype _).card
    rw [card_subtype]
    rfl
  have h1 : ∀ O : Finset (Leaf w), ((key w F O).map (change c)).prod =
      ∏ C, change c (weight w F C, (E O C).card) := by
    intro O
    rw [key, Multiset.map_map, prod_eq_multiset_prod]
    exact congrArg _ (Multiset.map_congr rfl fun C _ => by simp [hsize])
  have h2 : ((shape w F).map (factor c)).prod = ∏ C, factor c (weight w F C, order F C) := by
    rw [shape, Multiset.map_map, prod_eq_multiset_prod]
    rfl
  rw [sum_congr rfl fun O _ => h1 O, h2,
    Equiv.sum_comp E fun g => ∏ C, change c (weight w F C, (g C).card),
    ← Fintype.prod_sum fun (C : (H F).ConnectedComponent)
      (g : Finset {l : Leaf w // (H F).connectedComponentMk l.1 = C}) =>
        change c (weight w F C, g.card)]
  refine prod_congr rfl fun C _ => ?_
  have hc : Fintype.card {l : Leaf w // (H F).connectedComponentMk l.1 = C} + order F C =
      weight w F C := by
    rw [Fintype.card_subtype]
    exact card_leaves w F hw C
  rw [← sum_change hc (order_pos F C), ← powerset_univ,
    sum_powerset_apply_card (fun j => change c (weight w F C, j)), card_univ]
  exact sum_congr rfl fun j _ => (natCast_zsmul _ _).symm

/-- The records of total at most `c - 1` determine the shapes. -/
theorem sum_shapes (hw : ∀ v, 2 ≤ w v) (c : ℕ) :
    (Q.edgeFinset.powerset.val.map fun F => ((shape w F).map (factor c)).prod).sum =
      ((keys w Q).map fun k => (k.map (change c)).prod).sum := by
  classical
  have : ((keys w Q).map fun k => (k.map (change c)).prod).sum =
      ∑ p ∈ choices w Q, ((key w p.1 p.2).map (change c)).prod := by
    rw [keys, Multiset.map_map]
    rfl
  rw [this, choices, sum_product]
  exact (sum_congr rfl fun F _ => sum_omitted_change w hw F c).symm

theorem coeff_sum_shapes (hw : ∀ v, 2 ≤ w v) (c : ℕ) (n : ℕ × ℕ →₀ ℕ) (B : ℕ)
    (hn : (n.toMultiset.map Prod.snd).sum ≤ B) :
    (Q.edgeFinset.powerset.val.map fun F => ((shape w F).map (factor c)).prod).sum.coeff n =
      (((keys w Q).filter fun k => (k.map Prod.snd).sum ≤ B).map
        fun k => (k.map (change c)).prod.coeff n).sum := by
  classical
  have h : ∀ s : Multiset (MvPolynomial (ℕ × ℕ) ℤ),
      s.sum.coeff n = (s.map fun p => p.coeff n).sum := fun s =>
    map_multiset_sum (coeffAddMonoidHom n) s
  rw [sum_shapes w Q hw, h, Multiset.map_map]
  conv_lhs => rw [← Multiset.filter_add_not (fun k => (k.map Prod.snd).sum ≤ B) (keys w Q)]
  rw [Multiset.map_add, Multiset.sum_add]
  refine Eq.trans (add_eq_left.2 (Multiset.sum_eq_zero fun x hx => ?_)) rfl
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
  by_contra hc
  have := weight_support_change c k n (mem_support_iff.2 hc)
  exact (Multiset.mem_filter.1 hk).2 (this.trans hn)

end Inversion

/-! ### Reading the records from the component sizes -/

section Decode

variable [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]

/-- The component sizes determined by a record. -/
def typeOf (k : Multiset (ℕ × ℕ)) : Multiset ℕ :=
  Multiset.replicate (k.map Prod.snd).sum 1 + k.map fun q => q.1 - q.2

omit [DecidableEq V] in
theorem sum_key_snd (F : Finset (Sym2 V)) (O : Finset (Leaf w)) :
    ((key w F O).map Prod.snd).sum = O.card := by
  rw [key, Multiset.map_map, ← sum_omitted w F O]
  rfl

theorem subsetTypes_eq (hw : ∀ v, 2 ≤ w v) :
    subsetTypes (corona w Q) = (keys w Q).map typeOf := by
  rw [subsetTypes_corona w Q hw, keys, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp [typeOf, sum_key_snd]

omit [DecidableEq V] in
theorem key_mem (hw : ∀ v, 2 ≤ w v) {d : ℕ} (hd : ∀ v, d ∣ w v) {k : Multiset (ℕ × ℕ)}
    (hk : k ∈ keys w Q) : ∀ q ∈ k, d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (k.map Prod.snd).sum := by
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hk
  intro q hq
  refine ⟨?_, ?_, Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hq)⟩
  all_goals obtain ⟨C, -, rfl⟩ := Multiset.mem_map.1 hq
  · exact dvd_weight w _ hd C
  · have := two_mul_order_le w _ hw C
    have := order_pos _ C
    dsimp only
    omega

/-- A record with few omitted leaves is determined by its component sizes. -/
theorem typeOf_injective {d : ℕ} {k k' : Multiset (ℕ × ℕ)}
    (hk : ∀ q ∈ k, d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (k.map Prod.snd).sum)
    (hk' : ∀ q ∈ k', d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (k'.map Prod.snd).sum)
    (hsmall : (k.map Prod.snd).sum + 2 ≤ d) (e : typeOf k' = typeOf k) : k' = k := by
  have big : ∀ m : Multiset (ℕ × ℕ),
      (∀ q ∈ m, d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (m.map Prod.snd).sum) →
      (m.map Prod.snd).sum + 2 ≤ d → (typeOf m).count 1 = (m.map Prod.snd).sum ∧
        (typeOf m).filter (fun u => u ≠ 1) = m.map fun q => q.1 - q.2 := by
    intro m hm hs
    have h2 : ∀ u ∈ m.map (fun q => q.1 - q.2), 2 ≤ u := by
      intro u hu
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hu
      obtain ⟨h1, h2, h3⟩ := hm q hq
      have := Nat.le_of_dvd h2 h1
      omega
    constructor
    · rw [typeOf, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem (fun c => by have := h2 1 c; omega), add_zero]
    · rw [typeOf, Multiset.filter_add,
        Multiset.filter_eq_nil.2 (fun a ha => by simp [Multiset.eq_of_mem_replicate ha]),
        zero_add, Multiset.filter_eq_self.2 fun u hu => by have := h2 u hu; omega]
  obtain ⟨c1, f1⟩ := big k hk hsmall
  have hle : (k'.map Prod.snd).sum ≤ (k.map Prod.snd).sum := by
    rw [← c1, ← e, typeOf, Multiset.count_add, Multiset.count_replicate_self]
    exact Nat.le_add_right _ _
  obtain ⟨c2, f2⟩ := big k' hk' (by omega)
  rw [e, f1] at f2
  -- decode weight and omitted leaves from each size
  let dec : ℕ → ℕ × ℕ := fun u => (d * ((u + d - 1) / d), d * ((u + d - 1) / d) - u)
  have hdec : ∀ m : Multiset (ℕ × ℕ),
      (∀ q ∈ m, d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (m.map Prod.snd).sum) →
      (m.map Prod.snd).sum + 2 ≤ d → (m.map fun q => q.1 - q.2).map dec = m := by
    intro m hm hs
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id m]
    refine Multiset.map_congr rfl fun q hq => ?_
    obtain ⟨⟨t, ht⟩, h2, h3⟩ := hm q hq
    have hd0 : 0 < d := by omega
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have hge : d ≤ q.1 := by rw [ht]; exact Nat.le_mul_of_pos_right d htpos
    have hq2 : q.2 + 2 ≤ d := by omega
    have key : (q.1 - q.2 + d - 1) / d = t := by
      rw [show q.1 - q.2 + d - 1 = d * t + (d - 1 - q.2) by omega, Nat.mul_add_div hd0,
        Nat.div_eq_of_lt (by omega), add_zero]
    have : d * t = q.1 := ht.symm
    simp only [Function.comp_apply, dec, key, this, id_eq]
    exact Prod.ext rfl (by simp only; omega)
  rw [← hdec k' hk' (by omega), ← f2, hdec k hk hsmall]

end Decode

/-! ### The theorem -/

section Main

variable {V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  (Q : SimpleGraph V) [DecidableRel Q.Adj] (Q' : SimpleGraph V') [DecidableRel Q'.Adj]
  (w' : V' → ℕ)

omit [DecidableEq V] in
theorem coreProfile_eq : coreProfile w Q = Q.edgeFinset.powerset.val.map fun F => shape w F := by
  classical
  unfold coreProfile
  refine Multiset.map_congr (by congr!) fun F _ => ?_
  unfold shape weight order verts
  congr!

set_option maxHeartbeats 1000000 in
/-- The component sizes determine the number of core vertices and the multiset of weights. -/
theorem weights_eq (hw : ∀ v, 2 ≤ w v) (hw' : ∀ v, 2 ≤ w' v)
    (h : subsetTypes (corona w Q) = subsetTypes (corona w' Q')) :
    Fintype.card V = Fintype.card V' ∧ (univ.val.map w : Multiset ℕ) = univ.val.map w' := by
  classical
  have hkey : ∀ {U U' : Type u} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
      (R : SimpleGraph U) [DecidableRel R.Adj] (R' : SimpleGraph U') [DecidableRel R'.Adj]
      (u : U → ℕ) (u' : U' → ℕ), (∀ v, 2 ≤ u v) → (∀ v, 2 ≤ u' v) →
      subsetTypes (corona u R) = subsetTypes (corona u' R') →
      ∃ F : Finset (Sym2 U'), (univ.val.map u : Multiset ℕ) =
        (univ : Finset (H F).ConnectedComponent).val.map (weight u' F) := by
    intro U U' _ _ _ _ R _ R' _ u u' hu hu' e
    have h0 : (univ.val.map u : Multiset ℕ) ∈ subsetTypes (corona u R) := by
      rw [subsetTypes_corona u R hu]
      refine Multiset.mem_map.2 ⟨(∅, ∅), ?_, ?_⟩
      · exact (mem_choices u R _).2 (empty_subset _)
      · rw [card_empty, Multiset.replicate_zero, zero_add, key, Multiset.map_map]
        have hinj : Function.Injective (H (∅ : Finset (Sym2 U))).connectedComponentMk := by
          intro a b hab
          have := SimpleGraph.ConnectedComponent.exact hab
          rwa [show H (∅ : Finset (Sym2 U)) = ⊥ by simp [H], SimpleGraph.reachable_bot] at this
        have himg : (univ : Finset U).map ⟨_, hinj⟩ = univ := by
          ext c
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h v => simp
        rw [← himg, map_val, Multiset.map_map]
        refine Multiset.map_congr rfl fun v _ => ?_
        have : verts ∅ ((H (∅ : Finset (Sym2 U))).connectedComponentMk v) = {v} := by
          ext a
          simp [verts, hinj.eq_iff]
        simp [weight, omitted, this]
    rw [e, subsetTypes_corona u' R' hu'] at h0
    obtain ⟨⟨F, O⟩, -, hp⟩ := Multiset.mem_map.1 h0
    have hO : O = ∅ := by
      by_contra hne
      have : 1 ∈ univ.val.map u := by
        rw [← hp]
        refine Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨?_, rfl⟩))
        exact card_ne_zero.2 (nonempty_iff_ne_empty.2 hne)
      obtain ⟨v, -, hv⟩ := Multiset.mem_map.1 this
      have := hu v
      omega
    subst hO
    refine ⟨F, ?_⟩
    rw [← hp, card_empty, Multiset.replicate_zero, zero_add, _root_.StanleyCoreProfile.key,
      Multiset.map_map]
    exact Multiset.map_congr rfl fun C _ => by simp [omitted]
  have le : ∀ {U : Type u} [Fintype U] [DecidableEq U] (F : Finset (Sym2 U)),
      Fintype.card (H F).ConnectedComponent ≤ Fintype.card U := fun F =>
    Fintype.card_le_of_surjective _ Quot.mk_surjective
  obtain ⟨F, hF⟩ := hkey Q Q' w w' hw hw' h
  obtain ⟨F', hF'⟩ := hkey Q' Q w' w hw' hw h.symm
  have c1 := congrArg Multiset.card hF
  have c2 := congrArg Multiset.card hF'
  simp only [Multiset.card_map, card_val, card_univ] at c1 c2
  have l1 := le F
  have l2 := le F'
  refine ⟨by omega, ?_⟩
  have hbij : Function.Bijective (H F).connectedComponentMk :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨Quot.mk_surjective, by omega⟩
  rw [hF]
  have himg : (univ : Finset V').map ⟨_, hbij.1⟩ = univ := by
    ext c
    obtain ⟨v, hv⟩ := hbij.2 c
    simp [← hv]
  rw [← himg, map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  have : verts F ((H F).connectedComponentMk v) = {v} := by
    ext a
    simp [verts, hbij.1.eq_iff]
  simp [weight, this]

/-- **The component sizes of the tree determine the joint cut profile of its core**, when all
weights are multiples of a common `d` larger than the number of core vertices. -/
theorem joint_profile (hw : ∀ v, 2 ≤ w v) (hw' : ∀ v, 2 ≤ w' v) {d : ℕ} (hd : ∀ v, d ∣ w v)
    (hcard : Fintype.card V + 1 ≤ d)
    (h : subsetTypes (corona w Q) = subsetTypes (corona w' Q')) :
    coreProfile w Q = coreProfile w' Q' := by
  classical
  obtain ⟨hc, hweights⟩ := weights_eq w Q Q' w' hw hw' h
  have hd' : ∀ v, d ∣ w' v := by
    intro v
    have : w' v ∈ univ.val.map w := by
      rw [hweights]; exact Multiset.mem_map_of_mem _ (mem_univ v)
    obtain ⟨u, -, hu⟩ := Multiset.mem_map.1 this
    exact hu ▸ hd u
  set c := Fintype.card V with hcV
  have hd0 : 0 < d := by omega
  -- the records with few omitted leaves agree
  have hlow : (keys w Q).filter (fun k => (k.map Prod.snd).sum ≤ c - 1) =
      (keys w' Q').filter (fun k => (k.map Prod.snd).sum ≤ c - 1) := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · -- the empty core
      have : ∀ {U : Type u} [Fintype U] [DecidableEq U] (R : SimpleGraph U) [DecidableRel R.Adj]
          (u : U → ℕ), Fintype.card U = 0 → keys u R = {0} := by
        intro U _ _ R _ u hU
        have : IsEmpty U := Fintype.card_eq_zero_iff.1 hU
        have hL : IsEmpty (Leaf u) := ⟨fun l => this.elim l.1⟩
        have hR : R.edgeFinset = ∅ := by
          ext e
          induction e using Sym2.ind with
          | h x y => exact (IsEmpty.false x).elim
        have hch : choices u R = {(∅, ∅)} := by
          rw [choices, hR, powerset_empty, univ_unique, singleton_product_singleton]
          congr
        have hk : key u ∅ ∅ = 0 := by
          have : IsEmpty (H (∅ : Finset (Sym2 U))).ConnectedComponent :=
            ⟨fun C => by
              induction C using SimpleGraph.ConnectedComponent.ind with
              | h x => exact (IsEmpty.false x).elim⟩
          rw [key, univ_eq_empty]; rfl
        rw [keys, hch, singleton_val, Multiset.map_singleton, hk]
      rw [this Q w (by omega), this Q' w' (by omega)]
    · have count : ∀ {U : Type u} [Fintype U] [DecidableEq U] (R : SimpleGraph U)
          [DecidableRel R.Adj] (u : U → ℕ), (∀ v, 2 ≤ u v) → (∀ v, d ∣ u v) →
          ∀ k : Multiset (ℕ × ℕ), (k.map Prod.snd).sum ≤ c - 1 →
          (∀ q ∈ k, d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (k.map Prod.snd).sum) →
          (keys u R).count k = (subsetTypes (corona u R)).count (typeOf k) := by
        intro U _ _ R _ u hu hdu k hk hkm
        rw [subsetTypes_eq u R hu, Multiset.count_map, Multiset.count_eq_card_filter_eq]
        congr 1
        refine Multiset.filter_congr fun k' hk' => ⟨fun e => by rw [e], fun e => ?_⟩
        exact (typeOf_injective hkm (key_mem u R hu hdu hk') (by omega) e.symm).symm
      ext k
      simp only [Multiset.count_filter]
      split_ifs with hk
      swap
      · rfl
      by_cases hkm : ∀ q ∈ k, d ∣ q.1 ∧ 0 < q.1 ∧ q.2 ≤ (k.map Prod.snd).sum
      · rw [count Q w hw hd k hk hkm, count Q' w' hw' hd' k hk hkm, h]
      · rw [Multiset.count_eq_zero_of_notMem fun c => hkm (key_mem w Q hw hd c),
          Multiset.count_eq_zero_of_notMem fun c => hkm (key_mem w' Q' hw' hd' c)]
  -- the shapes
  have shapes : ∀ {U : Type u} [Fintype U] [DecidableEq U] (u : U → ℕ) (F : Finset (Sym2 U)),
      (∀ p ∈ shape u F, 0 < p.2 ∧ p.2 ≤ Fintype.card U) ∧
        ((shape u F).map Prod.snd).sum = Fintype.card U := by
    intro U _ _ u F
    constructor
    · intro p hp
      obtain ⟨C, -, rfl⟩ := Multiset.mem_map.1 hp
      exact ⟨order_pos F C, order_le F C⟩
    · rw [shape, Multiset.map_map, ← sum_order F]
      rfl
  have count : ∀ R : Multiset (ℕ × ℕ), (∀ p ∈ R, 0 < p.2 ∧ p.2 ≤ c) →
      (R.map Prod.snd).sum = c →
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj]
        (u : U → ℕ), Fintype.card U = c →
      (G.edgeFinset.powerset.val.map fun F => ((shape u F).map (factor c)).prod).sum.coeff
          (mono R) =
        (coreProfile u G).count R * (R.map (factor c)).prod.coeff (mono R) := by
    intro R hR hRs U _ _ G _ u hU
    rw [coreProfile_eq u G]
    induction G.edgeFinset.powerset.val using Multiset.induction_on with
    | empty => simp
    | cons F s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.map_cons,
        Multiset.count_cons]
      by_cases e : R = shape u F
      · rw [ite_eq_left e, ← e]
        push_cast
        ring
      · rw [ite_eq_right e, add_zero, coeff_mono_eq_zero c
          (fun p hp => ((shapes u F).1 p hp).1) (fun p hp => (hR p hp).1)
          (by rw [(shapes u F).2, hRs, hU]) (Ne.symm e), zero_add]
  ext R
  by_cases hR : (∀ p ∈ R, 0 < p.2 ∧ p.2 ≤ c) ∧ (R.map Prod.snd).sum = c
  swap
  · have none : ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
        [DecidableRel G.Adj] (u : U → ℕ), Fintype.card U = c → (coreProfile u G).count R = 0 := by
      intro U _ _ G _ u hU
      rw [coreProfile_eq u G, Multiset.count_eq_zero]
      intro hm
      obtain ⟨F, -, rfl⟩ := Multiset.mem_map.1 hm
      exact hR ⟨hU ▸ (shapes u F).1, hU ▸ (shapes u F).2⟩
    rw [none Q w hcV.symm, none Q' w' hc.symm]
  obtain ⟨hRp, hRs⟩ := hR
  have hdeg : ((mono R).toMultiset.map Prod.snd).sum ≤ c - 1 := by
    rw [mono, Multiset.toFinsupp_toMultiset, Multiset.map_map]
    rcases Multiset.empty_or_exists_mem R with h0 | ⟨p, hp⟩
    · simp [h0]
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
    have le : (t.map fun q => q.2 - 1).sum ≤ (t.map Prod.snd).sum :=
      Multiset.sum_map_le_sum_map _ _ fun q _ => Nat.sub_le _ _
    have := (hRp p (Multiset.mem_cons_self _ _)).1
    rw [Multiset.map_cons, Multiset.sum_cons] at hRs
    rw [Multiset.map_cons, Multiset.sum_cons]
    change p.2 - 1 + (t.map fun q => q.2 - 1).sum ≤ c - 1
    omega
  have e1 := count R hRp hRs Q w hcV.symm
  have e2 := count R hRp hRs Q' w' hc.symm
  rw [coeff_sum_shapes w Q hw c _ _ hdeg, hlow, ← coeff_sum_shapes w' Q' hw' c _ _ hdeg, e2] at e1
  have pos := coeff_mono_pos c R hRp
  exact_mod_cast (mul_right_cancel₀ pos.ne' e1).symm

end Main

end StanleyCoreProfile
