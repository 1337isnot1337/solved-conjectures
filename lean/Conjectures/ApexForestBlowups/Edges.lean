import Conjectures.PathwidthFourBlowups

/-!
# Graphs without a clique minor have few edges

`isMinor_of_arcs` is Mader's theorem in a weak quantitative form: a graph with `n ≥ 1` vertices and at least
`2 ^ h * n` ordered pairs of adjacent vertices has a `K_h` minor. `ncard_edgeSet_le` is the resulting bound
for the number of edges.
-/

namespace ApexForestBlowups

open Finset
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

/-- The number of ordered pairs of adjacent vertices, that is, twice the number of edges. -/
noncomputable def arcs {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter fun p : V × V => G.Adj p.1 p.2).card

lemma arcs_eq_sum {V : Type u} [Fintype V] (G : SimpleGraph V) :
    arcs G = ∑ v, (univ.filter fun x => G.Adj v x).card := by
  unfold arcs
  rw [card_filter, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun v _ => (card_filter _ _).symm

lemma arcs_eq {V : Type u} [Fintype V] (G : SimpleGraph V) : arcs G = 2 * G.edgeSet.ncard := by
  rw [arcs_eq_sum, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

/-- The graph `G` with the edge `uv` contracted to `u`. -/
def contract {V : Type u} (G : SimpleGraph V) (u v : V) : SimpleGraph {x : V // x ≠ v} where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ (a.1 = u ∧ G.Adj v b) ∨ (b.1 = u ∧ G.Adj v a))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma isMinor_contract {V : Type u} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsMinor (contract G u v) G := by
  have hpair : Conn G ({u, v} : Set V) := by
    rw [Set.insert_eq]
    exact (conn_singleton u).union (conn_singleton v) ⟨u, rfl, v, rfl, .inr huv⟩
  refine ⟨fun a => if a.1 = u then {u, v} else {a.1}, fun a => ?_, fun a b hab => ?_,
    fun a b hab => ?_⟩
  · change Conn G (if a.1 = u then {u, v} else {a.1})
    split_ifs
    exacts [hpair, conn_singleton _]
  · have h1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have h2 := a.2
    have h3 := b.2
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) h1
    · exact Set.disjoint_singleton_right.2 (by simp [hb, h3])
    · exact Set.disjoint_singleton_left.2 (by simp [ha, h2])
    · exact Set.disjoint_singleton.2 h1
  · have h1 : ∀ x : {x : V // x ≠ v}, x.1 ∈ (if x.1 = u then {u, v} else {x.1} : Set V) := fun x => by
      split_ifs with h
      · exact .inl h
      · rfl
    have h2 : ∀ x : {x : V // x ≠ v}, x.1 = u → v ∈ (if x.1 = u then {u, v} else {x.1} : Set V) :=
      fun x h => by rw [ite_eq_left h]; exact .inr rfl
    rcases hab.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨a, h1 a, b, h1 b, h⟩
    · exact ⟨v, h2 a h, b, h1 b, h'⟩
    · exact ⟨a, h1 a, v, h2 b h, h'.symm⟩

/-- Contracting an edge loses few edges if its ends have few common neighbours. -/
lemma arcs_le_contract {V : Type u} [Fintype V] {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    arcs G ≤ arcs (contract G u v) + 2 * ((univ.filter fun x => G.Adj u x ∧ G.Adj v x).card + 1) := by
  let N := univ.filter fun x => G.Adj u x ∧ G.Adj v x
  let D := univ.filter fun p : V × V => G.Adj p.1 p.2
  let W : Finset (V × V) := (insert u N).image (fun x => (v, x)) ∪ (insert u N).image (fun x => (x, v))
  have hW : W.card ≤ 2 * (N.card + 1) := by
    have h1 := card_union_le ((insert u N).image (fun x => (v, x))) ((insert u N).image (fun x => (x, v)))
    have h2 := card_image_le (s := insert u N) (f := fun x => (v, x))
    have h3 := card_image_le (s := insert u N) (f := fun x => (x, v))
    have h4 := card_insert_le u N
    change (_ ∪ _ : Finset (V × V)).card ≤ _
    omega
  have huv' : u ≠ v := huv.ne
  let φ : V × V → {x : V // x ≠ v} × {x : V // x ≠ v} := fun p =>
    (if h : p.1 = v then ⟨u, huv'⟩ else ⟨p.1, h⟩, if h : p.2 = v then ⟨u, huv'⟩ else ⟨p.2, h⟩)
  have key : (D \ W).card ≤ arcs (contract G u v) := by
    refine card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_coe.1 hp)
      have h1 : G.Adj a b := (mem_filter.1 h1).2
      simp only [W, N, mem_union, mem_image, mem_insert, mem_filter, mem_univ, true_and, not_or,
        Prod.mk.injEq, not_exists, not_and] at h2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := h1.ne'
        have hbu : b ≠ u := fun h => h2.1 b (.inl h) rfl rfl
        simp only [φ, dite_true, hb, dite_false]
        exact ⟨fun h => hbu (congrArg Subtype.val h).symm, .inr (.inl ⟨rfl, h1⟩)⟩
      · by_cases hb : b = v
        · subst hb
          have hau : a ≠ u := fun h => h2.2 a (.inl h) rfl rfl
          simp only [φ, dite_true, ha, dite_false]
          exact ⟨fun h => hau (congrArg Subtype.val h), .inr (.inr ⟨rfl, h1.symm⟩)⟩
        · simp only [φ, ha, hb, dite_false]
          exact ⟨fun h => h1.ne (congrArg Subtype.val h), .inl h1⟩
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_coe.1 hp)
      obtain ⟨h1', h2'⟩ := mem_sdiff.1 (mem_coe.1 hp')
      have h1 : G.Adj a b := (mem_filter.1 h1).2
      have h1' : G.Adj a' b' := (mem_filter.1 h1').2
      simp only [W, N, mem_union, mem_image, mem_insert, mem_filter, mem_univ, true_and, not_or,
        Prod.mk.injEq, not_exists, not_and] at h2 h2'
      have e1 := congrArg (fun p => p.1.1) he
      have e2 := congrArg (fun p => p.2.1) he
      have s1 := h1.symm
      have s1' := h1'.symm
      have n1 := h1.ne
      have n1' := h1'.ne
      simp only [φ] at e1 e2
      by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases ha' : a' = v <;> by_cases hb' : b' = v <;>
        simp only [ha, hb, ha', hb', dite_true, dite_false] at e1 e2 <;> grind
  have h1 := card_le_card_sdiff_add_card (s := D) (t := W)
  change D.card ≤ _ + 2 * (N.card + 1)
  omega

/-- **Mader's theorem**, with a weak constant. -/
theorem isMinor_of_arcs (h : ℕ) : ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 0 < n → 2 ^ h * n ≤ arcs G → IsMinor (⊤ : SimpleGraph (Fin h)) G := by
  induction h with
  | zero =>
    exact fun _ _ _ _ _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ h ih =>
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
    | succ n ihn =>
      intro V _ G hV _ hG
      by_cases hc : ∃ u v, G.Adj u v ∧ (univ.filter fun x => G.Adj u x ∧ G.Adj v x).card < 2 ^ h
      · obtain ⟨u, v, huv, hc⟩ := hc
        have h1 := arcs_le_contract huv
        have h2 : Fintype.card {x : V // x ≠ v} = n := by
          rw [Fintype.card_subtype_compl, hV, Fintype.card_subtype_eq]; rfl
        have h3 : 0 < n := h2 ▸ Fintype.card_pos_iff.2 ⟨⟨u, huv.ne⟩⟩
        refine isMinor_trans (ihn (contract G u v) h2 h3 ?_) (isMinor_contract huv)
        rw [mul_add, pow_succ] at hG
        rw [pow_succ]
        omega
      push Not at hc
      obtain ⟨v, x, hvx⟩ : ∃ v x, G.Adj v x := by
        by_contra! h0
        have h1 : arcs G = 0 := by
          unfold arcs
          rw [card_eq_zero]
          exact filter_eq_empty_iff.2 fun p _ => h0 _ _
        have h2 : 0 < 2 ^ (h + 1) * (n + 1) := by positivity
        omega
      let N : Set V := {x | G.Adj v x}
      obtain ⟨B, hB⟩ := ih (Fintype.card N) (G.induce N) rfl (Fintype.card_pos_iff.2 ⟨⟨x, hvx⟩⟩) (by
        rw [arcs_eq_sum, mul_comm, ← smul_eq_mul, ← card_univ]
        refine card_nsmul_le_sum _ _ _ fun y _ => (hc v y y.2).trans ?_
        rw [← card_map (Function.Embedding.subtype (· ∈ N))]
        refine card_le_card fun z hz => ?_
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
        exact mem_map.2 ⟨⟨z, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩)
      have hB' := hB.image (SimpleGraph.Embedding.induce N).toHom Subtype.val_injective
      have hv : ∀ i, v ∉ (SimpleGraph.Embedding.induce (G := G) N).toHom '' B i := by
        rintro i ⟨y, -, hy⟩
        exact G.loopless.irrefl v (show G.Adj v v from by
          have := y.2
          rwa [show y.1 = v from hy] at this)
      have ht : ∀ i, ∃ y ∈ (SimpleGraph.Embedding.induce (G := G) N).toHom '' B i, G.Adj v y := fun i => by
        obtain ⟨y, hy⟩ := (hB.connected i).nonempty
        exact ⟨_, ⟨y, hy, rfl⟩, y.2⟩
      refine ⟨Fin.cons {v} fun i => (SimpleGraph.Embedding.induce (G := G) N).toHom '' B i,
        fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
      · induction i using Fin.cases with
        | zero => exact conn_singleton v
        | succ i => exact hB'.connected i
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact Set.disjoint_singleton_left.2 (hv j)
        | succ i =>
          induction j using Fin.cases with
          | zero => exact Set.disjoint_singleton_right.2 (hv i)
          | succ j => exact hB'.disjoint i j fun h => hij (congrArg _ h)
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij.ne
          | succ j => obtain ⟨y, hy, h⟩ := ht j; exact ⟨v, rfl, y, hy, h⟩
        | succ i =>
          induction j using Fin.cases with
          | zero => obtain ⟨y, hy, h⟩ := ht i; exact ⟨y, hy, v, rfl, h.symm⟩
          | succ j => exact hB'.edge i j fun h => hij.ne (congrArg _ h)

/-- A graph with `n` vertices and without a `K_h` minor has at most `2 ^ h * n / 2` edges. -/
theorem ncard_edgeSet_le {h : ℕ} {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : NoMinor h G) :
    (G.edgeSet.ncard : ℝ) ≤ 2 ^ h * Fintype.card V / 2 := by
  have h1 : arcs G ≤ 2 ^ h * Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · have := Fintype.card_eq_zero_iff.1 h0
      unfold arcs
      rw [univ_eq_empty, filter_empty, card_empty]
      exact Nat.zero_le _
    · by_contra hlt
      exact hG (isMinor_of_arcs h _ G rfl h0 (not_le.1 hlt).le)
  rw [arcs_eq] at h1
  have h2 : (2 : ℝ) * G.edgeSet.ncard ≤ 2 ^ h * Fintype.card V := by exact_mod_cast h1
  linarith

end ApexForestBlowups
