import Conjectures.BallTouchingBlowups.Core
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Classes of graphs with cuts

`HasCuts 𝒢 p` is the definition in Section 1 of the written proof, and
`HasCuts.exists_treePartition` is Theorem 2. `HasCuts.exists_blowup` is the form with an apex-forest.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

universe u

/-- Property (P) of a finite graph. The interval of the vertex `v` is `[a v, b v]`. -/
def PropertyP {V : Type u} [Fintype V] (G : SimpleGraph V) (p A A₀ σ : ℝ) : Prop :=
  ∀ ν : V → ℝ, (∀ v, 0 ≤ ν v) → (∀ v, ν v < (∑ u, ν u) / A₀) →
    ∃ a b : V → ℝ, (∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ 1) ∧
      (∀ u v, G.Adj u v → (Set.Icc (a u) (b u) ∩ Set.Icc (a v) (b v)).Nonempty) ∧
      ∑ v, (b v - a v) ^ p ≤ A ^ p ∧
      σ * ∑ v, ν v ≤ ∑ v with 0 ∈ Set.Icc (a v) (b v), ν v ∧
      σ * ∑ v, ν v ≤ ∑ v with 1 ∈ Set.Icc (a v) (b v), ν v

/-- The class `𝒢` of graphs has cuts of exponent `p`. -/
def HasCuts (𝒢 : ∀ V : Type u, SimpleGraph V → Prop) (p : ℝ) : Prop :=
  (∀ (V : Type u) (G : SimpleGraph V), 𝒢 V G → ∀ s : Set V, 𝒢 s (G.induce s)) ∧
  (∃ e₀ : ℝ, 1 ≤ e₀ ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), 𝒢 V G →
    (G.edgeSet.ncard : ℝ) ≤ e₀ * Fintype.card V / 2) ∧
  ∃ A A₀ σ : ℝ, 1 ≤ A ∧ 1 ≤ A₀ ∧ 0 < σ ∧ σ ≤ 1 / 2 ∧
    ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V), 𝒢 V G → PropertyP G p A A₀ σ

/-- An apex-forest is a graph that becomes a forest when one vertex is deleted. -/
def ApexForest {q : ℕ} (H : SimpleGraph (Fin q)) : Prop :=
  ∃ a : Fin q, (H.induce {i | i ≠ a}).IsAcyclic

lemma HasCuts.cutProperty {𝒢 : ∀ V : Type u, SimpleGraph V → Prop} {p A A₀ σ : ℝ}
    (h1 : ∀ (V : Type u) (G : SimpleGraph V), 𝒢 V G → ∀ s : Set V, 𝒢 s (G.induce s)) (hA : 1 ≤ A)
    (h2 : ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V), 𝒢 V G → PropertyP G p A A₀ σ)
    {V : Type u} {G : SimpleGraph V} (hG : 𝒢 V G) : CutProperty G p A A₀ σ := by
  intro U ν hν hU
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, by simp, by simp, by simp; positivity, by simp, by simp⟩
  have hs : ∀ f : V → ℝ, ∑ v : (U : Set V), f v = ∑ v ∈ U, f v := fun f =>
    Finset.sum_coe_sort U f
  have hs2 : ∀ (q : V → Prop) (f : V → ℝ),
      ∑ v ∈ Finset.univ.filter (fun v : ↥(U : Set V) => q v), f v = ∑ v ∈ U with q v, f v :=
      fun q f => by
    rw [Finset.sum_filter, Finset.sum_filter]; exact hs fun v => if q v then f v else 0
  have : Nonempty (U : Set V) := hne.to_subtype
  obtain ⟨a, b, h3, h4, h5, h6, h7⟩ := h2 _ _ (h1 V G hG U) (fun v => ν v) (fun v => hν v)
    (fun v => by rw [hs]; exact hU v v.2)
  let a' : V → ℝ := fun v => if h : v ∈ U then a ⟨v, h⟩ else 0
  let b' : V → ℝ := fun v => if h : v ∈ U then b ⟨v, h⟩ else 0
  have ha : ∀ v : (U : Set V), a v = a' v := fun v => by
    have : (v : V) ∈ U := v.2
    simp [a']
  have hb : ∀ v : (U : Set V), b v = b' v := fun v => by
    have : (v : V) ∈ U := v.2
    simp [b']
  simp only [ha, hb] at h3 h4 h5 h6 h7
  have h3' : ∀ v ∈ U, 0 ≤ a' v ∧ a' v ≤ b' v ∧ b' v ≤ 1 := fun v hv => h3 ⟨v, hv⟩
  refine ⟨a', b', h3', fun u hu v hv huv => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hy⟩ := h4 ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact hx.1.trans hy.2
  · rw [← hs fun v => (b' v - a' v) ^ p]; exact h5
  · rw [hs] at h6
    refine h6.trans (le_of_eq (Eq.trans (b := ∑ v ∈ U with 0 ∈ Set.Icc (a' v) (b' v), ν v) ?_
      (Finset.sum_congr (Finset.filter_congr fun v hv => ?_) fun _ _ => rfl)))
    · convert hs2 (fun v => 0 ∈ Set.Icc (a' v) (b' v)) ν
    have := h3' v hv
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
  · rw [hs] at h7
    refine h7.trans (le_of_eq (Eq.trans (b := ∑ v ∈ U with 1 ∈ Set.Icc (a' v) (b' v), ν v) ?_
      (Finset.sum_congr (Finset.filter_congr fun v hv => ?_) fun _ _ => rfl)))
    · convert hs2 (fun v => 1 ∈ Set.Icc (a' v) (b' v)) ν
    have := h3' v hv
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

/-- A finite set of lists that contains the empty list and all tails of its elements is a tree. -/
lemma listTree_isTree {β : Type*} (S : Finset (List β)) (h0 : [] ∈ S)
    (hS : ∀ a l, a :: l ∈ S → l ∈ S) : ((listTree β).induce (S : Set (List β))).IsTree := by
  set T := (listTree β).induce (S : Set (List β)) with hT
  have hconn : T.Connected := by
    have h : ∀ l (hl : l ∈ S), T.Reachable ⟨l, hl⟩ ⟨[], h0⟩ := by
      intro l
      induction l with
      | nil => exact fun _ => .rfl
      | cons a l ih =>
        intro hl
        have h1 : T.Adj ⟨a :: l, hl⟩ ⟨l, hS a l hl⟩ := .inr ⟨a, rfl⟩
        exact h1.reachable.trans (ih _)
    exact { preconnected := fun x y => (h x x.2).trans (h y y.2).symm, nonempty := ⟨⟨[], h0⟩⟩ }
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, le_antisymm ?_
    hconn.card_vert_le_card_edgeSet_add_one⟩
  let g : ↥(S : Set (List β)) → Sym2 ↥(S : Set (List β)) := fun x =>
    s(x, if h : x.1.tail ∈ S then ⟨x.1.tail, h⟩ else x)
  have hsub : T.edgeSet ⊆ g '' {x | x ≠ ⟨[], h0⟩} := by
    intro e
    induction e with
    | h x y =>
      have key : ∀ x y : ↥(S : Set (List β)), (∃ a, y.1 = a :: x.1) → s(x, y) ∈
          g '' {x | x ≠ ⟨[], h0⟩} := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, h⟩
        obtain rfl : y = a :: x := h
        refine ⟨⟨a :: x, hy⟩, by simp, ?_⟩
        have hx' : x ∈ S := hx
        change s(_, _) = _
        rw [dite_eq_left (c := (a :: x).tail ∈ S) hx']
        exact Sym2.eq_swap
      intro h
      rcases h with h | h
      · exact key x y h
      · rw [Sym2.eq_swap]; exact key y x h
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h2 : ({x | x ≠ ⟨[], h0⟩} : Set ↥(S : Set (List β))).ncard + 1 =
      Nat.card (S : Set (List β)) := by
    rw [← Set.ncard_add_ncard_compl {x : ↥(S : Set (List β)) | x ≠ ⟨[], h0⟩}]
    congr 1
    rw [show ({x | x ≠ ⟨[], h0⟩} : Set ↥(S : Set (List β)))ᶜ = {⟨[], h0⟩} by ext; simp]
    exact (Set.ncard_singleton _).symm
  rw [← h2]
  exact Nat.add_le_add_right h1 1

/-- **Theorem 2** of the written proof. If the class `𝒢` has cuts of exponent `p ≥ 2`, then there is a
constant `c` such that every graph in `𝒢` with `n` vertices has a set `X` of at most `c * n ^ (1 - 1/p)`
vertices for which `G - X` has a tree-partition of width at most `c * n ^ (1 - 1/p)`. Here `T` is the
tree and `f v` is the node whose bag contains `v`. -/
theorem HasCuts.exists_treePartition {𝒢 : ∀ V : Type u, SimpleGraph V → Prop} {p : ℝ} (hp : 2 ≤ p)
    (h : HasCuts 𝒢 p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), 𝒢 V G →
      ∃ (X : Finset V) (q : ℕ) (T : SimpleGraph (Fin q)) (f : {v // v ∉ X} → Fin q),
        (X.card : ℝ) ≤ c * (Fintype.card V : ℝ) ^ (1 - 1 / p) ∧ T.IsTree ∧
        (∀ u v : {v // v ∉ X}, G.Adj u v → f u = f v ∨ T.Adj (f u) (f v)) ∧
        ∀ t, ((Finset.univ.filter fun v => f v = t).card : ℝ) ≤
          c * (Fintype.card V : ℝ) ^ (1 - 1 / p) := by
  obtain ⟨h1, ⟨e₀, he₀, h2⟩, A, A₀, σ, hA, hA₀, hσ, hσ2, h3⟩ := h
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, h4⟩ := exists_treeMap.{u} (ε := 1 / p) (e₀ := e₀) (by positivity)
    (one_div_le_one_div_of_le two_pos hp) (by linarith) hA hA₀ hσ hσ2
  refine ⟨C, hC, fun V _ G hG => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, 1, ⊥, fun v => 0, by simp; positivity, ?_, fun u => (hV.false u.1).elim, fun t => ?_⟩
    · refine ⟨{ preconnected := fun x y => ?_, nonempty := ⟨0⟩ }, SimpleGraph.isAcyclic_bot⟩
      rw [Subsingleton.elim x y]
    · have : IsEmpty {v : V // v ∉ (∅ : Finset V)} := ⟨fun v => hV.false v.1⟩
      rw [Finset.univ_eq_empty, Finset.filter_empty]; simp; positivity
  obtain ⟨Z, f, hZ, hf⟩ := h4 V G hV (by
      rw [one_div_one_div]; exact HasCuts.cutProperty h1 hA h3 hG) (by
    have h5 := h2 V G hG
    have h6 := G.sum_degrees_eq_twice_card_edges
    have h7 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [h7] at h5
    have h8 : ∑ v, ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) =
        2 * (G.edgeFinset.card : ℝ) := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← h6, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [h8]; linarith)
  let S : Finset (List (Label V)) := insert [] (Finset.univ.biUnion fun v => (f v).tails.toFinset)
  have hS : ∀ l, l ∈ S ↔ l = [] ∨ ∃ v, l <:+ f v := fun l => by
    simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_tails]
  have hT := listTree_isTree S (by simp [S]) (fun a l hl => by
    rw [hS] at hl ⊢
    rcases hl with hl | ⟨v, hv⟩
    · exact absurd hl (by simp)
    · exact .inr ⟨v, (List.suffix_cons a l).trans hv⟩)
  have hfS : ∀ v, f v ∈ (S : Set (List (Label V))) := fun v =>
    (hS _).2 (.inr ⟨v, List.suffix_rfl⟩)
  let e := Fintype.equivFin (S : Set (List (Label V)))
  let T := (listTree (Label V)).induce (S : Set (List (Label V)))
  refine ⟨Z, _, T.map e.toEmbedding, fun v => e ⟨f v, hfS v⟩, hZ, ?_, fun u v huv => ?_, fun t => ?_⟩
  · exact (SimpleGraph.Iso.map e T).isTree_iff.1 hT
  · rcases hf.adj u (by simpa using u.2) v (by simpa using v.2) huv with h5 | h5
    · exact .inl (by simp [h5])
    · exact .inr ((SimpleGraph.map_adj_apply (f := e.toEmbedding)).2 h5)
  · refine le_trans (Nat.cast_le.2 ?_) (hf.card (e.symm t).1)
    refine Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_)
      (Subtype.val_injective.injOn)
    have h5 : e ⟨f v, hfS v⟩ = t := (Finset.mem_filter.1 hv).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simpa using v.2, ?_⟩)
    rw [← h5]; simp

/-- The set `X` becomes the apex. Every graph with `n` vertices in a class with cuts of exponent
`p ≥ 2` is contained in the strong product of an apex-forest and a complete graph with
`b ≤ c * n ^ (1 - 1/p)` vertices. -/
theorem HasCuts.exists_blowup {𝒢 : ∀ V : Type u, SimpleGraph V → Prop} {p : ℝ} (hp : 2 ≤ p)
    (h : HasCuts 𝒢 p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), 𝒢 V G →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)) (f : V → Fin q),
        ApexForest H ∧ (∀ j, (Finset.univ.filter fun v => f v = j).card ≤ b) ∧
        (∀ u v, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) ∧
        (b : ℝ) ≤ c * (Fintype.card V : ℝ) ^ (1 - 1 / p) := by
  obtain ⟨c, hc, h1⟩ := h.exists_treePartition hp
  refine ⟨c, hc, fun V _ G hG => ?_⟩
  obtain ⟨X, q, T, f, hX, hT, hf, hw⟩ := h1 V G hG
  let H : SimpleGraph (Fin (q + 1)) :=
    { Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ ∃ i j, x = Fin.succ i ∧ y = Fin.succ j ∧ T.Adj i j)
      symm := ⟨fun x y h => ⟨h.1.symm, by
        rcases h.2 with h | h | ⟨i, j, hi, hj, h⟩
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr ⟨j, i, hj, hi, h.symm⟩)⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  let g : V → Fin (q + 1) := fun v => if h : v ∈ X then 0 else (f ⟨v, h⟩).succ
  have g0 : ∀ v, v ∈ X → g v = 0 := fun v hv => dite_eq_left hv
  have g1 : ∀ v (hv : v ∉ X), g v = (f ⟨v, hv⟩).succ := fun v hv => dite_eq_right hv
  refine ⟨q + 1, ⌊c * (Fintype.card V : ℝ) ^ (1 - 1 / p)⌋₊, H, g, ⟨0, ?_⟩, fun j => ?_,
    fun u v huv => ?_, Nat.floor_le (by positivity)⟩
  · refine hT.isAcyclic.comap (f := ⟨fun i => i.1.pred i.2, ?_⟩) fun x y hxy => ?_
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨-, h | h | ⟨i, j, hi, hj, h⟩⟩
      · exact absurd h hx
      · exact absurd h hy
      · change x = _ at hi; change y = _ at hj
        subst hi hj; simpa using h
    · have h2 := congrArg Fin.succ (show x.1.pred x.2 = y.1.pred y.2 from hxy)
      rw [Fin.succ_pred, Fin.succ_pred] at h2
      exact Subtype.ext h2
  · refine Nat.le_floor ?_
    induction j using Fin.cases with
    | zero =>
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)) hX
      by_contra h
      exact absurd ((g1 v h).symm.trans (Finset.mem_filter.1 hv).2) (Fin.succ_ne_zero _)
    | succ j =>
      refine le_trans (Nat.cast_le.2 ?_) (hw j)
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      refine Finset.card_le_card fun v hv => ?_
      have hv := (Finset.mem_filter.1 hv).2
      have h : v ∉ X := fun h => absurd (hv.symm.trans (g0 v h)) (Fin.succ_ne_zero _)
      rw [g1 v h] at hv
      exact Finset.mem_map.2 ⟨⟨v, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Fin.succ_injective _ hv⟩, rfl⟩
  · by_cases h : g u = g v
    · exact .inl h
    refine .inr ⟨h, ?_⟩
    by_cases hu : u ∈ X
    · exact .inl (g0 u hu)
    by_cases hv : v ∈ X
    · exact .inr (.inl (g0 v hv))
    rw [g1 u hu, g1 v hv] at h
    rcases hf ⟨u, hu⟩ ⟨v, hv⟩ huv with h2 | h2
    · exact absurd (congrArg _ h2) h
    · exact .inr (.inr ⟨_, _, g1 u hu, g1 v hv, h2⟩)

/-- The strong product of two graphs. -/
def strongProduct {V W : Type*} (H : SimpleGraph V) (K : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ H.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ K.Adj x.2 y.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.imp Eq.symm fun h => h.symm,
    h.2.2.imp Eq.symm fun h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite graph `G` is contained in the strong product of `H` and a complete graph with `b` vertices
exactly if its vertices can be mapped to `H` as in the theorems. -/
theorem isContained_strongProduct_iff {V : Type u} [Fintype V] {W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (b : ℕ) :
    G.IsContained (strongProduct H (⊤ : SimpleGraph (Fin b))) ↔
      ∃ f : V → W, (∀ j, (Finset.univ.filter fun v => f v = j).card ≤ b) ∧
        ∀ u v, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun v => (φ v).1, fun j => ?_, fun u v huv => (φ.map_rel huv).2.1⟩
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun v => (φ v).1 = j)
      (t := (Finset.univ : Finset (Fin b))) (fun v => (φ v).2) (fun _ _ => by simp)
      fun u hu v hv huv => hφ (Prod.ext
        ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm) huv)
    simpa using h
  · rintro ⟨f, hb, hf⟩
    have h : ∀ j, Nonempty ({v // f v = j} ↪ Fin b) := fun j =>
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, Fintype.card_subtype]; exact hb j)
    let g := fun j => (h j).some
    have hinj : Function.Injective fun v => (f v, g (f v) ⟨v, rfl⟩) := by
      intro u v huv
      obtain ⟨h1, h2⟩ := Prod.mk.inj huv
      have h3 : ∀ j (hu : f u = j) (hv : f v = j), g j ⟨u, hu⟩ = g j ⟨v, hv⟩ → u = v :=
        fun j hu hv h => congrArg Subtype.val ((g j).injective h)
      have h4 : ∀ j (hu : f u = j), g j ⟨u, hu⟩ = g (f u) ⟨u, rfl⟩ := by
        rintro _ rfl; rfl
      exact h3 (f v) h1 rfl ((h4 _ h1).trans h2)
    refine ⟨⟨fun v => (f v, g (f v) ⟨v, rfl⟩), fun {u v} huv => ⟨hinj.ne huv.ne, hf u v huv, ?_⟩⟩,
      hinj⟩
    rw [SimpleGraph.top_adj]
    exact em _

end BallTouchingBlowups
