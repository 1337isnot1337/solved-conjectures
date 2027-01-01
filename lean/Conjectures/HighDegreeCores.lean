/-
The elementary embedding arguments of `results/loebl-komlos-sos-high-degree-cores`:
multiple rounds of leaf absorption, the non-edge relay through one outside vertex, and the
surplus inequality for a smallest counterexample.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace HighDegreeCores

open Finset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The neighbours of `v` inside `U`. -/
def nbrs (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W) (v : W) : Finset W :=
  U.filter (G.Adj v)

/-- `f` embeds the part of `T` on `A` into the part of `G` on `U`. -/
structure Embeds (T : SimpleGraph V) (G : SimpleGraph W) (A : Finset V) (U : Finset W)
    (f : V → W) : Prop where
  maps : ∀ a ∈ A, f a ∈ U
  inj : Set.InjOn f A
  adj : ∀ a ∈ A, ∀ b ∈ A, T.Adj a b → G.Adj (f a) (f b)

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] in
theorem Embeds.mono {A : Finset V} {U U' : Finset W} {f : V → W} (h : Embeds T G A U f)
    (hU : U ⊆ U') : Embeds T G A U' f :=
  ⟨fun a ha => hU (h.maps a ha), h.inj, h.adj⟩

omit [DecidableEq W] [DecidableRel G.Adj] in
/-- Extend an embedding by one vertex which is sent to a chosen place. -/
theorem Embeds.insert {A : Finset V} {U : Finset W} {f : V → W} (h : Embeds T G A U f)
    {v : V} (hv : v ∉ A) {y : W} (hy : y ∈ U) (new : ∀ a ∈ A, f a ≠ y)
    (edges : ∀ a ∈ A, T.Adj v a → G.Adj y (f a)) :
    Embeds T G (insert v A) U (Function.update f v y) := by
  have old : ∀ a ∈ A, Function.update f v y a = f a :=
    fun a ha => Function.update_of_ne (fun e : a = v => hv (e ▸ ha)) _ _
  refine ⟨fun a ha => ?_, fun a ha b hb e => ?_, fun a ha b hb e => ?_⟩
  · rcases mem_insert.1 ha with rfl | ha
    · rwa [Function.update_self]
    · rw [old a ha]; exact h.maps a ha
  · rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · rw [ha', hb']
    · rw [ha', Function.update_self, old b hb'] at e
      exact absurd e.symm (new b hb')
    · rw [hb', Function.update_self, old a ha'] at e
      exact absurd e (new a ha')
    · rw [old a ha', old b hb'] at e
      exact h.inj ha' hb' e
  · rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact absurd e (by rw [ha', hb']; exact T.loopless.irrefl _)
    · rw [ha', Function.update_self, old b hb']
      exact edges b hb' (ha' ▸ e)
    · rw [hb', Function.update_self, old a ha']
      exact (edges a ha' (hb' ▸ e.symm)).symm
    · rw [old a ha', old b hb']
      exact h.adj a ha' b hb' e

/-- One greedy step: a vertex with a single placed neighbour can be added when the image of
that neighbour has more neighbours in `U` than are in use. -/
theorem Embeds.leaf {A : Finset V} {U : Finset W} {f : V → W} (h : Embeds T G A U f)
    {v p : V} (hv : v ∉ A) (only : ∀ a ∈ A, T.Adj v a → a = p)
    (free : ¬ nbrs G U (f p) ⊆ A.image f) :
    ∃ y, Embeds T G (Insert.insert v A) U (Function.update f v y) := by
  obtain ⟨y, hy, unused⟩ := not_subset.1 free
  rw [nbrs, mem_filter] at hy
  refine ⟨y, h.insert hv hy.1 (fun a ha e => unused (mem_image.2 ⟨a, ha, e⟩)) fun a ha e => ?_⟩
  rw [only a ha e]
  exact hy.2.symm

omit [DecidableEq V] in
/-- The image of the parent is not one of the used neighbours, so `#A` neighbours suffice. -/
theorem free_of_card {A : Finset V} {U : Finset W} {f : V → W} {p : V} (hp : p ∈ A)
    (deg : #A ≤ #(nbrs G U (f p))) : ¬ nbrs G U (f p) ⊆ A.image f := by
  intro sub
  have : nbrs G U (f p) ⊆ (A.image f).erase (f p) := fun y hy =>
    mem_erase.2 ⟨fun e => by
      rw [nbrs, mem_filter] at hy
      exact G.loopless.irrefl _ (e ▸ hy.2), sub hy⟩
  have h1 := card_le_card this
  rw [card_erase_of_mem (mem_image_of_mem f hp)] at h1
  have h2 := card_image_le (s := A) (f := f)
  have := card_pos.2 ⟨p, hp⟩
  omega

/-- Append any number of leaves whose parents are already placed. -/
theorem Embeds.leaves {A S : Finset V} {U : Finset W} {f : V → W} (h : Embeds T G A U f)
    (disj : Disjoint A S) (parent : V → V) (hp : ∀ s ∈ S, parent s ∈ A)
    (only : ∀ s ∈ S, ∀ a ∈ A ∪ S, T.Adj s a → a = parent s)
    (deg : ∀ s ∈ S, #A + #S ≤ #(nbrs G U (f (parent s))) + 1) :
    ∃ g, (∀ a ∈ A, g a = f a) ∧ Embeds T G (A ∪ S) U g := by
  suffices ∀ R ⊆ S, ∃ g, (∀ a ∈ A, g a = f a) ∧ Embeds T G (A ∪ R) U g from
    this S Subset.rfl
  intro R
  induction R using Finset.induction_on with
  | empty => exact fun _ => ⟨f, fun _ _ => rfl, by rwa [union_empty]⟩
  | insert v R hv ih =>
    intro sub
    rw [insert_subset_iff] at sub
    obtain ⟨g, eq, hg⟩ := ih sub.2
    have hvA : v ∉ A := fun c => disjoint_left.1 disj c sub.1
    have hvAR : v ∉ A ∪ R := by simp [hvA, hv]
    have small : #(A ∪ R) + 1 ≤ #A + #S := by
      have h1 := card_union_le A R
      have h2 : #R + 1 ≤ #S := by
        rw [← card_insert_of_notMem hv]
        exact card_le_card (insert_subset sub.1 sub.2)
      omega
    have pmem : parent v ∈ A ∪ R := mem_union_left _ (hp v sub.1)
    obtain ⟨y, hy⟩ := hg.leaf hvAR (p := parent v)
      (fun a ha e => only v sub.1 a (union_subset_union_right sub.2 ha) e)
      (free_of_card pmem (by
        rw [eq _ (hp v sub.1)]
        have := deg v sub.1
        omega))
    refine ⟨_, fun a ha => ?_, by rwa [union_insert]⟩
    rw [Function.update_of_ne (fun e : a = v => hvA (e ▸ ha)), eq a ha]

/-! ### Rounds of leaf absorption -/

/-- One round of pruning: `B` is obtained from `A` by deleting some leaves of the subtree on
`A`, each of which keeps its neighbour. -/
def Prunes (T : SimpleGraph V) (A B : Finset V) : Prop :=
  B ⊆ A ∧ ∀ s ∈ A \ B, ∃ p ∈ B, ∀ a ∈ A, T.Adj s a → a = p

variable [Fintype W]

/-- The reservoirs: `U₀` is everything and `U (i+1)` keeps the vertices of `U i` with at
least `#(A i) - 1` neighbours in `U i`. -/
def reservoir (G : SimpleGraph W) [DecidableRel G.Adj] (A : ℕ → Finset V) : ℕ → Finset W
  | 0 => univ
  | i + 1 => (reservoir G A i).filter fun v => #(A i) ≤ #(nbrs G (reservoir G A i) v) + 1

/-- **Multiple rounds of leaf absorption.** If the tree left after `r` rounds embeds in the
`r`-th reservoir, then the tree embeds in the host. -/
theorem absorb (A : ℕ → Finset V) (r : ℕ) (prune : ∀ i < r, Prunes T (A i) (A (i + 1)))
    {f : V → W} (h : Embeds T G (A r) (reservoir G A r) f) :
    ∃ g, Embeds T G (A 0) univ g := by
  induction r generalizing f with
  | zero => exact ⟨f, h⟩
  | succ r ih =>
    obtain ⟨sub, leaves⟩ := prune r (by omega)
    have low : Embeds T G (A (r + 1)) (reservoir G A r) f := h.mono (filter_subset _ _)
    choose! parent hp only using leaves
    obtain ⟨g, -, hg⟩ := low.leaves (S := A r \ A (r + 1)) disjoint_sdiff parent hp
      (fun s hs a ha e => only s hs a (by
        rwa [union_sdiff_of_subset sub] at ha) e)
      (fun s hs => by
        have := h.maps _ (hp s hs)
        rw [reservoir, mem_filter] at this
        rw [add_comm, card_sdiff_add_card_eq_card sub]
        exact this.2)
    rw [union_sdiff_of_subset sub] at hg
    exact ih (fun i hi => prune i (by omega)) hg

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] in
/-- An embedding of all of `T` is a copy of `T` in `G`. -/
theorem contained_of_embeds [Fintype V] {f : V → W} (h : Embeds T G univ univ f) :
    T.IsContained G :=
  ⟨⟨⟨f, fun {a b} e => h.adj a (mem_univ _) b (mem_univ _) e⟩,
    fun a b e => h.inj (mem_univ a) (mem_univ b) e⟩⟩

/-- **One round.** If the tree without some of its leaves embeds among the vertices of
degree at least `k`, the number of edges, then the whole tree embeds. -/
theorem contained_of_core [Fintype V] {B : Finset V} (prune : Prunes T univ B) {f : V → W}
    (h : Embeds T G B (univ.filter fun v => Fintype.card V ≤ G.degree v + 1) f) :
    T.IsContained G := by
  let A : ℕ → Finset V := fun i => if i = 0 then univ else B
  have res : reservoir G A 1 = univ.filter fun v => Fintype.card V ≤ G.degree v + 1 := by
    refine filter_congr fun v _ => ?_
    have : nbrs G univ v = G.neighborFinset v := (neighborFinset_eq_filter G).symm
    change #(univ : Finset V) ≤ #(nbrs G univ v) + 1 ↔ _
    rw [this, card_neighborFinset_eq_degree, card_univ]
  obtain ⟨g, hg⟩ := absorb (G := G) (T := T) A 1 (f := f)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    exact prune)
    (by rw [res]; exact h)
  exact contained_of_embeds hg

/-! ### The non-edge relay -/

omit [DecidableEq W] [DecidableRel G.Adj] [Fintype W] in
/-- In a forest a vertex outside a connected set has at most one neighbour in it. -/
theorem unique_neighbour (hT : T.IsAcyclic) {S : Set V} (conn : (T.induce S).Preconnected)
    {v a b : V} (hv : v ∉ S) (ha : a ∈ S) (hb : b ∈ S) (va : T.Adj v a) (vb : T.Adj v b) :
    a = b := by
  obtain ⟨w, hw⟩ := (conn ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  let q : T.Walk a b := w.map (Embedding.induce S).toHom
  have hq : q.IsPath := hw.map Subtype.val_injective
  have avoid : v ∉ q.support := by
    intro c
    change v ∈ (w.map (Embedding.induce S).toHom).support at c
    rw [Walk.support_map, List.mem_map] at c
    obtain ⟨x, -, rfl⟩ := c
    exact hv x.2
  have long : (Walk.cons va.symm (Walk.cons vb Walk.nil)).IsPath ∨ a = b := by
    by_cases h : a = b
    · exact Or.inr h
    · refine Or.inl ?_
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨Walk.IsPath.nil, by simpa using vb.ne⟩, ?_⟩
      simp [va.ne', h]
  rcases long with long | h
  · have := (hT.subsingleton_path a b).elim ⟨q, hq⟩ ⟨_, long⟩
    have e : q = Walk.cons va.symm (Walk.cons vb Walk.nil) := congrArg Subtype.val this
    exact absurd (by rw [e]; simp) avoid
  · exact h

omit [DecidableEq V] in
/-- Adding a neighbour keeps a set connected. -/
theorem preconnected_insert {S : Set V} (conn : (T.induce S).Preconnected) {u v : V}
    (hu : u ∈ S) (e : T.Adj u v) : (T.induce (insert v S)).Preconnected := by
  have inS : S ⊆ insert v S := Set.subset_insert _ _
  have reach : ∀ y : ↥(insert v S), (T.induce (insert v S)).Reachable ⟨u, inS hu⟩ y := by
    rintro ⟨y, rfl | hy⟩
    · exact (show (T.induce (insert y S)).Adj ⟨u, inS hu⟩ ⟨y, Set.mem_insert _ _⟩ from e).reachable
    · exact (conn ⟨u, hu⟩ ⟨y, hy⟩).map (induceHomOfLE T inS).toHom
  exact fun x y => (reach x).symm.trans (reach y)

omit [DecidableEq V] in
/-- An inner vertex of a path has two neighbours. -/
theorem two_le_degree [Fintype V] [DecidableRel T.Adj] {u v y : V} {p : T.Walk u v}
    (hp : p.IsPath) (hy : y ∈ p.support) (hu : y ≠ u) (hv : y ≠ v) :
    ∃ c ∈ p.support, ∃ d ∈ p.support, c ≠ d ∧ T.Adj y c ∧ T.Adj y d := by
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.1 hy
  have hq : ¬ q.reverse.Nil := fun h => hu h.eq
  have hr : ¬ r.Nil := fun h => hv h.eq
  refine ⟨q.reverse.snd, ?_, r.snd, ?_, ?_, q.reverse.adj_snd hq, r.adj_snd hr⟩
  · rw [Walk.mem_support_append_iff]
    exact Or.inl (by
      have := q.reverse.getVert_mem_support 1
      rwa [Walk.support_reverse, List.mem_reverse] at this)
  · rw [Walk.mem_support_append_iff]
    exact Or.inr (r.getVert_mem_support 1)
  · intro e
    have m1 : q.reverse.snd ∈ q.support := by
      have := q.reverse.getVert_mem_support 1
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have m2 : r.snd ∈ r.support.tail := by
      rw [← Walk.support_tail_of_not_nil _ hr]
      exact Walk.start_mem_support _
    have nodup := hp.support_nodup
    rw [Walk.support_append, List.nodup_append] at nodup
    exact nodup.2.2 _ m1 _ m2 e

/-- **The non-edge relay.** Let `C` be the tree without its leaves, containing a path
`w - a - x - b` with `w` a leaf of `C` and `x` of degree two. If `S` is a set of vertices of
degree at least `k`, each with at least `#C - 3` neighbours in `S`, and a vertex outside `S`
has two non-adjacent neighbours in `S`, then the host contains the tree. -/
theorem relay [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {w a x b : V}
    (wa : T.Adj w a) (ax : T.Adj a x) (xb : T.Adj x b) (ab : a ≠ b) (wx : w ≠ x)
    (xdeg : T.degree x = 2) (wcore : ∀ u, T.Adj w u → u ≠ a → T.degree u = 1)
    (wdeg : T.degree w ≠ 1) (bdeg : T.degree b ≠ 1) (S : Finset W)
    (high : ∀ s ∈ S, Fintype.card V ≤ G.degree s + 1)
    (dense : ∀ s ∈ S, #(univ.filter fun v => T.degree v ≠ 1) ≤ #(nbrs G S s) + 3)
    {z p q : W} (hz : z ∉ S) (hp : p ∈ S) (hq : q ∈ S) (pq : p ≠ q) (npq : ¬ G.Adj p q)
    (zp : G.Adj z p) (zq : G.Adj z q) : T.IsContained G := by
  classical
  set C : Finset V := univ.filter fun v => T.degree v ≠ 1 with hC
  have memC : ∀ v, v ∈ C ↔ T.degree v ≠ 1 := fun v => by rw [hC, mem_filter]; simp
  have two : ∀ {v c d : V}, c ≠ d → T.Adj v c → T.Adj v d → v ∈ C := by
    intro v c d cd vc vd
    rw [memC]
    intro one
    obtain ⟨u, -, uniq⟩ := degree_eq_one_iff_existsUnique_adj.1 one
    exact cd ((uniq _ vc).trans (uniq _ vd).symm)
  have aC : a ∈ C := two wx wa.symm ax
  have bC : b ∈ C := (memC b).2 bdeg
  have wC : w ∈ C := (memC w).2 wdeg
  have xC : x ∈ C := (memC x).2 (by rw [xdeg]; omega)
  -- the neighbours of `x`
  have xnbr : ∀ u, T.Adj x u → u = a ∨ u = b := by
    intro u xu
    by_contra h
    rw [not_or] at h
    have sub : {a, b, u} ⊆ T.neighborFinset x := by
      intro y hy
      rw [mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [ax.symm, xb, xu]
    have := card_le_card sub
    rw [card_neighborFinset_eq_degree, xdeg,
      card_insert_of_notMem (by simp [ab, Ne.symm h.1]), card_pair (Ne.symm h.2)] at this
    omega
  have xa : x ≠ a := ax.ne'
  have xb' : x ≠ b := xb.ne
  have aw : a ≠ w := wa.ne'
  have bw : b ≠ w := by
    intro e
    have conn : (T.induce ({x} : Set V)).Preconnected := Preconnected.of_subsingleton
    have conn' := preconnected_insert conn (Set.mem_singleton x) ax.symm
    refine absurd (unique_neighbour hT.isAcyclic conn' (v := w) (a := a) (b := x) ?_ (by simp)
      (by simp) wa (e ▸ xb.symm)) ax.ne
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨aw.symm, wx⟩
  set D : Finset V := C.erase w with hD
  set F : Finset V := D.erase x with hF
  have xD : x ∈ D := mem_erase.2 ⟨wx.symm, xC⟩
  have aF : a ∈ F := mem_erase.2 ⟨xa.symm, mem_erase.2 ⟨aw, aC⟩⟩
  have bF : b ∈ F := mem_erase.2 ⟨xb'.symm, mem_erase.2 ⟨bw, bC⟩⟩
  have cardF : #F + 2 = #C := by
    have h1 := card_erase_add_one wC
    have h2 := card_erase_add_one xD
    rw [← hD] at h1
    rw [← hF] at h2
    omega
  -- paths between vertices of `D` stay in `D`
  have inside : ∀ u ∈ D, ∀ v ∈ D, ∀ P : T.Walk u v, P.IsPath → ∀ y ∈ P.support, y ∈ D := by
    intro u hu v hv P hP y hy
    have core : ∀ y ∈ P.support, y ∈ C := by
      intro y hy
      by_cases h1 : y = u
      · exact h1 ▸ mem_of_mem_erase hu
      by_cases h2 : y = v
      · exact h2 ▸ mem_of_mem_erase hv
      obtain ⟨c, -, d, -, cd, yc, yd⟩ := two_le_degree hP hy h1 h2
      exact two cd yc yd
    refine mem_erase.2 ⟨fun e => ?_, core y hy⟩
    subst e
    obtain ⟨c, hc, d, hd, cd, yc, yd⟩ :=
      two_le_degree hP hy (Ne.symm (ne_of_mem_erase hu)) (Ne.symm (ne_of_mem_erase hv))
    have isa : ∀ c ∈ P.support, T.Adj y c → c = a := by
      intro c hc yc
      by_contra h
      exact (memC c).1 (core c hc) (wcore c yc h)
    exact cd ((isa c hc yc).trans (isa d hd yd).symm)
  -- embed the forest, growing from `a` and `b`
  have grow : ∀ n, ∀ A : Finset V, #(F \ A) = n → a ∈ A → b ∈ A → A ⊆ F →
      (T.induce (↑(Insert.insert x A) : Set V)).Preconnected → ∀ f : V → W,
      Embeds T G A S f → f a = p → f b = q →
      ∃ g, Embeds T G F S g ∧ g a = p ∧ g b = q := by
    intro n
    induction n with
    | zero =>
      intro A hn _ _ sub _ f hf fa fb
      have : F ⊆ A := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
      obtain rfl := Subset.antisymm sub this
      exact ⟨f, hf, fa, fb⟩
    | succ n ih =>
      intro A hn haA hbA sub conn f hf fa fb
      obtain ⟨t, ht⟩ : (F \ A).Nonempty := card_pos.1 (by omega)
      rw [mem_sdiff] at ht
      have tD : t ∈ D := mem_of_mem_erase ht.1
      have aD : a ∈ D := mem_of_mem_erase aF
      obtain ⟨P, hP⟩ := (hT.connected.preconnected a t).exists_isPath
      have tout : t ∉ (↑(Insert.insert x A) : Set V) := by
        rw [mem_coe, mem_insert, not_or]
        exact ⟨ne_of_mem_erase ht.1, ht.2⟩
      obtain ⟨d, hd, d1, d2⟩ := P.exists_boundary_dart (↑(Insert.insert x A) : Set V)
        (by simp [haA]) tout
      set u := d.fst with hu
      set v := d.snd with hv
      have uv : T.Adj u v := d.adj
      rw [mem_coe, mem_insert] at d1
      rw [mem_coe, mem_insert, not_or] at d2
      have vD : v ∈ D := inside a aD t tD P hP v (P.dart_snd_mem_support_of_mem_darts hd)
      have uA : u ∈ A := by
        rcases d1 with h | h
        · rcases xnbr v (h ▸ uv) with e | e
          · exact absurd (e ▸ haA) d2.2
          · exact absurd (e ▸ hbA) d2.2
        · exact h
      have vF : v ∈ F := mem_erase.2 ⟨d2.1, vD⟩
      have only : ∀ c ∈ A, T.Adj v c → c = u := by
        intro c hc vc
        refine unique_neighbour hT.isAcyclic conn (v := v) ?_ ?_ ?_ vc uv.symm
        · rw [mem_coe, mem_insert, not_or]; exact d2
        · exact mem_coe.2 (mem_insert_of_mem hc)
        · exact mem_coe.2 (mem_insert_of_mem uA)
      have small : #A + 1 ≤ #F := by
        have := card_lt_card (ssubset_iff_of_subset sub |>.2 ⟨v, vF, d2.2⟩)
        omega
      obtain ⟨y, hy⟩ := hf.leaf d2.2 only (free_of_card uA (by
        have := dense _ (hf.maps u uA)
        omega))
      have keep : ∀ c ∈ A, Function.update f v y c = f c :=
        fun c hc => Function.update_of_ne (fun e : c = v => d2.2 (e ▸ hc)) _ _
      refine ih (Insert.insert v A) ?_ (mem_insert_of_mem haA) (mem_insert_of_mem hbA)
        (insert_subset vF sub) ?_ _ hy ((keep a haA).trans fa) ((keep b hbA).trans fb)
      · have e : F \ Insert.insert v A = (F \ A).erase v := by
          ext c; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
        rw [e, card_erase_of_mem (mem_sdiff.2 ⟨vF, d2.2⟩), hn]; rfl
      · have e : (↑(Insert.insert x (Insert.insert v A)) : Set V) =
            Insert.insert v (↑(Insert.insert x A) : Set V) := by
          rw [Finset.insert_comm, coe_insert]
        rw [e]
        exact preconnected_insert conn (mem_coe.2 (mem_insert_of_mem uA)) uv
  -- the start
  have nab : ¬ T.Adj a b := by
    intro e
    have conn : (T.induce ({a} : Set V)).Preconnected := Preconnected.of_subsingleton
    have conn' := preconnected_insert conn (Set.mem_singleton a) e
    refine ab (unique_neighbour hT.isAcyclic conn' (v := x) ?_ (by simp) (by simp) ax.symm xb)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨xb', xa⟩
  have start : ∃ f : V → W, Embeds T G {a, b} S f ∧ f a = p ∧ f b = q := by
    have e0 : Embeds T G ∅ S (fun _ => p) := ⟨by simp, by simp, by simp⟩
    have e1 := e0.insert (v := b) (notMem_empty _) hq (by simp) (by simp)
    have e2 := e1.insert (v := a) (y := p) (by simpa using ab) hp
      (fun c hc => by
        obtain rfl : c = b := by simpa using hc
        rw [Function.update_self]; exact pq.symm)
      (fun c hc h => by
        obtain rfl : c = b := by simpa using hc
        exact absurd h nab)
    refine ⟨_, e2, Function.update_self _ _ _, ?_⟩
    rw [Function.update_of_ne ab.symm, Function.update_self]
  obtain ⟨f, hf, fa, fb⟩ := start
  have conn0 : (T.induce ((Insert.insert x ({a, b} : Finset V) : Finset V) : Set V)).Preconnected := by
    have conn : (T.induce ({x} : Set V)).Preconnected := Preconnected.of_subsingleton
    have c1 := preconnected_insert conn (Set.mem_singleton x) ax.symm
    have c2 := preconnected_insert c1 (Set.mem_insert_of_mem _ (Set.mem_singleton x)) xb
    have e : ((Insert.insert x ({a, b} : Finset V) : Finset V) : Set V) =
        Insert.insert b (Insert.insert a ({x} : Set V)) := by
      ext c; simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e]; exact c2
  obtain ⟨g, hg, ga, gb⟩ := grow _ {a, b} rfl (by simp) (by simp)
    (by simp [insert_subset_iff, aF, bF]) conn0 f hf fa fb
  -- the leaf `w` of the core is placed next to `p`, avoiding `q`
  have wF : w ∉ F := fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl
  have wonly : ∀ c ∈ F, T.Adj w c → c = a := by
    intro c hc wc
    by_contra h
    exact (memC c).1 (mem_of_mem_erase (mem_of_mem_erase hc)) (wcore c wc h)
  have wfree : ¬ nbrs G S (g a) ⊆ F.image g := by
    intro sub
    have : nbrs G S (g a) ⊆ ((F.image g).erase p).erase q := by
      intro y hy
      have hy' := hy
      rw [nbrs, mem_filter, ga] at hy'
      refine mem_erase.2 ⟨fun e => npq (e ▸ hy'.2), mem_erase.2 ⟨fun e => ?_, sub hy⟩⟩
      exact G.loopless.irrefl _ (e ▸ hy'.2)
    have h1 := card_le_card this
    have pmem : p ∈ F.image g := mem_image.2 ⟨a, aF, ga⟩
    have qmem : q ∈ (F.image g).erase p := mem_erase.2 ⟨pq.symm, mem_image.2 ⟨b, bF, gb⟩⟩
    have h2 := card_erase_add_one pmem
    have h3 := card_erase_add_one qmem
    have h4 := card_image_le (s := F) (f := g)
    have h5 := dense _ (hg.maps a aF)
    omega
  obtain ⟨y, hy⟩ := hg.leaf wF wonly wfree
  have yS : y ∈ S := by
    have := hy.maps w (mem_insert_self _ _)
    rwa [Function.update_self] at this
  set g1 := Function.update g w y with hg1
  -- the vertex `x` goes outside `S`
  have xnot : x ∉ Insert.insert w F := by
    rw [mem_insert, not_or]
    exact ⟨wx.symm, fun h => ne_of_mem_erase h rfl⟩
  have g1a : g1 a = p := by rw [hg1, Function.update_of_ne aw, ga]
  have g1b : g1 b = q := by rw [hg1, Function.update_of_ne bw, gb]
  have h2 := (hy.mono (subset_univ S)).insert xnot (mem_univ z)
    (fun c hc e => hz (e ▸ hy.maps c hc))
    (fun c _ xc => by
      rcases xnbr c xc with rfl | rfl
      · rwa [g1a]
      · rwa [g1b])
  have all : Insert.insert x (Insert.insert w F) = C := by
    rw [Finset.insert_comm, hF, insert_erase xD,
      insert_erase wC]
  rw [all] at h2
  set g2 := Function.update g1 x z with hg2
  -- finally the leaves of the tree
  have leafnbr : ∀ s ∈ univ \ C, ∃ t ∈ C, t ≠ x ∧ ∀ c, T.Adj s c → c = t := by
    intro s hs
    rw [mem_sdiff, memC, not_not] at hs
    obtain ⟨t, st, uniq⟩ := degree_eq_one_iff_existsUnique_adj.1 hs.2
    have tC : t ∈ C := by
      rw [memC]
      intro one
      obtain ⟨t', -, uniq'⟩ := degree_eq_one_iff_existsUnique_adj.1 one
      obtain ⟨P, -⟩ := (hT.connected.preconnected s a).exists_isPath
      have aout : a ∉ ({s, t} : Set V) := by
        rintro (e | e)
        · exact (memC a).1 aC (e ▸ hs.2)
        · exact (memC a).1 aC (e ▸ one)
      obtain ⟨d, -, d1, d2⟩ := P.exists_boundary_dart ({s, t} : Set V) (Set.mem_insert _ _) aout
      apply d2
      rcases d1 with e | e
      · exact Or.inr (uniq _ (e ▸ d.adj))
      · have e' : d.fst = t := e
        exact Or.inl ((uniq' _ (e' ▸ d.adj)).trans (uniq' _ st.symm).symm)
    refine ⟨t, tC, fun e => ?_, uniq⟩
    have sC : s ∈ C := by
      rcases xnbr s (e ▸ st.symm) with h | h
      · exact h ▸ aC
      · exact h ▸ bC
    exact (memC s).1 sC hs.2
  choose! parent pmem pne puniq using leafnbr
  have inS : ∀ t ∈ C, t ≠ x → g2 t ∈ S := by
    intro t tC tx
    rw [hg2, Function.update_of_ne tx]
    apply hy.maps
    rw [← all, mem_insert] at tC
    exact tC.resolve_left tx
  obtain ⟨g3, -, h3⟩ := h2.leaves (S := univ \ C) disjoint_sdiff parent pmem
    (fun s hs c _ sc => puniq s hs c sc)
    (fun s hs => by
      have := high _ (inS _ (pmem s hs) (pne s hs))
      have e : nbrs G univ (g2 (parent s)) = G.neighborFinset (g2 (parent s)) :=
        (neighborFinset_eq_filter G).symm
      rw [add_comm, card_sdiff_add_card_eq_card (subset_univ C), card_univ, e,
        card_neighborFinset_eq_degree]
      exact this)
  rw [union_sdiff_of_subset (subset_univ C)] at h3
  exact contained_of_embeds h3

/-- The case of a tree with `k` edges and three leaves: the vertices of `S` need `k - 5`
neighbours in `S`. -/
theorem relay_three_leaves [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {w a x b : V}
    (wa : T.Adj w a) (ax : T.Adj a x) (xb : T.Adj x b) (ab : a ≠ b) (wx : w ≠ x)
    (xdeg : T.degree x = 2) (wcore : ∀ u, T.Adj w u → u ≠ a → T.degree u = 1)
    (wdeg : T.degree w ≠ 1) (bdeg : T.degree b ≠ 1)
    (leaves : #(univ.filter fun v => T.degree v = 1) = 3) (S : Finset W)
    (high : ∀ s ∈ S, Fintype.card V ≤ G.degree s + 1)
    (dense : ∀ s ∈ S, Fintype.card V ≤ #(nbrs G S s) + 6)
    {z p q : W} (hz : z ∉ S) (hp : p ∈ S) (hq : q ∈ S) (pq : p ≠ q) (npq : ¬ G.Adj p q)
    (zp : G.Adj z p) (zq : G.Adj z q) : T.IsContained G := by
  refine relay hT wa ax xb ab wx xdeg wcore wdeg bdeg S high (fun s hs => ?_) hz hp hq pq npq
    zp zq
  have split := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => T.degree v = 1)
  rw [leaves, card_univ] at split
  have := dense s hs
  change #(univ.filter fun v => ¬ T.degree v = 1) ≤ _
  omega

/-! ### A smallest counterexample -/

/-- The vertices of degree at least `k`. -/
def highs (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) : Finset W :=
  univ.filter fun v => k ≤ G.degree v

omit [DecidableEq V] in
/-- **Surplus-sensitive deletion.** In a host with no copy of `T` all of whose smaller
induced subgraphs with the median property do contain `T`, every nonempty set `X` of low
vertices lowers the degree of many high vertices below `k`. -/
theorem surplus (k : ℕ) (median : Fintype.card W ≤ 2 * #(highs G k)) (free : ¬ T.IsContained G)
    (minimal : ∀ Y : Finset W, Y.Nonempty → #Y < Fintype.card W →
      #Y ≤ 2 * #(Y.filter fun v => k ≤ #(nbrs G Y v)) → T.IsContained (G.induce (Y : Set W)))
    (X : Finset W) (hX : X.Nonempty) (low : Disjoint X (highs G k)) :
    #(highs G k) + #X + #(highs G k) <
      2 * #((highs G k).filter fun v => G.degree v - k < #(nbrs G X v)) + Fintype.card W := by
  by_contra h
  set H := highs G k with hH
  set B := H.filter fun v => G.degree v - k < #(nbrs G X v) with hB
  have cardY : #Xᶜ + #X = Fintype.card W := by rw [add_comm, card_add_card_compl]
  have Hpos : 0 < #H := by
    have := card_pos.2 hX
    have := card_le_univ X
    omega
  have sub : H ⊆ Xᶜ := fun v hv => mem_compl.2 fun c => disjoint_left.1 low c hv
  have Xpos := card_pos.2 hX
  have keep : H \ B ⊆ Xᶜ.filter fun v => k ≤ #(nbrs G Xᶜ v) := by
    intro v hv
    rw [mem_sdiff, hB, mem_filter, not_and, not_lt] at hv
    rw [mem_filter]
    refine ⟨sub hv.1, ?_⟩
    have le := hv.2 hv.1
    have deg : k ≤ G.degree v := by
      have := hv.1
      rw [hH, highs, mem_filter] at this
      exact this.2
    have split : #(nbrs G Xᶜ v) + #(nbrs G X v) = G.degree v := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      unfold nbrs
      rw [add_comm, ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right),
        ← filter_union, union_compl]
    omega
  have big := card_le_card keep
  have BH : #(H \ B) + #B = #H := card_sdiff_add_card_eq_card (filter_subset _ _)
  have med : #Xᶜ ≤ 2 * #(Xᶜ.filter fun v => k ≤ #(nbrs G Xᶜ v)) := by omega
  have found := minimal Xᶜ (card_pos.1 (lt_of_lt_of_le Hpos (card_le_card sub))) (by omega) med
  exact free (found.trans ⟨(Embedding.induce _).toCopy⟩)

omit [DecidableEq V] in
/-- In particular every low vertex has many neighbours of degree exactly `k`. -/
theorem many_tight_neighbours (k : ℕ) (median : Fintype.card W ≤ 2 * #(highs G k))
    (free : ¬ T.IsContained G)
    (minimal : ∀ Y : Finset W, Y.Nonempty → #Y < Fintype.card W →
      #Y ≤ 2 * #(Y.filter fun v => k ≤ #(nbrs G Y v)) → T.IsContained (G.induce (Y : Set W)))
    (v : W) (hv : v ∉ highs G k) :
    #(highs G k) + 1 + #(highs G k) <
      2 * #(univ.filter fun u => G.Adj v u ∧ G.degree u = k) + Fintype.card W := by
  have := surplus k median free minimal {v} (singleton_nonempty v)
    (disjoint_singleton_left.2 hv)
  have e : ((highs G k).filter fun u => G.degree u - k < #(nbrs G {v} u)) =
      univ.filter fun u => G.Adj v u ∧ G.degree u = k := by
    ext u
    simp only [highs, nbrs, filter_filter, mem_filter, mem_univ, true_and, filter_singleton]
    by_cases h : G.Adj u v
    · rw [ite_eq_left h, card_singleton]
      exact ⟨fun c => ⟨h.symm, by omega⟩, fun c => by omega⟩
    · rw [ite_eq_right h, card_empty]
      exact ⟨fun c => by omega, fun c => absurd c.1.symm h⟩
  rwa [e, card_singleton] at this

end HighDegreeCores
