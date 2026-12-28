import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Surface
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# A tree-decomposition of an embedded graph

Let `B` be a connected graph with a cellular embedding in a surface of Euler genus at most `g`, and take a
breadth-first search tree of `B`. The main result, `exists_decomposition`, is a tree-decomposition of
`B` in which every bag is the union of at most `2 g + 3` paths of the search tree that go to the root. Its
nodes are the flags of `B`. The tree consists of most of the pairs of flags at a corner, the pairs of flags at
the two ends of an edge, and the pairs of flags on the two sides of some edges outside the search tree
that link the faces.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph CellularEmbedding
open scoped Classical

universe u

/-! ## Breadth-first search -/

/-- A breadth-first search tree: every vertex other than the root has a parent, and the depths of adjacent
vertices differ by at most one. -/
structure Search {W : Type u} (B : SimpleGraph W) where
  /-- The root. -/
  root : W
  /-- The parent. -/
  par : W → W
  /-- The depth. -/
  dep : W → ℕ
  par_root : par root = root
  adj : ∀ v, v ≠ root → B.Adj v (par v)
  dep_par : ∀ v, v ≠ root → dep v = dep (par v) + 1
  dep_adj : ∀ u v, B.Adj u v → dep u ≤ dep v + 1

lemma exists_search {W : Type u} {B : SimpleGraph W} (hB : B.Connected) : Nonempty (Search B) := by
  obtain ⟨ρ⟩ := hB.nonempty
  have h : ∀ v, v ≠ ρ → ∃ w, B.Adj v w ∧ B.dist v ρ = B.dist w ρ + 1 := by
    intro v hv
    obtain ⟨p, hp⟩ := hB.exists_walk_length_eq_dist v ρ
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ w _ h p =>
      refine ⟨w, h, ?_⟩
      have h1 := dist_le p
      have h2 := hB.dist_triangle (u := v) (v := w) (w := ρ)
      rw [dist_eq_one_iff_adj.2 h] at h2
      rw [Walk.length_cons] at hp
      omega
  choose! p hp using h
  refine ⟨⟨ρ, fun v => if v = ρ then ρ else p v, fun v => B.dist v ρ, ite_eq_left rfl,
    fun v hv => ?_, fun v hv => ?_, fun u v huv => ?_⟩⟩
  · rw [ite_eq_right hv]; exact (hp v hv).1
  · rw [ite_eq_right hv]; exact (hp v hv).2
  · have := hB.dist_triangle (u := u) (v := v) (w := ρ)
    rw [dist_eq_one_iff_adj.2 huv] at this
    omega

namespace Search

variable {W : Type u} {B : SimpleGraph W} (T : Search B)

/-- `v` lies on the path from `w` to the root. -/
def Anc (v w : W) : Prop := ∃ i, T.par^[i] w = v

/-- The edges of the search tree. -/
def IsTreeEdge (e : Sym2 W) : Prop := ∃ v, v ≠ T.root ∧ e = s(v, T.par v)

variable {T}

lemma anc_refl (v : W) : T.Anc v v := ⟨0, rfl⟩

lemma Anc.of_ne {v w : W} (h : T.Anc v w) (hne : w ≠ v) : T.Anc v (T.par w) := by
  obtain ⟨_ | i, hi⟩ := h
  · exact absurd hi hne
  · exact ⟨i, hi⟩

lemma Anc.of_par {v w : W} (h : T.Anc v (T.par w)) : T.Anc v w := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, hi⟩

lemma Anc.trans {u v w : W} (h : T.Anc u v) (h' : T.Anc v w) : T.Anc u w := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := h'
  exact ⟨i + j, Function.iterate_add_apply _ _ _ _⟩

lemma Anc.ne_root {v w : W} (h : T.Anc v w) (hne : w ≠ v) : w ≠ T.root := by
  rintro rfl
  obtain ⟨i, hi⟩ := h
  exact hne ((Function.iterate_fixed T.par_root i).symm.trans hi)

lemma Anc.dep_le {v w : W} (h : T.Anc v w) : T.dep v ≤ T.dep w := by
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T.par^[i] w = T.root
    · rw [h] at ih ⊢; rwa [T.par_root]
    · have := T.dep_par _ h; omega

lemma Anc.eq_of_dep {v w : W} (h : T.Anc v w) (hd : T.dep w ≤ T.dep v) : v = w := by
  by_contra hne
  have h1 := (h.of_ne (Ne.symm hne)).dep_le
  have h2 := T.dep_par w (h.ne_root (Ne.symm hne))
  omega

lemma Anc.eq {v v' w : W} (h : T.Anc v w) (h' : T.Anc v' w) (hd : T.dep v = T.dep v') : v = v' := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := h'
  rcases le_total i j with hij | hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hij
    exact (Anc.eq_of_dep ⟨k, (Function.iterate_add_apply _ _ _ _).symm⟩ hd.le).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hij
    exact Anc.eq_of_dep ⟨k, (Function.iterate_add_apply _ _ _ _).symm⟩ hd.ge

lemma anc_root (w : W) : T.Anc T.root w := by
  induction hn : T.dep w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h : w = T.root
    · rw [h]; exact anc_refl _
    · have := T.dep_par w h
      exact (ih _ (by omega) (T.par w) rfl).of_par

end Search

/-! ## Flags that are connected -/

section Linked

variable {W : Type u} [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B)

lemma orb_induction {Φ : Type*} {σ τ : Φ → Φ} (hσ : ∀ a, σ (σ a) = a) (hτ : ∀ a, τ (τ a) = a)
    {p : Φ → Prop} (h1 : ∀ a, p a → p (σ a)) (h2 : ∀ a, p a → p (τ a)) {a b : Φ}
    (h : orb σ τ a b) (ha : p a) : p b :=
  (orb_iff (p := p) (fun a => ⟨h1 a, fun h => hσ a ▸ h1 _ h⟩)
    (fun a => ⟨h2 a, fun h => hτ a ▸ h2 _ h⟩) h).1 ha

/-- The boundary of a face stays connected if one corner is removed. -/
lemma face_linked (β : Setoid (Flag B)) (a : Flag B)
    (h1 : ∀ f, orb E.corner otherEnd a f → β f (otherEnd f))
    (h2 : ∀ f, orb E.corner otherEnd a f → f ≠ a → f ≠ E.corner a → β f (E.corner f)) :
    ∀ f, orb E.corner otherEnd a f → β a f := by
  let r := orb E.corner otherEnd
  let τ : Flag B → Flag B := fun f => if f = a ∨ f = E.corner a then f else E.corner f
  have hτ1 : ∀ f, (f = a ∨ f = E.corner a) → τ f = f := fun f h => ite_eq_left h
  have hτ2 : ∀ f, ¬ (f = a ∨ f = E.corner a) → τ f = E.corner f := fun f h => ite_eq_right h
  have hττ : ∀ f, τ (τ f) = f := by
    intro f
    by_cases h : f = a ∨ f = E.corner a
    · rw [hτ1 f h, hτ1 f h]
    · rw [hτ2 f h, hτ2, E.corner_corner]
      rintro (h' | h')
      · exact h (Or.inr (by rw [← h', E.corner_corner]))
      · exact h (Or.inl (by rw [← E.corner_corner f, h', E.corner_corner]))
  -- the corner at `a`
  have h3 : β a (E.corner a) := by
    obtain ⟨b, hb, hb', h⟩ := exists_fixed (σ := otherEnd) (τ := τ) otherEnd_otherEnd otherEnd_ne hττ
      (hτ1 a (Or.inl rfl))
    have h4 : r a b ∧ β a b := by
      refine orb_induction (p := fun f => r a f ∧ β a f) otherEnd_otherEnd hττ
        (fun f hf => ⟨r.trans' hf.1 (orb_right f), β.trans' hf.2 (h1 f hf.1)⟩) (fun f hf => ?_) h
        ⟨r.refl' _, β.refl' _⟩
      by_cases h' : f = a ∨ f = E.corner a
      · rwa [hτ1 f h']
      · rw [hτ2 f h']
        exact ⟨r.trans' hf.1 (orb_left f), β.trans' hf.2
          (h2 f hf.1 (fun h => h' (Or.inl h)) fun h => h' (Or.inr h))⟩
    by_cases h' : b = a ∨ b = E.corner a
    · rw [← h'.resolve_left hb]; exact h4.2
    · rw [hτ2 b h'] at hb'; exact absurd hb' (E.corner_ne b)
  intro f hf
  refine (orb_induction (p := fun f => r a f ∧ β a f) E.corner_corner otherEnd_otherEnd
    (fun f hf => ⟨r.trans' hf.1 (orb_left f), ?_⟩)
    (fun f hf => ⟨r.trans' hf.1 (orb_right f), β.trans' hf.2 (h1 f hf.1)⟩) hf
    ⟨r.refl' _, β.refl' _⟩).2
  by_cases h4 : f = a
  · rw [h4]; exact h3
  by_cases h5 : f = E.corner a
  · rw [h5, E.corner_corner]
  · exact β.trans' hf.2 (h2 f hf.1 h4 h5)

/-- The flags at the descendants of `v` are connected by the corners at these vertices, the edges between
them, and the changes of side at the edges that do not belong to the search tree. -/
lemma tree_linked (T : Search B) (β : Setoid (Flag B)) (v : W)
    (h1 : ∀ f, T.Anc v f.1.fst → β f (E.corner f))
    (h2 : ∀ f, T.Anc v f.1.fst → T.Anc v f.1.snd → β f (otherEnd f))
    (h3 : ∀ f, T.Anc v f.1.fst → ¬ T.IsTreeEdge f.1.edge → β f (otherSide f))
    {f f' : Flag B} (hf : T.Anc v f.1.fst) (hf' : T.Anc v f'.1.fst) : β f f' := by
  -- the edge from `w` to its parent
  let P : ∀ w, w ≠ T.root → B.Dart := fun w hw => ⟨(w, T.par w), T.adj w hw⟩
  -- one step at the vertex `w`, given the claim for its children
  have step : ∀ w, T.Anc v w →
      (∀ c (hc : c ≠ T.root), T.Anc v c → T.dep c = T.dep w + 1 → β (P c hc, true) (P c hc, false)) →
      ∀ f : Flag B, f.1.fst = w → (w ≠ T.root → f.1.snd ≠ T.par w) → β f (otherSide f) := by
    rintro w hw ih ⟨d, s⟩ rfl hpar
    by_cases ht : T.IsTreeEdge d.edge
    · obtain ⟨c, hc, he⟩ := ht
      rcases (dart_edge_eq_iff d (P c hc)).1 he with rfl | rfl
      · exact absurd rfl (hpar hc)
      · have hc1 : T.Anc v c := Search.Anc.of_par hw
        have h4 := ih c hc hc1 (T.dep_par c hc)
        have h5 : ∀ s, β ((P c hc).symm, s) (P c hc, s) := fun s => h2 ((P c hc).symm, s) hw hc1
        cases s
        · exact β.trans' (h5 false) (β.trans' (β.symm' h4) (β.symm' (h5 true)))
        · exact β.trans' (h5 true) (β.trans' h4 (β.symm' (h5 false)))
    · exact h3 _ hw ht
  -- the two sides of the edge to the parent
  obtain ⟨M, hM⟩ : ∃ M, ∀ w, T.dep w ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range T.dep).bddAbove
    exact ⟨M, fun w => hM ⟨w, rfl⟩⟩
  have key : ∀ n w, M - T.dep w = n → T.Anc v w → ∀ hw : w ≠ T.root,
      β (P w hw, true) (P w hw, false) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn hvw hw
      let τ : Flag B → Flag B := fun f => if f.1.edge = (P w hw).edge then f else otherSide f
      have hτ1 : ∀ f : Flag B, f.1.edge = (P w hw).edge → τ f = f := fun f h => ite_eq_left h
      have hτ2 : ∀ f : Flag B, f.1.edge ≠ (P w hw).edge → τ f = otherSide f :=
        fun f h => ite_eq_right h
      have hττ : ∀ f, τ (τ f) = f := by
        intro f
        by_cases h : f.1.edge = (P w hw).edge
        · rw [hτ1 f h, hτ1 f h]
        · rw [hτ2 f h, hτ2 _ (by exact h), otherSide_otherSide]
      obtain ⟨b, hb, hb', h⟩ := exists_fixed (σ := E.corner) (τ := τ) E.corner_corner E.corner_ne hττ
        (a := (P w hw, true)) (hτ1 _ rfl)
      have h4 : b.1.fst = w ∧ β (P w hw, true) b := by
        refine orb_induction (p := fun f => f.1.fst = w ∧ β (P w hw, true) f) E.corner_corner hττ
          (fun f hf => ⟨(E.corner_fst f).trans hf.1, β.trans' hf.2 (h1 f (hf.1 ▸ hvw))⟩)
          (fun f hf => ?_) h ⟨rfl, β.refl' _⟩
        by_cases h' : f.1.edge = (P w hw).edge
        · rwa [hτ1 f h']
        · rw [hτ2 f h']
          refine ⟨hf.1, β.trans' hf.2 (step w hvw (fun c hc hc1 hc2 => ?_) f hf.1 fun _ h5 => h' ?_)⟩
          · exact ih _ (by have := hM c; omega) c rfl hc1 hc
          · obtain ⟨⟨d, hd⟩, s⟩ := f
            exact congrArg₂ (fun x y => s(x, y)) hf.1 h5
      have h5 : b.1.edge = (P w hw).edge := by
        by_contra h5
        rw [hτ2 b h5] at hb'
        exact otherSide_ne b hb'
      obtain ⟨d, s⟩ := b
      rcases (dart_edge_eq_iff d (P w hw)).1 h5 with rfl | rfl
      · cases s
        · exact h4.2
        · exact absurd rfl hb
      · exact absurd h4.1.symm (T.adj w hw).ne
  -- all flags at one vertex
  have vert : ∀ w, T.Anc v w → ∀ f f' : Flag B, f.1.fst = w → f'.1.fst = w → β f f' := by
    intro w hw f f' hf hf'
    refine (orb_induction (p := fun f' => f'.1.fst = w ∧ β f f') E.corner_corner otherSide_otherSide
      (fun f hf => ⟨(E.corner_fst f).trans hf.1, β.trans' hf.2 (h1 f (hf.1 ▸ hw))⟩)
      (fun f hf => ⟨hf.1, β.trans' hf.2 ?_⟩) (E.cyclic f f' (hf.trans hf'.symm)) ⟨hf, β.refl' _⟩).2
    by_cases h : w ≠ T.root ∧ f.1.snd = T.par w
    · have hr := h.1
      have h4 := key _ w rfl hw hr
      obtain ⟨d, s⟩ := f
      have h5 : d = P w hr := Dart.ext _ _ (Prod.ext hf.1 h.2)
      subst h5
      cases s
      · exact β.symm' h4
      · exact h4
    · exact step w hw (fun c hc hc1 _ => key _ c rfl hc1 hc) f hf.1 fun h4 h5 => h ⟨h4, h5⟩
  -- the way to `v`
  have up : ∀ i, ∀ f : Flag B, T.par^[i] f.1.fst = v → ∃ f' : Flag B, f'.1.fst = v ∧ β f f' := by
    intro i
    induction i with
    | zero => exact fun f hf => ⟨f, hf, β.refl' _⟩
    | succ i ih =>
      intro f hf
      by_cases hne : f.1.fst = v
      · exact ⟨f, hne, β.refl' _⟩
      have hw : T.Anc v f.1.fst := ⟨i + 1, hf⟩
      have hr := hw.ne_root hne
      obtain ⟨f', h4, h5⟩ := ih ((P _ hr).symm, true) hf
      refine ⟨f', h4, β.trans' (vert _ hw f (P _ hr, true) rfl rfl) (β.trans' ?_ h5)⟩
      exact h2 (P _ hr, true) hw (hw.of_ne hne)
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hf'
  obtain ⟨a, ha, ha'⟩ := up i f hi
  obtain ⟨b, hb, hb'⟩ := up j f' hj
  exact β.trans' ha' (β.trans' (vert v (Search.anc_refl v) a b ha hb) (β.symm' hb'))

end Linked

/-! ## Counting -/

/-- If the pairs `(p d, q d)` link the classes of `r`, then some of them, fewer than the number of classes,
do. -/
lemma exists_linking {Φ D : Type*} [Finite Φ] [Nonempty Φ] (p q : D → Φ) (n : ℕ) :
    ∀ r : Setoid Φ, classes r ≤ n + 1 →
    (∀ s : Setoid Φ, (∀ {x y}, r x y → s x y) → (∀ d, s (p d) (q d)) → ∀ x y, s x y) →
    ∃ Q : Finset D, Q.card ≤ n ∧
      ∀ s : Setoid Φ, (∀ {x y}, r x y → s x y) → (∀ d ∈ Q, s (p d) (q d)) → ∀ x y, s x y := by
  induction n with
  | zero =>
    intro r hr _
    refine ⟨∅, le_rfl, fun s hs _ x y => hs (Quotient.exact (s := r) ?_)⟩
    exact (Finite.card_le_one_iff_subsingleton.1 hr).elim _ _
  | succ n ih =>
    intro r hr h
    by_cases h' : ∀ d, r (p d) (q d)
    · exact ⟨∅, Nat.zero_le _, fun s hs _ x y => hs (h r id h' x y)⟩
    · push Not at h'
      obtain ⟨d, hd⟩ := h'
      have h1 := classes_link_lt hd
      obtain ⟨Q, h2, h3⟩ := ih (link r (p d) (q d)) (by omega) fun s hs => h s fun hr => hs (le_link hr)
      refine ⟨insert d Q, (Finset.card_insert_le _ _).trans (by omega), fun s hs hQ => h3 s ?_ ?_⟩
      · exact fun h4 => of_link hs (hQ d (Finset.mem_insert_self _ _)) h4
      · exact fun e he => hQ e (Finset.mem_insert_of_mem he)

/-- The pairs of an involution without fixed points. -/
lemma two_mul_card_pairs_le {Φ : Type*} [DecidableEq (Sym2 Φ)] (σ : Φ → Φ) (hσ : ∀ a, σ (σ a) = a) (hσ' : ∀ a, σ a ≠ a)
    (s : Finset Φ) (hs : ∀ a ∈ s, σ a ∈ s) : 2 * (s.image fun a => s(a, σ a)).card ≤ s.card := by
  refine Finset.mul_card_image_le_card s 2 fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  rw [← Finset.card_pair (hσ' a).symm]
  refine Finset.card_le_card fun b hb => ?_
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact Finset.mem_filter.2 ⟨ha, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 hb
    exact Finset.mem_filter.2 ⟨hs a ha, by rw [hσ]; exact Sym2.eq_swap⟩

/-! ## The decomposition -/

/-- The set `S` is connected in `J` if any two of its elements are connected by a relation that is
generated by edges of `J` inside `S`. -/
lemma preconnected_induce {Φ : Type*} {J : SimpleGraph Φ} {S : Set Φ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ β : Setoid Φ, (∀ x ∈ S, ∀ y ∈ S, J.Adj x y → β x y) → β a b) :
    (J.induce S).Preconnected := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let β : Setoid Φ :=
    { r := fun x y => x = y ∨ ∃ (hx : x ∈ S) (hy : y ∈ S), (J.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩
      iseqv := by
        refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
        · rintro x y (h | ⟨hx, hy, h⟩)
          · exact Or.inl h.symm
          · exact Or.inr ⟨hy, hx, h.symm⟩
        · rintro x y z (rfl | ⟨hx, hy, h⟩) (rfl | ⟨hy', hz, h'⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hy', hz, h'⟩
          · exact Or.inr ⟨hx, hy, h⟩
          · exact Or.inr ⟨hx, hz, h.trans h'⟩ }
  rcases h a ha b hb β fun x hx y hy hxy => Or.inr ⟨hx, hy, Adj.reachable hxy⟩ with h | ⟨_, _, h⟩
  · subst h; exact .rfl
  · exact h

/-- **The tree-decomposition.** The nodes are the flags of `B`, and the bag of the flag `f` consists of all
vertices on the paths of the search tree from the vertices in `tops f` to the root. -/
theorem exists_decomposition {W : Type u} [Finite W] {B : SimpleGraph W} (E : CellularEmbedding B)
    (T : Search B) (hW : ∀ v, ∃ w, B.Adj v w) {g : ℕ}
    (hE : Nat.card B.edgeSet + 2 ≤ Nat.card W + E.numFaces + g) :
    ∃ (J : SimpleGraph (Flag B)) (tops : Flag B → Finset W), J.IsTree ∧
      (∀ f, (tops f).card ≤ 2 * g + 3) ∧
      (∀ v, {f | ∃ w ∈ tops f, T.Anc v w}.Nonempty) ∧
      (∀ v, (J.induce {f | ∃ w ∈ tops f, T.Anc v w}).Preconnected) ∧
      ∀ u v, B.Adj u v → ({f | ∃ w ∈ tops f, T.Anc u w} ∩ {f | ∃ w ∈ tops f, T.Anc v w}).Nonempty := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite (Flag B)
  have := Fintype.ofFinite B.Dart
  have := Fintype.ofFinite B.edgeSet
  obtain ⟨z₀, hz₀⟩ := hW T.root
  have : Nonempty (Flag B) := ⟨(⟨(_, _), hz₀⟩, true)⟩
  -- the faces and a corner of every face
  let r : Setoid (Flag B) := orb E.corner otherEnd
  let anchor : Flag B → Flag B := fun f => (Quotient.mk r f).out
  have ha1 : ∀ f, r (anchor f) f := fun f => Quotient.mk_out (s := r) f
  have ha2 : ∀ {f f'}, r f f' → anchor f = anchor f' := fun h =>
    congrArg Quotient.out (Quotient.sound h)
  have : Finite (Quotient r) := Quotient.finite r
  have := Fintype.ofFinite (Quotient r)
  -- a direction for every edge outside the search tree
  have hdart : ∀ e : B.edgeSet, ∃ d : B.Dart, d.edge = e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x, y), he⟩, rfl⟩
  choose dart hdart using hdart
  let O : Finset B.Dart := (Finset.univ.filter fun e : B.edgeSet => ¬ T.IsTreeEdge e).image dart
  have hO : ∀ d : B.Dart, ¬ T.IsTreeEdge d.edge → ∃ d' ∈ O, d'.edge = d.edge := fun d hd =>
    ⟨dart ⟨d.edge, d.edge_mem⟩, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩,
      rfl⟩, hdart _⟩
  have hOcard : O.card + Nat.card W ≤ Nat.card B.edgeSet + 1 := by
    have h1 : O.card ≤ (Finset.univ.filter fun e : B.edgeSet => ¬ T.IsTreeEdge e).card :=
      Finset.card_image_le
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B.edgeSet))
      fun e => T.IsTreeEdge e
    have h3 : (Finset.univ.erase T.root).card ≤
        (Finset.univ.filter fun e : B.edgeSet => T.IsTreeEdge e).card := by
      refine Finset.card_le_card_of_injOn
        (fun v => if h : v ≠ T.root then ⟨s(v, T.par v), (mem_edgeSet B).2 (T.adj v h)⟩
          else ⟨s(T.root, z₀), (mem_edgeSet B).2 hz₀⟩) ?_ ?_
      · intro v hv
        have hv := (Finset.mem_erase.1 hv).1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, ?_⟩
        exact congrArg Subtype.val (dite_eq_left hv)
      · intro v hv w hw h
        have hv := (Finset.mem_erase.1 hv).1
        have hw := (Finset.mem_erase.1 hw).1
        dsimp only at h
        rw [dite_eq_left hv, dite_eq_left hw] at h
        rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with h | ⟨h4, h5⟩
        · exact h.1
        · have h6 := T.dep_par v hv
          have h7 := T.dep_par w hw
          rw [h5] at h6
          rw [← h4] at h7
          omega
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h3
    rw [Finset.card_univ] at h2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  -- some of these edges link all faces
  have hside : ∀ (β : Setoid (Flag B)) (f : Flag B) (d : B.Dart), d.edge = f.1.edge →
      β f (otherEnd f) → β (otherSide f) (otherEnd (otherSide f)) → β (d, true) (d, false) →
      β f (otherSide f) := by
    rintro β ⟨d', s⟩ d hd h1 h2 h3
    have h4 : ∀ s, β (d, s) (d, !s) := by
      rintro (_ | _)
      · exact β.symm' h3
      · exact h3
    rcases (dart_edge_eq_iff d d').1 hd with rfl | rfl
    · exact h4 s
    · exact β.trans' h1 (β.trans' (h4 s) (β.symm' h2))
  obtain ⟨Q, hQcard, hQ⟩ := exists_linking (Φ := Flag B) (D := O) (fun d => (d.1, true))
    (fun d => (d.1, false)) (classes r - 1) r (by omega) (by
      intro s hs hd f f'
      refine tree_linked E T s T.root (fun f _ => hs (orb_left f)) (fun f _ _ => hs (orb_right f))
        (fun f _ hf => ?_) (Search.anc_root _) (Search.anc_root _)
      obtain ⟨d, h1, h2⟩ := hO f.1 hf
      exact hside s f d h2 (hs (orb_right _)) (hs (orb_right _)) (hd ⟨d, h1⟩))
  -- the tree
  let S₁ : Finset (Flag B) := Finset.univ.filter fun f => f ≠ anchor f ∧ f ≠ E.corner (anchor f)
  let J : SimpleGraph (Flag B) := fromEdgeSet
    ((S₁.image fun f => s(f, E.corner f)) ∪ (Finset.univ.image fun f => s(f, otherEnd f)) ∪
      Q.image fun d => s((d.1, true), (d.1, false)) : Finset (Sym2 (Flag B)))
  have hJ1 : ∀ f, f ≠ anchor f → f ≠ E.corner (anchor f) → J.Adj f (E.corner f) := fun f h1 h2 =>
    (fromEdgeSet_adj _).2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)), (E.corner_ne f).symm⟩
  have hJ2 : ∀ f, J.Adj f (otherEnd f) := fun f =>
    (fromEdgeSet_adj _).2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨f, Finset.mem_univ _, rfl⟩)), (otherEnd_ne f).symm⟩
  have hJ3 : ∀ d ∈ Q, J.Adj (d.1, true) (d.1, false) := fun d hd =>
    (fromEdgeSet_adj _).2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, rfl⟩), by simp⟩
  -- the faces are connected in the tree
  have hface : ∀ (β : Setoid (Flag B)) (f : Flag B),
      (∀ x, r f x → ∀ y, r f y → J.Adj x y → β x y) → ∀ f', r f f' → β f f' := by
    intro β f h
    have h1 : ∀ x, r (anchor f) x → r f x := fun x hx => r.trans' (r.symm' (ha1 f)) hx
    have h2 : ∀ x, r (anchor f) x → β (anchor f) x := by
      refine face_linked E β (anchor f) (fun x hx => ?_) (fun x hx h3 h4 => ?_)
      · exact h x (h1 x hx) _ (h1 _ (r.trans' hx (orb_right x))) (hJ2 x)
      · have h5 := ha2 (h1 x hx)
        exact h x (h1 x hx) _ (h1 _ (r.trans' hx (orb_left x))) (hJ1 x (h5 ▸ h3) (h5 ▸ h4))
    exact fun f' hf' => β.trans' (β.symm' (h2 f (ha1 f))) (h2 f' (r.trans' (ha1 f) hf'))
  have hJconn : ∀ β : Setoid (Flag B), (∀ x y, J.Adj x y → β x y) → ∀ x y, β x y := by
    intro β h
    exact hQ β (fun {x y} hxy => hface β x (fun x _ y _ => h x y) y hxy) fun d hd => h _ _ (hJ3 d hd)
  have hJpre : J.Preconnected := hJconn J.reachableSetoid fun x y h => h.reachable
  have hS₁ : 2 * (S₁.image fun f => s(f, E.corner f)).card + 2 * classes r ≤
      Fintype.card (Flag B) := by
    have h1 := two_mul_card_pairs_le E.corner E.corner_corner E.corner_ne S₁ (by
      intro f hf
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hf
      have h3 : anchor (E.corner f) = anchor f := (ha2 (orb_left f)).symm
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩ <;> rw [h3]
      · exact fun h => h2 (by rw [← h, E.corner_corner])
      · exact fun h => h1 ((E.corner_corner f).symm.trans
          ((congrArg E.corner h).trans (E.corner_corner _))))
    let c : Quotient r × Bool → Flag B := fun p => if p.2 then p.1.out else E.corner p.1.out
    have hc : Function.Injective c := by
      have h4 : ∀ p, Quotient.mk r (c p) = p.1 := by
        rintro ⟨q, _ | _⟩
        · exact (Quotient.sound (r.symm' (orb_left q.out))).trans q.out_eq
        · exact q.out_eq
      intro p p' h
      have h5 : p.1 = p'.1 := by rw [← h4 p, h, h4]
      obtain ⟨q, s⟩ := p
      obtain ⟨q', s'⟩ := p'
      obtain rfl : q = q' := h5
      cases s <;> cases s'
      · rfl
      · exact absurd h (E.corner_ne _)
      · exact absurd h.symm (E.corner_ne _)
      · rfl
    have h2 : (Finset.univ.image c).card ≤ S₁ᶜ.card := by
      refine Finset.card_le_card fun f hf => ?_
      obtain ⟨⟨q, s⟩, -, rfl⟩ := Finset.mem_image.1 hf
      have h4 : anchor q.out = q.out := congrArg Quotient.out q.out_eq
      rw [Finset.mem_compl]
      intro h5
      obtain ⟨-, h6, h7⟩ := Finset.mem_filter.1 h5
      cases s
      · refine h7 ?_
        show E.corner q.out = E.corner (anchor (E.corner q.out))
        rw [← ha2 (orb_left q.out), h4]
      · exact h6 h4.symm
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Finset.card_compl] at h2
    have h3 := Finset.card_le_univ S₁
    unfold classes
    rw [Nat.card_eq_fintype_card]
    omega
  have hS₂ := two_mul_card_pairs_le (Φ := Flag B) otherEnd otherEnd_otherEnd otherEnd_ne
    Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hS₂
  have hJcard : Nat.card J.edgeSet ≤ (S₁.image fun f => s(f, E.corner f)).card +
      (Finset.univ.image fun f : Flag B => s(f, otherEnd f)).card + Q.card := by
    refine le_trans ?_ ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
      (Finset.card_image_le (s := Q) (f := fun d => s(((d.1, true) : Flag B), (d.1, false))))))
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun e => ⟨e.1, ?_⟩) fun a b h => ?_
    · exact ((Set.ext_iff.1 (edgeSet_fromEdgeSet _) e.1).1 e.2).1
    · exact Subtype.ext (congrArg (fun x => x.1) h)
  have : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.arbitrary _)⟩
  have hclasses : 1 ≤ classes r := Nat.card_pos (α := Quotient r)
  have hJc : J.Connected := ⟨hJpre⟩
  have hle := hJc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hle
  have hJtree : J.IsTree := by
    refine isTree_iff_connected_and_card.2 ⟨hJc, ?_⟩
    rw [Nat.card_eq_fintype_card (α := Flag B)]
    omega
  -- the bags
  let Z : Finset B.Dart := O \ Q.image Subtype.val
  have hZ : Z.card ≤ g := by
    have h1 : (Q.image Subtype.val).card = Q.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have h2 : Z.card = O.card - (Q.image Subtype.val).card :=
      Finset.card_sdiff_of_subset fun d hd => by
        obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hd
        exact d.2
    have h3 : E.numFaces = classes r := rfl
    omega
  let tops : Flag B → Finset W := fun f => {f.1.fst, f.1.snd, (anchor f).1.fst} ∪
    (Z.image (fun d => d.fst) ∪ Z.image fun d => d.snd)
  have ht1 : ∀ f, f.1.fst ∈ tops f := fun f => Finset.mem_union_left _ (by simp)
  have ht2 : ∀ f, f.1.snd ∈ tops f := fun f => Finset.mem_union_left _ (by simp)
  have ht3 : ∀ f, (anchor f).1.fst ∈ tops f := fun f => Finset.mem_union_left _ (by simp)
  refine ⟨J, tops, hJtree, fun f => ?_, fun v => ?_, fun v => ?_, fun u v huv => ?_⟩
  · have h1 := Finset.card_union_le {f.1.fst, f.1.snd, (anchor f).1.fst}
      (Z.image (fun d => d.fst) ∪ Z.image fun d => d.snd)
    have h2 := Finset.card_union_le (Z.image (fun d => d.fst)) (Z.image fun d => d.snd)
    have h3 := Finset.card_image_le (s := Z) (f := fun d => d.fst)
    have h4 := Finset.card_image_le (s := Z) (f := fun d => d.snd)
    have h5 := Finset.card_le_three (a := f.1.fst) (b := f.1.snd) (c := (anchor f).1.fst)
    show (_ ∪ _ : Finset W).card ≤ _
    omega
  · obtain ⟨w, hw⟩ := hW v
    exact ⟨(⟨(v, w), hw⟩, true), v, ht1 (⟨(v, w), hw⟩, true), Search.anc_refl v⟩
  · refine preconnected_induce fun a ha b hb β hβ => ?_
    by_cases hv : ∃ d ∈ Z, T.Anc v d.fst ∨ T.Anc v d.snd
    · -- the vertex `v` is in all bags
      have h1 : ∀ f, ∃ w ∈ tops f, T.Anc v w := by
        obtain ⟨d, hd, h1 | h1⟩ := hv
        · exact fun f => ⟨_, Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨d, hd, rfl⟩)), h1⟩
        · exact fun f => ⟨_, Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨d, hd, rfl⟩)), h1⟩
      exact hJconn β (fun x y => hβ x (h1 x) y (h1 y)) a b
    push Not at hv
    -- a face whose corner is at a descendant of `v`
    have hfv : ∀ f, T.Anc v (anchor f).1.fst → ∀ f', r f f' → β f f' := by
      intro f hf
      have h1 : ∀ x, r f x → ∃ w ∈ tops x, T.Anc v w := fun x hx => ⟨_, ht3 x, ha2 hx ▸ hf⟩
      exact hface β f fun x hx y hy => hβ x (h1 x hx) y (h1 y hy)
    have hend : ∀ f : Flag B, T.Anc v f.1.fst → β f (otherEnd f) := fun f hf =>
      hβ f ⟨_, ht1 f, hf⟩ _ ⟨_, ht2 (otherEnd f), hf⟩ (hJ2 f)
    have hend' : ∀ f : Flag B, T.Anc v f.1.snd → β f (otherEnd f) := fun f hf =>
      β.symm' (by have := hend (otherEnd f) hf; rwa [otherEnd_otherEnd] at this)
    have hall : ∀ f f' : Flag B, T.Anc v f.1.fst → T.Anc v f'.1.fst → β f f' := by
      intro f f' hf hf'
      refine tree_linked E T β v (fun f hf => ?_) (fun f hf _ => hend f hf) (fun f hf h => ?_) hf hf'
      · by_cases h1 : T.Anc v (anchor f).1.fst
        · exact hfv f h1 _ (orb_left f)
        · refine hβ f ⟨_, ht1 f, hf⟩ _ ⟨_, ht1 (E.corner f), (E.corner_fst f).symm ▸ hf⟩ (hJ1 f ?_ ?_)
          · exact fun h2 => h1 (h2 ▸ hf)
          · exact fun h2 => h1 (by rw [← E.corner_fst, ← h2]; exact hf)
      · obtain ⟨d, hd, hde⟩ := hO f.1 h
        have h1 : T.Anc v d.fst ∨ T.Anc v d.snd := by
          rcases (dart_edge_eq_iff d f.1).1 hde with rfl | rfl
          · exact Or.inl hf
          · exact Or.inr hf
        have h2 : (⟨d, hd⟩ : O) ∈ Q := by
          by_contra h3
          have h4 := hv d (Finset.mem_sdiff.2 ⟨hd, fun h4 => ?_⟩)
          · exact h1.elim h4.1 h4.2
          · obtain ⟨d', h5, rfl⟩ := Finset.mem_image.1 h4
            exact h3 h5
        refine hside β f d hde (hend f hf) (hend (otherSide f) hf) ?_
        have h3 : ∀ s, ∃ w ∈ tops (d, s), T.Anc v w := fun s =>
          h1.elim (fun h => ⟨_, ht1 (d, s), h⟩) fun h => ⟨_, ht2 (d, s), h⟩
        exact hβ _ (h3 true) _ (h3 false) (hJ3 _ h2)
    have hto : ∀ f, (∃ w ∈ tops f, T.Anc v w) → ∃ f' : Flag B, T.Anc v f'.1.fst ∧ β f f' := by
      rintro f ⟨w, hw, hvw⟩
      rcases Finset.mem_union.1 hw with hw | hw
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨f, hvw, β.refl' _⟩
        · exact ⟨otherEnd f, hvw, hend' f hvw⟩
        · exact ⟨anchor f, hvw, hfv f hvw _ (r.symm' (ha1 f))⟩
      · exfalso
        rcases Finset.mem_union.1 hw with hw | hw <;> obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hw
        · exact (hv d hd).1 hvw
        · exact (hv d hd).2 hvw
    obtain ⟨a', ha', h1⟩ := hto a ha
    obtain ⟨b', hb', h2⟩ := hto b hb
    exact β.trans' h1 (β.trans' (hall a' b' ha' hb') (β.symm' h2))
  · exact ⟨(⟨(u, v), huv⟩, true), ⟨u, ht1 (⟨(u, v), huv⟩, true), Search.anc_refl u⟩,
      v, ht2 (⟨(u, v), huv⟩, true), Search.anc_refl v⟩

end TreeAlphaFragileIndependenceDegeneracy
