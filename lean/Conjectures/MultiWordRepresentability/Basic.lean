import Conjectures.SimplifiedDeBruijn
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Covering numbers of graphs by word-representable and by comparability graphs

Word-representability is `SimplifiedDeBruijn.WordRepresentable`, defined by alternation in
words. `SimplifiedDeBruijn.wordRepresentable_iff_semiTransitive` is the theorem of
Halldórsson, Kitaev and Pyatkin that this is the same as having a semi-transitive
orientation. The arguments use orientations (`Semi`).

`mu G` and `cc G` are the least numbers of word-representable graphs and of comparability
graphs with union `G`; the graphs are subgraphs of `G` and may have fewer vertices.
`mu_le_iff` and `cc_le_iff` pass to spanning graphs.
-/

namespace MultiWordRepresentability

open Relation SimpleGraph
open SimplifiedDeBruijn (SemiTransitive WordRepresentable wordRepresentable_iff_semiTransitive)

universe u v w

/-! ## Definitions -/

open Classical in
/-- Some word over the vertices has the property that two letters alternate in it exactly
when they are adjacent. -/
def IsWordRep {V : Type u} (G : SimpleGraph V) : Prop := WordRepresentable G

/-- The edges are the comparable pairs of a partial order. -/
def IsComparability {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ P : PartialOrder V, ∀ x y, G.Adj x y ↔ P.lt x y ∨ P.lt y x

/-- The least number of subgraphs of `G` with the property `P` whose union is `G`. -/
noncomputable def coverNumber (P : ∀ V : Type u, SimpleGraph V → Prop) {V : Type u}
    (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H : Fin k → G.Subgraph, ⨆ i, H i = ⊤ ∧ ∀ i, P _ (H i).coe}

/-- The multi-word-representation number: the least number of word-representable graphs
whose union is `G`. -/
noncomputable def mu {V : Type u} (G : SimpleGraph V) : ℕ := coverNumber (fun _ H => IsWordRep H) G

/-- The least number of comparability graphs whose union is `G`. -/
noncomputable def cc {V : Type u} (G : SimpleGraph V) : ℕ :=
  coverNumber (fun _ H => IsComparability H) G

/-- `G` is not word-representable, but every proper induced subgraph is. -/
def IsMinimalNonWordRep {V : Type u} (G : SimpleGraph V) : Prop :=
  ¬ IsWordRep G ∧ ∀ s : Set V, s ≠ Set.univ → IsWordRep (G.induce s)

/-- The lexicographic product: every vertex of `G₁` is replaced by a copy of `G₂`. -/
def lex {V : Type u} {W : Type v} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj a b := G₁.Adj a.1 b.1 ∨ a.1 = b.1 ∧ G₂.Adj a.2 b.2
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.2.ne rfl⟩

/-- The corona product: every vertex of `G₁` is joined to all vertices of its own copy
of `G₂`. -/
def corona {V : Type u} {W : Type v} (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    SimpleGraph (V ⊕ V × W) where
  Adj a b := match a, b with
    | .inl x, .inl y => G₁.Adj x y
    | .inl x, .inr b => x = b.1
    | .inr a, .inl y => a.1 = y
    | .inr a, .inr b => a.1 = b.1 ∧ G₂.Adj a.2 b.2
  symm := ⟨by
    rintro (x | a) (y | b) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact h.ne rfl
    · exact h.2.ne rfl⟩

/-! ## Semi-transitive orientations -/

/-- `G` has a semi-transitive orientation. -/
def Semi {V : Type u} (G : SimpleGraph V) : Prop := ∃ D, SemiTransitive G D

theorem isWordRep_iff_semi {V : Type u} [Finite V] {G : SimpleGraph V} :
    IsWordRep G ↔ Semi G := by
  classical
  exact wordRepresentable_iff_semiTransitive G

section Semi

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {D : V → V → Prop}

/-- A directed path with prescribed intermediate vertices, as a list. -/
theorem exists_chain {a b : V} (h : ReflTransGen D a b) :
    ∃ p : List V, (a :: p).IsChain D ∧ (a :: p).getLast? = some b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp⟩
  | @head a c hac _ ih =>
    obtain ⟨p, hp, hl⟩ := ih
    exact ⟨c :: p, List.isChain_cons_cons.2 ⟨hac, hp⟩, by simpa using hl⟩

theorem chain_append {p q : List V} {b : V} (hp : p.IsChain D) (hl : p.getLast? = some b)
    (hq : (b :: q).IsChain D) : (p ++ q).IsChain D := by
  refine List.isChain_append.2 ⟨hp, ?_, ?_⟩
  · exact hq.tail
  · intro x hx y hy
    rw [hl] at hx
    obtain rfl : b = x := by simpa using hx
    cases q with
    | nil => simp at hy
    | cons c q =>
      obtain rfl : c = y := by simpa using hy
      exact (List.isChain_cons_cons.1 hq).1

theorem getLast?_append_of {p q : List V} {b c : V} (hl : p.getLast? = some b)
    (hq : (b :: q).getLast? = some c) : (p ++ q).getLast? = some c := by
  cases q with
  | nil => simp_all
  | cons d q => rw [List.getLast?_append]; simp_all

/-- On a directed path whose ends are joined by an arc, all arcs are present. -/
theorem short (h : SemiTransitive G D) {a x y b : V} (hab : D a b) (h₁ : ReflTransGen D a x)
    (h₂ : TransGen D x y) (h₃ : ReflTransGen D y b) : D x y := by
  obtain ⟨z, hxz, hzy⟩ := TransGen.head'_iff.1 h₂
  obtain ⟨p, hp, hpl⟩ := exists_chain h₁
  obtain ⟨q, hq, hql⟩ := exists_chain hzy
  obtain ⟨r, hr, hrl⟩ := exists_chain h₃
  have hq' : (x :: z :: q).IsChain D := List.isChain_cons_cons.2 ⟨hxz, hq⟩
  have hql' : (x :: z :: q).getLast? = some y := by simpa using hql
  have h1 := chain_append hq' hql' hr
  have h2 := chain_append hp hpl (q := z :: q ++ r) h1
  have h3 := getLast?_append_of hql' hrl
  have h4 := getLast?_append_of hpl (q := z :: q ++ r) h3
  have h5 := h.shortcutFree _ h2 a b (by simp) h4 hab
  rw [List.pairwise_append] at h5
  have hx : x ∈ a :: p := List.mem_of_getLast? hpl
  have hy : y ∈ z :: q := List.mem_of_getLast? hql
  exact h5.2.2 x hx y (List.mem_append_left _ hy)

theorem pairwise_of_short (hs : ∀ a x y b, D a b → ReflTransGen D a x → TransGen D x y →
    ReflTransGen D y b → D x y) (a b : V) (hab : D a b) : ∀ (p : List V) (x : V),
    ReflTransGen D a x → (x :: p).IsChain D → (x :: p).getLast? = some b →
      (x :: p).Pairwise D := by
  have reach : ∀ (p : List V) (x : V), (x :: p).IsChain D → (x :: p).getLast? = some b →
      ∀ y ∈ x :: p, ReflTransGen D x y ∧ ReflTransGen D y b := by
    intro p
    induction p with
    | nil =>
      intro x _ hl y hy
      obtain rfl : x = b := by simpa using hl
      obtain rfl : y = x := by simpa using hy
      exact ⟨.refl, .refl⟩
    | cons c p ih =>
      intro x hc hl y hy
      obtain ⟨hxc, hc⟩ := List.isChain_cons_cons.1 hc
      have ih := ih c hc (by simpa using hl)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨.refl, .head hxc (ih c (by simp)).2⟩
      · exact ⟨.head hxc (ih y hy).1, (ih y hy).2⟩
  intro p
  induction p with
  | nil => intros; simp
  | cons c p ih =>
    intro x hx hc hl
    obtain ⟨hxc, hc'⟩ := List.isChain_cons_cons.1 hc
    have hl' : (c :: p).getLast? = some b := by simpa using hl
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih c (hx.tail hxc) hc' hl'⟩
    obtain ⟨h1, h2⟩ := reach p c hc' hl' y hy
    exact hs a x y b hab hx (TransGen.head' hxc h1) h2

theorem semiTransitive_of (ho : ∀ x y, G.Adj x y ↔ D x y ∨ D y x) (ha : ∀ x, ¬ TransGen D x x)
    (hs : ∀ a x y b, D a b → ReflTransGen D a x → TransGen D x y →
      ReflTransGen D y b → D x y) : SemiTransitive G D := by
  refine ⟨ho, ha, fun p hp a b h1 h2 hab => ?_⟩
  cases p with
  | nil => simp at h1
  | cons x p =>
    obtain rfl : x = a := by simpa using h1
    exact pairwise_of_short hs x b hab p x .refl hp h2

/-- A strict partial order whose comparable pairs are the edges. -/
theorem isComparability_iff : IsComparability G ↔
    ∃ T : V → V → Prop, (∀ x, ¬ T x x) ∧ (∀ x y z, T x y → T y z → T x z) ∧
      ∀ x y, G.Adj x y ↔ T x y ∨ T y x := by
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P.lt, fun x => lt_irrefl x, fun x y z => lt_trans, h⟩
  · rintro ⟨T, h1, h2, h3⟩
    have : IsStrictOrder V T := { irrefl := h1, trans := h2 }
    exact ⟨partialOrderOfSO T, h3⟩

/-- **(F3)**, in a form that also covers comparability graphs: `G` arises from `G'` by
replacing vertices by comparability graphs. The fibres of `π` carry the strict order `T`. -/
theorem semi_of_blowup (π : V → W) {G' : SimpleGraph W} (h' : Semi G') (T : V → V → Prop)
    (hπ : ∀ x y, T x y → π x = π y) (hi : ∀ x, ¬ T x x) (ht : ∀ x y z, T x y → T y z → T x z)
    (hG : ∀ x y, G.Adj x y ↔ G'.Adj (π x) (π y) ∨ T x y ∨ T y x) : Semi G := by
  obtain ⟨D', hD⟩ := h'
  let D : V → V → Prop := fun x y => D' (π x) (π y) ∨ T x y
  have tr : ∀ {x y}, TransGen D x y → T x y ∨ TransGen D' (π x) (π y) := by
    intro x y h
    induction h with
    | single h => exact h.symm.imp id .single
    | tail _ h ih =>
      rcases ih with ih | ih <;> rcases h with h | h
      · exact .inr (.single (hπ _ _ ih ▸ h))
      · exact .inl (ht _ _ _ ih h)
      · exact .inr (ih.tail h)
      · exact .inr (hπ _ _ h ▸ ih)
  have rt : ∀ {x y}, ReflTransGen D x y → ReflTransGen D' (π x) (π y) := by
    intro x y h
    rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · exact .refl
    · rcases tr h with h | h
      · rw [hπ _ _ h]
      · exact h.to_reflTransGen
  refine ⟨D, semiTransitive_of (fun x y => ?_) (fun x h => ?_) fun a x y b hab h1 h2 h3 => ?_⟩
  · rw [hG, hD.orient]
    simp only [D]
    tauto
  · rcases tr h with h | h
    · exact hi x h
    · exact hD.acyclic _ h
  · rcases tr h2 with h | h
    · exact .inr h
    · rcases hab with hab | hab
      · exact .inl (short hD hab (rt h1) h (rt h3))
      · have := (TransGen.trans_right (rt h1) h).trans_left (rt h3)
        rw [hπ _ _ hab] at this
        exact absurd this (hD.acyclic _)

theorem semi_bot : Semi (⊥ : SimpleGraph V) :=
  ⟨fun _ _ => False, semiTransitive_of (by simp) (fun x h => by
    obtain ⟨y, h, -⟩ := TransGen.head'_iff.1 h; exact h) (fun _ _ _ _ h => h.elim)⟩

/-- Comparability graphs are word-representable. -/
theorem IsComparability.semi (h : IsComparability G) : Semi G := by
  obtain ⟨T, h1, h2, h3⟩ := isComparability_iff.1 h
  exact semi_of_blowup (fun _ => ()) (semi_bot (V := Unit)) T (by simp) h1 h2 (by simpa using h3)

theorem Semi.comap (h : Semi G) (f : W → V) : Semi (G.comap f) := by
  obtain ⟨D, hD⟩ := h
  have t : ∀ {x y}, TransGen (fun a b => D (f a) (f b)) x y → TransGen D (f x) (f y) :=
    fun h => h.lift f (fun _ _ h => h)
  have r : ∀ {x y}, ReflTransGen (fun a b => D (f a) (f b)) x y → ReflTransGen D (f x) (f y) :=
    fun h => h.lift f (fun _ _ h => h)
  exact ⟨_, semiTransitive_of (fun x y => hD.orient _ _) (fun x h => hD.acyclic _ (t h))
    fun a x y b h h1 h2 h3 => short hD h (r h1) (t h2) (r h3)⟩

theorem IsComparability.comap (h : IsComparability G) (f : W → V) :
    IsComparability (G.comap f) := by
  obtain ⟨T, h1, h2, h3⟩ := isComparability_iff.1 h
  exact isComparability_iff.2 ⟨fun a b => T (f a) (f b), fun x => h1 _, fun x y z => h2 _ _ _,
    fun x y => h3 _ _⟩

/-- Adding isolated vertices. -/
theorem Semi.map (h : Semi G) (f : V ↪ W) : Semi (G.map f) := by
  obtain ⟨D, hD⟩ := h
  have t : ∀ {x y}, TransGen (Relation.Map D f f) x y →
      ∃ a b, f a = x ∧ f b = y ∧ TransGen D a b := by
    intro x y h
    induction h with
    | single h =>
      obtain ⟨a, b, h, rfl, rfl⟩ := h
      exact ⟨a, b, rfl, rfl, .single h⟩
    | tail _ h ih =>
      obtain ⟨a, b, h, h1, rfl⟩ := h
      obtain ⟨c, d, rfl, h2, h3⟩ := ih
      obtain rfl := f.injective (h1.trans h2.symm)
      exact ⟨c, b, rfl, rfl, h3.tail h⟩
  refine ⟨Relation.Map D f f, semiTransitive_of (fun x y => ?_) (fun x h => ?_)
    fun a x y b hab h1 h2 h3 => ?_⟩
  · rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, h, rfl, rfl⟩
      exact ((hD.orient a b).1 h).imp (fun h => ⟨a, b, h, rfl, rfl⟩) fun h => ⟨b, a, h, rfl, rfl⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
      · exact ⟨a, b, (hD.orient a b).2 (.inl h), rfl, rfl⟩
      · exact ⟨b, a, (hD.orient b a).2 (.inr h), rfl, rfl⟩
  · obtain ⟨a, b, rfl, h1, h⟩ := t h
    obtain rfl := f.injective h1
    exact hD.acyclic _ h
  · obtain ⟨a, b, hab, rfl, rfl⟩ := hab
    obtain ⟨x, y, rfl, rfl, h2'⟩ := t h2
    have r : ∀ {x y}, ReflTransGen (Relation.Map D f f) (f x) (f y) → ReflTransGen D x y := by
      intro x y h
      rcases reflTransGen_iff_eq_or_transGen.1 h with h | h
      · rw [f.injective h]
      · obtain ⟨c, d, h1, h2, h'⟩ := t h
        obtain rfl := f.injective h1
        obtain rfl := f.injective h2
        exact h'.to_reflTransGen
    exact ⟨x, y, short hD hab (r h1) h2' (r h3), rfl, rfl⟩

theorem IsComparability.map (h : IsComparability G) (f : V ↪ W) : IsComparability (G.map f) := by
  obtain ⟨T, h1, h2, h3⟩ := isComparability_iff.1 h
  refine isComparability_iff.2 ⟨Relation.Map T f f, ?_, ?_, fun x y => ?_⟩
  · rintro x ⟨a, b, h, rfl, hb⟩
    exact h1 _ (f.injective hb ▸ h)
  · rintro x y z ⟨a, b, h, rfl, rfl⟩ ⟨c, d, h', hc, rfl⟩
    obtain rfl := f.injective hc
    exact ⟨a, d, h2 _ _ _ h h', rfl, rfl⟩
  · rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, h, rfl, rfl⟩
      exact ((h3 a b).1 h).imp (fun h => ⟨a, b, h, rfl, rfl⟩) fun h => ⟨b, a, h, rfl, rfl⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
      · exact ⟨a, b, (h3 a b).2 (.inl h), rfl, rfl⟩
      · exact ⟨b, a, (h3 b a).2 (.inr h), rfl, rfl⟩

/-- Disjoint unions of word-representable graphs are word-representable. All edges of `G` lie
in fibres of `π`, and every fibre induces a graph with a semi-transitive orientation. -/
theorem semi_of_fibres (π : V → W) (hπ : ∀ x y, G.Adj x y → π x = π y)
    (h : ∀ i, Semi (G.induce {x | π x = i})) : Semi G := by
  choose D hD using h
  let E : V → V → Prop := fun x y => ∃ i, ∃ (hx : π x = i) (hy : π y = i), D i ⟨x, hx⟩ ⟨y, hy⟩
  have t : ∀ {x y}, TransGen E x y → ∀ i, π x = i ∨ π y = i →
      ∃ (hx : π x = i) (hy : π y = i), TransGen (D i) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | single h =>
      rintro i hi
      obtain ⟨j, hx, hy, h⟩ := h
      obtain rfl : j = i := by rcases hi with hi | hi <;> simp_all
      exact ⟨hx, hy, .single h⟩
    | tail _ h ih =>
      rintro i hi
      obtain ⟨j, hx, hy, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih j (.inr hx)
      obtain rfl : j = i := by rcases hi with hi | hi <;> simp_all
      exact ⟨h1, hy, h3.tail h⟩
  refine ⟨E, semiTransitive_of (fun x y => ?_) (fun x h => ?_) fun a x y b hab h1 h2 h3 => ?_⟩
  · constructor
    · intro h
      have := ((hD (π y)).orient ⟨x, hπ _ _ h⟩ ⟨y, rfl⟩).1 h
      exact this.imp (fun h => ⟨_, _, _, h⟩) fun h => ⟨_, _, _, h⟩
    · rintro (⟨i, hx, hy, h⟩ | ⟨i, hx, hy, h⟩)
      · exact ((hD i).orient ⟨x, hx⟩ ⟨y, hy⟩).2 (.inl h)
      · exact ((hD i).orient ⟨x, hy⟩ ⟨y, hx⟩).2 (.inr h)
  · obtain ⟨_, _, h⟩ := t h _ (.inl rfl)
    exact (hD _).acyclic _ h
  · obtain ⟨i, ha, hb, hab⟩ := hab
    have r1 : ∃ hx : π x = i, ReflTransGen (D i) ⟨a, ha⟩ ⟨x, hx⟩ := by
      rcases reflTransGen_iff_eq_or_transGen.1 h1 with rfl | h
      · exact ⟨ha, .refl⟩
      · obtain ⟨_, h2, h⟩ := t h i (.inl ha)
        exact ⟨h2, h.to_reflTransGen⟩
    have r3 : ∃ hy : π y = i, ReflTransGen (D i) ⟨y, hy⟩ ⟨b, hb⟩ := by
      rcases reflTransGen_iff_eq_or_transGen.1 h3 with rfl | h
      · exact ⟨hb, .refl⟩
      · obtain ⟨h2, _, h⟩ := t h i (.inr hb)
        exact ⟨h2, h.to_reflTransGen⟩
    obtain ⟨hx, r1⟩ := r1
    obtain ⟨hy, r3⟩ := r3
    obtain ⟨_, _, h2⟩ := t h2 i (.inl hx)
    exact ⟨i, hx, hy, short (hD i) hab r1 h2 r3⟩

/-- **(F1)** The neighbours of a vertex of a word-representable graph induce a comparability
graph (Kitaev and Pyatkin). -/
theorem Semi.neighbours (h : Semi G) (x : V) (f : W → V) (hf : ∀ a, G.Adj x (f a)) :
    IsComparability (G.comap f) := by
  obtain ⟨D, hD⟩ := h
  have ac2 : ∀ {a b}, D a b → D b a → False := fun h1 h2 =>
    hD.acyclic _ ((TransGen.single h1).tail h2)
  -- out-neighbours come before in-neighbours
  let T : W → W → Prop := fun a b =>
    ((D x (f a) ↔ D x (f b)) ∧ D (f a) (f b)) ∨ (D x (f a) ∧ D (f b) x ∧ G.Adj (f a) (f b))
  have io : ∀ a, D x (f a) ∨ D (f a) x := fun a => (hD.orient _ _).1 (hf a)
  have nb : ∀ a, D x (f a) → ¬ D (f a) x := fun a h1 h2 => ac2 h1 h2
  -- an edge between an in-neighbour and an out-neighbour is directed to the latter
  have cross : ∀ a b, D x (f a) → D (f b) x → G.Adj (f a) (f b) → D (f b) (f a) := by
    intro a b h1 h2 h3
    rcases (hD.orient _ _).1 h3 with h | h
    · exact absurd (((TransGen.single h1).tail h).tail h2) (hD.acyclic _)
    · exact h
  refine isComparability_iff.2 ⟨T, ?_, ?_, ?_⟩
  · rintro a (⟨-, h⟩ | ⟨-, -, h⟩)
    · exact hD.acyclic _ (.single h)
    · exact h.ne rfl
  · rintro a b c (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) (⟨h4, h5⟩ | ⟨h4, h5, h6⟩)
    · refine .inl ⟨h1.trans h4, ?_⟩
      rcases io a with ha | ha
      · have hc := h4.1 (h1.1 ha)
        exact short hD hc (.single ha) ((TransGen.single h2).tail h5) .refl
      · have hc : D (f c) x := (io c).resolve_left fun hc => nb a (h1.2 (h4.2 hc)) ha
        exact short hD ha .refl ((TransGen.single h2).tail h5) (.single hc)
    · -- a, b out, c in
      have hcb := cross b c h4 h5 h6
      have ha := h1.2 h4
      refine .inr ⟨ha, h5, ((hD.orient _ _).2 (.inl ?_)).symm⟩
      exact short hD hcb .refl ((TransGen.single h5).tail ha) (.single h2)
    · -- a out, b, c in
      have hba := cross a b h1 h2 h3
      have hc : D (f c) x := (io c).resolve_left fun hc => nb b (h4.2 hc) h2
      refine .inr ⟨h1, hc, ((hD.orient _ _).2 (.inl ?_)).symm⟩
      exact short hD hba (.single h5) ((TransGen.single hc).tail h1) .refl
    · exact absurd h2 (nb b h4)
  · intro a b
    change G.Adj (f a) (f b) ↔ _
    constructor
    · intro h
      have h' := h.symm
      have hor := (hD.orient _ _).1 h
      have := io a
      have := io b
      have := nb a
      have := nb b
      simp only [T]
      tauto
    · rintro ((⟨-, h⟩ | ⟨-, -, h⟩) | (⟨-, h⟩ | ⟨-, -, h⟩))
      · exact (hD.orient _ _).2 (.inl h)
      · exact h
      · exact (hD.orient _ _).2 (.inr h)
      · exact h.symm

/-- **(F2)** A triangle-free comparability graph is bipartite. -/
theorem IsComparability.colorable (h : IsComparability G) (ht : G.CliqueFree 3) :
    G.Colorable 2 := by
  classical
  obtain ⟨T, h1, h2, h3⟩ := isComparability_iff.1 h
  have key : ∀ x y z, T x y → T y z → False := fun x y z hxy hyz => by
    refine ht {x, y, z} (is3Clique_triple_iff.2 ⟨?_, ?_, ?_⟩)
    · exact (h3 _ _).2 (.inl hxy)
    · exact (h3 _ _).2 (.inl (h2 _ _ _ hxy hyz))
    · exact (h3 _ _).2 (.inl hyz)
  refine ⟨Coloring.mk (fun x => if ∃ y, T y x then (1 : Fin 2) else 0) fun {x y} hxy => ?_⟩
  rcases (h3 _ _).1 hxy with h | h
  · rw [ite_eq_right (fun ⟨z, hz⟩ => key _ _ _ hz h), ite_eq_left ⟨x, h⟩]; decide
  · rw [ite_eq_left ⟨y, h⟩, ite_eq_right (fun ⟨z, hz⟩ => key _ _ _ hz h)]; decide

end Semi

end MultiWordRepresentability
