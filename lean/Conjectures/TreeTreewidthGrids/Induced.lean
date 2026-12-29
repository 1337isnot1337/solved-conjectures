import Conjectures.TreeTreewidthGrids.Chains
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Complexes of ordered pairs and triples

* `flag V`: the complex of all ordered pairs and triples of elements of `V`.
* `ind G A`: the complex of all vertices, edges and triangles of `G` in the set `A`.
* `good_insert`, `conn_append`: a vertex whose neighbours in `A` induce a connected graph can be added
  to `A`.
-/

namespace TreeTreewidthGrids

variable {V : Type*}

/-! ## The complex of ordered pairs and triples -/

/-- The complex of all ordered pairs and triples of elements of `V`. -/
def flag (V : Type*) : Cells V (V × V) (V × V × V) where
  s := Prod.fst
  t := Prod.snd
  p f := ![f.1, f.2.1, f.2.2]
  e f := ![(f.2.1, f.2.2), (f.1, f.2.2), (f.1, f.2.1)]
  ends f i := by
    fin_cases i
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]

/-- Equal or adjacent. -/
def Near (G : SimpleGraph V) (u v : V) : Prop := u = v ∨ G.Adj u v

lemma Near.symm {G : SimpleGraph V} {u v : V} (h : Near G u v) : Near G v u :=
  h.imp Eq.symm SimpleGraph.Adj.symm

/-- The complex of all vertices, edges and triangles of `G` in `A`, with degenerate ones. -/
def ind (G : SimpleGraph V) (A : Set V) : Sub (flag V) where
  S₀ := A
  S₁ := {e | (e.1 ∈ A ∧ e.2 ∈ A) ∧ Near G e.1 e.2}
  S₂ := {f | (f.1 ∈ A ∧ f.2.1 ∈ A ∧ f.2.2 ∈ A) ∧
    Near G f.1 f.2.1 ∧ Near G f.1 f.2.2 ∧ Near G f.2.1 f.2.2}
  hs _ h := h.1.1
  ht _ h := h.1.2
  he f h i := by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
    fin_cases i
    exacts [⟨⟨h2, h3⟩, h6⟩, ⟨⟨h1, h3⟩, h5⟩, ⟨⟨h1, h2⟩, h4⟩]

variable {G : SimpleGraph V}

/-- A set of vertices that are near to vertices of a connected complex can be added. -/
lemma conn_append {A B : Set V} (hA : (ind G A).Conn) (h : ∀ v ∈ B, ∃ w ∈ A, Near G w v) :
    (ind G (A ∪ B)).Conn := by
  obtain ⟨z, hz⟩ := hA.1
  refine ⟨⟨z, Or.inl hz⟩, fun b hb => ?_⟩
  have h1 : ∀ x ∈ A, b x = b z := fun x hx =>
    hA.2 b (fun e he => hb e ⟨⟨Or.inl he.1.1, Or.inl he.1.2⟩, he.2⟩) x hx z hz
  have key : ∀ x ∈ A ∪ B, b x = b z := by
    rintro x (hx | hx)
    · exact h1 x hx
    · obtain ⟨w, hw, hwx⟩ := h x hx
      rw [← h1 w hw]
      exact (F.eq_of_add (hb (w, x) ⟨⟨Or.inl hw, Or.inr hx⟩, hwx⟩)).symm
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

lemma good_singleton (G : SimpleGraph V) (v : V) : (ind G {v}).Good := by
  refine ⟨⟨⟨v, rfl⟩, fun b _ x hx y hy => ?_⟩, fun c hc => ⟨fun _ => 0, ?_⟩⟩
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, -⟩
    have : c (v, v) + c (v, v) + c (v, v) = 0 := hc (v, v, v) ⟨⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl,
      Or.inl rfl⟩
    change x = v at hx
    change y = v at hy
    rw [hx, hy]
    change c (v, v) = 0 + 0
    grind

/-- A vertex can be added if its neighbours induce a connected complex. -/
lemma good_insert {A : Set V} (hA : (ind G A).Good) {v : V}
    (h : (ind G {w | w ∈ A ∧ Near G v w}).Conn) : (ind G (insert v A)).Good := by
  by_cases hv : v ∈ A
  · rwa [Set.insert_eq_of_mem hv]
  have hcone : (ind G (insert v {w | w ∈ A ∧ Near G v w})).Good := by
    have hn : ∀ w ∈ insert v {w | w ∈ A ∧ Near G v w}, Near G v w := by
      rintro w (rfl | hw)
      exacts [Or.inl rfl, hw.2]
    refine ⟨⟨⟨v, Or.inl rfl⟩, fun b hb => ?_⟩, fun c hc => ⟨fun w => c (v, w), ?_⟩⟩
    · have key : ∀ w ∈ insert v {w | w ∈ A ∧ Near G v w}, b v = b w := fun w hw =>
        F.eq_of_add (hb (v, w) ⟨⟨Or.inl rfl, hw⟩, hn w hw⟩)
      exact fun x hx y hy => (key x hx).symm.trans (key y hy)
    · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
      have : c (x, y) + c (v, y) + c (v, x) = 0 :=
        hc (v, x, y) ⟨⟨Or.inl rfl, hx, hy⟩, hn x hx, hn y hy, hxy⟩
      change c (x, y) = c (v, x) + c (v, y)
      grind
  have h1 : ind G (insert v A) = (ind G A).union (ind G (insert v {w | w ∈ A ∧ Near G v w})) := by
    ext e
    · constructor
      · rintro (rfl | h)
        exacts [Or.inr (Or.inl rfl), Or.inl h]
      · rintro (h | rfl | h)
        exacts [Or.inr h, Or.inl rfl, Or.inr h.1]
    · obtain ⟨x, y⟩ := e
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        change x = v ∨ x ∈ A at hx
        change y = v ∨ y ∈ A at hy
        change Near G x y at hxy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        exacts [Or.inr ⟨⟨Or.inl rfl, Or.inl rfl⟩, hxy⟩, Or.inr ⟨⟨Or.inl rfl, Or.inr ⟨hy, hxy⟩⟩, hxy⟩,
          Or.inr ⟨⟨Or.inr ⟨hx, hxy.symm⟩, Or.inl rfl⟩, hxy⟩, Or.inl ⟨⟨hx, hy⟩, hxy⟩]
      · rintro (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩)
        exacts [⟨⟨Or.inr hx, Or.inr hy⟩, h⟩, ⟨⟨hx.imp id And.left, hy.imp id And.left⟩, h⟩]
    · obtain ⟨x, y, z⟩ := e
      constructor
      · rintro ⟨⟨hx, hy, hz⟩, h1, h2, h3⟩
        by_cases h : x = v ∨ y = v ∨ z = v
        · refine Or.inr ⟨?_, h1, h2, h3⟩
          rcases h with rfl | rfl | rfl
          · exact ⟨Or.inl rfl, hy.imp id (⟨·, h1⟩), hz.imp id (⟨·, h2⟩)⟩
          · exact ⟨hx.imp id (⟨·, h1.symm⟩), Or.inl rfl, hz.imp id (⟨·, h3⟩)⟩
          · exact ⟨hx.imp id (⟨·, h2.symm⟩), hy.imp id (⟨·, h3.symm⟩), Or.inl rfl⟩
        · push Not at h
          exact Or.inl ⟨⟨hx.resolve_left h.1, hy.resolve_left h.2.1, hz.resolve_left h.2.2⟩, h1, h2, h3⟩
      · rintro (⟨⟨hx, hy, hz⟩, h⟩ | ⟨⟨hx, hy, hz⟩, h⟩)
        exacts [⟨⟨Or.inr hx, Or.inr hy, Or.inr hz⟩, h⟩,
          ⟨⟨hx.imp id And.left, hy.imp id And.left, hz.imp id And.left⟩, h⟩]
  have h2 : (ind G A).inter (ind G (insert v {w | w ∈ A ∧ Near G v w})) =
      ind G {w | w ∈ A ∧ Near G v w} := by
    have h3 : ∀ {x}, x ∈ A → x ∈ insert v {w | w ∈ A ∧ Near G v w} → x ∈ {w | w ∈ A ∧ Near G v w} :=
      fun hx h => h.resolve_left fun h => hv (h ▸ hx)
    ext e
    · exact ⟨fun h => h3 h.1 h.2, fun h => ⟨h.1, Or.inr h⟩⟩
    · exact ⟨fun ⟨⟨h1, h⟩, ⟨h2, _⟩⟩ => ⟨⟨h3 h1.1 h2.1, h3 h1.2 h2.2⟩, h⟩,
        fun ⟨h1, h⟩ => ⟨⟨⟨h1.1.1, h1.2.1⟩, h⟩, ⟨⟨Or.inr h1.1, Or.inr h1.2⟩, h⟩⟩⟩
    · exact ⟨fun ⟨⟨h1, h⟩, ⟨h2, _⟩⟩ => ⟨⟨h3 h1.1 h2.1, h3 h1.2.1 h2.2.1, h3 h1.2.2 h2.2.2⟩, h⟩,
        fun ⟨h1, h⟩ => ⟨⟨⟨h1.1.1, h1.2.1.1, h1.2.2.1⟩, h⟩,
          ⟨⟨Or.inr h1.1, Or.inr h1.2.1, Or.inr h1.2.2⟩, h⟩⟩⟩
  rw [h1]
  exact hA.union hcone (h2 ▸ h)

/-- The complex of a pair of near vertices is good. -/
lemma good_pair {u v : V} (h : Near G u v) : (ind G {v, u}).Good := by
  refine good_insert (good_singleton G u) ?_
  rw [show {w | w ∈ ({u} : Set V) ∧ Near G v w} = {u} from
    Set.ext fun w => ⟨And.left, fun h' => ⟨h', by rw [Set.mem_singleton_iff.1 h']; exact h.symm⟩⟩]
  exact (good_singleton G u).1

/-- The complex of three pairwise near vertices is good. -/
lemma good_triple {u v w : V} (h1 : Near G u v) (h2 : Near G u w) (h3 : Near G v w) :
    (ind G {w, v, u}).Good := by
  refine good_insert (good_pair h1) ?_
  rw [show {x | x ∈ ({v, u} : Set V) ∧ Near G w x} = {v, u} from
    Set.ext fun x => ⟨And.left, fun h' => ⟨h', by rcases h' with rfl | rfl; exacts [h3.symm, h2.symm]⟩⟩]
  exact (good_pair h1).1

end TreeTreewidthGrids
