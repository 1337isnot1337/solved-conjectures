import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Surface
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ENat.Lattice

/-!
# Acyclic colourings, closed sets and Euler genus

The definitions of the written proof. Euler genus of finite graphs is
`TreeAlphaFragileIndependenceDegeneracy.EulerGenusAtMost`, which is defined with cellular embeddings.
-/

namespace AcyclicGenusUniversal

open SimpleGraph TreeAlphaFragileIndependenceDegeneracy

variable {V α : Type*}

/-- The vertices of a walk have at most two colours. -/
def TwoColoured {G : SimpleGraph V} (c : V → α) {u v : V} (p : G.Walk u v) : Prop :=
  ∃ a b, ∀ x ∈ p.support, c x = a ∨ c x = b

/-- An acyclic colouring: a proper colouring without a cycle whose vertices have only two colours. -/
def IsAcyclicColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TwoColoured c p

/-- The graph has an acyclic colouring with `k` colours. -/
def HasAcyclicColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsAcyclicColoring G c

/-- The acyclic chromatic number. It is infinite if no finite number of colours suffices. -/
noncomputable def acyclicChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasAcyclicColoring G k), (k : ℕ∞)

/-- A set `S` is closed in the coloured graph `(G, c)` if there is no path with at most two colours that
has two different ends in `S`, at least one inner vertex, and no inner vertex in `S`. -/
def IsClosedIn (G : SimpleGraph V) (c : V → α) (S : Set V) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → u ∈ S → v ∈ S → u ≠ v → 2 ≤ p.length →
    (∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ S) → ¬ TwoColoured c p

/-- A closed filtration: an increasing sequence of finite closed sets that covers the graph. -/
def HasClosedFiltration (G : SimpleGraph V) (c : V → α) : Prop :=
  ∃ S : ℕ → Finset V, Monotone S ∧ (∀ n, IsClosedIn G c (S n)) ∧ ∀ v, ∃ n, v ∈ S n

/-- A finite or countable graph has Euler genus at most `g` if this holds for all finite subgraphs. It is
enough to ask for the induced ones. -/
def GenusAtMost (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ s : Finset V, EulerGenusAtMost (G.induce (s : Set V)) g

/-- Planar graphs are the graphs of Euler genus zero. -/
def IsPlanar (G : SimpleGraph V) : Prop := GenusAtMost G 0

/-- The acyclic chromatic numbers of the finite graphs of Euler genus at most `g`. Every finite graph is
isomorphic to one on `Fin n`. -/
def genusNumbers (g : ℕ) : Set ℕ :=
  {k | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), EulerGenusAtMost G g ∧ acyclicChromaticNumber G = k}

/-- The number `a(g)`: the largest acyclic chromatic number of a finite graph of Euler genus at most
`g`. It is a maximum by `isGreatest_maxAcyclic`. -/
noncomputable def maxAcyclic (g : ℕ) : ℕ := sSup (genusNumbers g)

/-! ## Basic facts -/

lemma HasAcyclicColoring.mono {G : SimpleGraph V} {k l : ℕ} (h : HasAcyclicColoring G k)
    (hkl : k ≤ l) : HasAcyclicColoring G l := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun v => Fin.castLE hkl (c v), fun u v h h' => h1 u v h (Fin.castLE_injective hkl h'),
    fun v p hp ⟨a, b, h⟩ => h2 v p hp ?_⟩
  have hv := h v p.start_mem_support
  by_cases hab : ∃ y ∈ p.support, c y ≠ c v
  · obtain ⟨y, hy, hyv⟩ := hab
    refine ⟨c v, c y, fun x hx => ?_⟩
    have e : ∀ {x y}, Fin.castLE hkl (c x) = Fin.castLE hkl (c y) → c x = c y := fun h =>
      Fin.castLE_injective hkl h
    have hy' := h y hy
    have hx' := h x hx
    have hne : Fin.castLE hkl (c y) ≠ Fin.castLE hkl (c v) := fun h => hyv (e h)
    rcases hv with hv | hv <;> rcases hy' with hy' | hy' <;> rcases hx' with hx' | hx'
    all_goals first
      | exact absurd (hy'.trans hv.symm) hne
      | exact .inl (e (hx'.trans hv.symm))
      | exact .inr (e (hx'.trans hy'.symm))
  · push Not at hab
    exact ⟨c v, c v, fun x hx => .inl (hab x hx)⟩

lemma acyclicChromaticNumber_le_iff {G : SimpleGraph V} {k : ℕ} :
    acyclicChromaticNumber G ≤ k ↔ HasAcyclicColoring G k := by
  constructor
  · intro h
    by_contra hk
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ acyclicChromaticNumber G := by
      refine le_iInf₂ fun l hl => ?_
      by_contra h2
      rw [Nat.cast_le, not_le] at h2
      exact hk (hl.mono (by omega))
    have h2 := h1.trans h
    rw [Nat.cast_le] at h2
    omega
  · exact fun h => iInf₂_le k h

/-- An acyclic colouring of a graph gives one of every graph that is contained in it. -/
lemma IsAcyclicColoring.comp {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {c : V → α}
    (h : IsAcyclicColoring G c) (f : H →g G) (hf : Function.Injective f) :
    IsAcyclicColoring H (c ∘ f) := by
  refine ⟨fun u v huv => h.1 _ _ (f.map_adj huv), fun v p hp ⟨a, b, hab⟩ => ?_⟩
  refine h.2 _ (p.map f) ((Walk.isCycle_map_iff_of_injective hf).2 hp) ⟨a, b, fun x hx => ?_⟩
  rw [Walk.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact hab y hy

lemma HasAcyclicColoring.of_isContained {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : HasAcyclicColoring G k) (hH : H ⊑ G) : HasAcyclicColoring H k := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨f⟩ := hH
  exact ⟨c ∘ f, hc.comp f.toHom f.injective⟩

/-- In a properly coloured walk with two colours, two neighbours of a vertex have the same colour. -/
lemma eq_of_two {c : V → α} {x y z : V} {a b : α} (hx : c x = a ∨ c x = b)
    (hy : c y = a ∨ c y = b) (hz : c z = a ∨ c z = b) (hxy : c x ≠ c y) (hxz : c x ≠ c z) :
    c y = c z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp_all

/-- Two different vertices next to `x` on a cycle through `x`. -/
lemma exists_two_of_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) {x : V}
    (hx : x ∈ p.support) : ∃ y ∈ p.support, ∃ z ∈ p.support, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  classical
  have h1 := hp.rotate hx
  have h2 : ∀ y ∈ (p.rotate x hx).support, y ∈ p.support := fun y hy =>
    (Walk.mem_support_rotate_iff p x hx).1 hy
  exact ⟨_, h2 _ (Walk.getVert_mem_support _ 1), _, h2 _ (Walk.getVert_mem_support _ _),
    h1.snd_ne_penultimate, Walk.adj_snd h1.not_nil, (Walk.adj_penultimate h1.not_nil).symm⟩

/-- Two different vertices next to an inner vertex `x` of a path. -/
lemma exists_two_of_path {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) {x : V}
    (hx : x ∈ p.support) (hu : x ≠ u) (hv : x ≠ v) :
    ∃ y ∈ p.support, ∃ z ∈ p.support, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  have h0 : i ≠ 0 := by rintro rfl; exact hu (by simp)
  have h1 : i ≠ p.length := by rintro rfl; exact hv (by simp)
  refine ⟨_, p.getVert_mem_support (i - 1), _, p.getVert_mem_support (i + 1), fun h => ?_, ?_, ?_⟩
  · have := hp.getVert_injOn (show i - 1 ≤ p.length by omega) (show i + 1 ≤ p.length by omega) h
    omega
  · have := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  · exact p.adj_getVert_succ (by omega)

lemma GenusAtMost.of_finite [Finite V] {G : SimpleGraph V} {g : ℕ} (h : EulerGenusAtMost G g) :
    GenusAtMost G g := by
  obtain ⟨N, B, E, h1, h2, h3⟩ := h
  exact fun s => ⟨N, B, E, h1, (Embedding.induce _).isContained.trans h2, h3⟩

/-- For finite graphs the two definitions agree. -/
lemma genusAtMost_iff [Finite V] {G : SimpleGraph V} {g : ℕ} :
    GenusAtMost G g ↔ EulerGenusAtMost G g := by
  refine ⟨fun h => ?_, GenusAtMost.of_finite⟩
  have := Fintype.ofFinite V
  obtain ⟨N, B, E, h1, h2, h3⟩ := h Finset.univ
  have h4 : G ⊑ G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨⟨⟨fun v => ⟨v, by simp⟩, fun h => h⟩, fun u v h => congrArg Subtype.val h⟩⟩
  exact ⟨N, B, E, h1, h4.trans h2, h3⟩

end AcyclicGenusUniversal
