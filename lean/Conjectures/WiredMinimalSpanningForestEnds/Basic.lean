import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure

/-!
# The wired minimal spanning forest: definitions

The labels of the edges of a graph `G` are a point `U` of `Labels G`, and `law G` is the law of
independent uniform labels. `openGraph U p` is the graph `G[p]` and `cluster U p x` is the vertex
set `K_p(x)`. The wired minimal spanning forest `wmsf G U` is defined through extended paths. The
file also defines the critical value, the Cheeger constant, the graph `D_q[q']` and trees with one
end.
-/

open MeasureTheory Set

namespace WiredMinimalSpanningForestEnds

variable {V : Type*}

/-- A label in `[0, 1]` for every edge of `G`. -/
abbrev Labels (G : SimpleGraph V) := G.edgeSet → unitInterval

/-- The law of independent uniform labels. -/
noncomputable def law (G : SimpleGraph V) : Measure (Labels G) :=
  Measure.infinitePi fun _ ↦ volume

instance (G : SimpleGraph V) : IsProbabilityMeasure (law G) := by
  unfold law; infer_instance

/-- The spanning subgraph of `G` with edge set `A`. -/
def sub (G : SimpleGraph V) (A : Set G.edgeSet) : SimpleGraph V where
  Adj x y := ∃ h : G.Adj x y, (⟨s(x, y), h⟩ : G.edgeSet) ∈ A
  symm := ⟨fun x y ⟨h, hA⟩ ↦ ⟨h.symm, by
    have : (⟨s(y, x), h.symm⟩ : G.edgeSet) = ⟨s(x, y), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [this]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.irrefl h⟩

variable {G : SimpleGraph V}

/-- `G[p]`: the graph of the edges with label at most `p`. -/
def openGraph (U : Labels G) (p : ℝ) : SimpleGraph V := sub G {e | (U e : ℝ) ≤ p}

/-- `K_p(x)`: the vertex set of the component of `x` in `G[p]`. -/
def cluster (U : Labels G) (p : ℝ) (x : V) : Set V := {y | (openGraph U p).Reachable x y}

/-- `D_q[q']`: the edges with label at most `q'` between vertices `x` for which `K_q(x)` is finite.
The other vertices, which the text removes, are isolated vertices here. -/
def joinedGraph (U : Labels G) (q q' : ℝ) : SimpleGraph V where
  Adj x y := (openGraph U q').Adj x y ∧ (cluster U q x).Finite ∧ (cluster U q y).Finite
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ (openGraph U q').irrefl h.1⟩

/-- A one-sided infinite simple path. -/
structure IsRay (G : SimpleGraph V) (r : ℕ → V) : Prop where
  inj : Function.Injective r
  adj : ∀ n, G.Adj (r n) (r (n + 1))

/-- A two-sided infinite simple path. -/
structure IsLine (G : SimpleGraph V) (γ : ℤ → V) : Prop where
  inj : Function.Injective γ
  adj : ∀ n, G.Adj (γ n) (γ (n + 1))

/-- The edges of a one-sided infinite path. -/
def rayEdges (r : ℕ → V) : Set (Sym2 V) := range fun n ↦ s(r n, r (n + 1))

/-- An extended path between `x` and `y`: a simple path from `x` to `y`, or two disjoint simple
infinite paths that start at `x` and at `y`. -/
inductive ExtendedPath (G : SimpleGraph V) (x y : V)
  | path (p : G.Walk x y) (hp : p.IsPath)
  | rays (r s : ℕ → V) (hr : IsRay G r) (hs : IsRay G s) (hx : r 0 = x) (hy : s 0 = y)
      (hd : Disjoint (range r) (range s))

/-- The edges of an extended path. -/
def ExtendedPath.edges {x y : V} : ExtendedPath G x y → Set (Sym2 V)
  | .path p _ => {e | e ∈ p.edges}
  | .rays r s _ _ _ _ _ => rayEdges r ∪ rayEdges s

/-- The extended path in the other direction. -/
def ExtendedPath.reverse {x y : V} : ExtendedPath G x y → ExtendedPath G y x
  | .path p hp => .path p.reverse hp.reverse
  | .rays r s hr hs hx hy hd => .rays s r hs hr hy hx hd.symm

lemma ExtendedPath.edges_reverse {x y : V} (P : ExtendedPath G x y) :
    P.reverse.edges = P.edges := by
  cases P with
  | path p hp => ext e; simp [reverse, edges]
  | rays r s hr hs hx hy hd => exact union_comm _ _

/-- The wired minimal spanning forest: the edges `e` such that every extended path between the
endpoints of `e` that does not contain `e` has an edge with a label larger than `U e`. -/
def wmsf (G : SimpleGraph V) (U : Labels G) : SimpleGraph V where
  Adj x y := ∃ h : G.Adj x y, ∀ P : ExtendedPath G x y, s(x, y) ∉ P.edges →
    ∃ f : G.edgeSet, (f : Sym2 V) ∈ P.edges ∧ U ⟨s(x, y), h⟩ < U f
  symm := ⟨fun x y ⟨h, H⟩ ↦ ⟨h.symm, fun P hP ↦ by
    have hs : (⟨s(y, x), h.symm⟩ : G.edgeSet) = ⟨s(x, y), h⟩ := Subtype.ext Sym2.eq_swap
    obtain ⟨f, hf, hlt⟩ := H P.reverse (by rwa [P.edges_reverse, Sym2.eq_swap])
    exact ⟨f, by rwa [P.edges_reverse] at hf, by rwa [hs]⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.irrefl h⟩

/-- A component `c` of a forest `T` has one end: it is infinite and contains no two-sided infinite
simple path. -/
def OneEnd {T : SimpleGraph V} (c : T.ConnectedComponent) : Prop :=
  c.supp.Infinite ∧ ¬ ∃ γ : ℤ → V, IsLine T γ ∧ ∀ n, γ n ∈ c.supp

/-- The critical value `p_c(G)`: the supremum of the `p ∈ [0, 1]` for which almost surely `G[p]` has
no infinite component. -/
noncomputable def criticalValue (G : SimpleGraph V) : ℝ :=
  sSup {p | p ∈ Icc (0 : ℝ) 1 ∧ ∀ᵐ U ∂law G, ∀ x, (cluster U p x).Finite}

/-- `∂W`: the edges with exactly one endpoint in `W`. -/
def edgeBoundary (G : SimpleGraph V) (W : Set V) : Set (Sym2 V) :=
  {e | ∃ x ∈ W, ∃ y ∉ W, G.Adj x y ∧ e = s(x, y)}

/-- The Cheeger constant: the infimum of `|∂W| / |W|` over the finite nonempty sets `W`. -/
noncomputable def cheeger (G : SimpleGraph V) : ℝ :=
  ⨅ W : {W : Finset V // W.Nonempty}, ((edgeBoundary G W).ncard : ℝ) / (W : Finset V).card

/-- All degrees are finite. -/
def LocallyFinite (G : SimpleGraph V) : Prop := ∀ v, (G.neighborSet v).Finite

/-- All degrees are finite and at most `d`. -/
def DegreeLE (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ d

lemma DegreeLE.locallyFinite {d : ℕ} (h : DegreeLE G d) : LocallyFinite G := fun v ↦ (h v).1

/-- Assumption (A): almost surely `G[p_c]` has no infinite component. -/
def NoInfiniteClusterAtCriticality (G : SimpleGraph V) : Prop :=
  ∀ᵐ U ∂law G, ∀ x, (cluster U (criticalValue G) x).Finite

/-- Assumption (B): for every `p ∈ (p_c, 1)` there are `c, C > 0` with
`P(n ≤ |K_p(x)| < ∞) ≤ C e^{-cn}` for all vertices `x` and all `n ≥ 1`. -/
def ExponentialTails (G : SimpleGraph V) : Prop :=
  ∀ p, criticalValue G < p → p < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : V) (n : ℕ), 1 ≤ n →
    law G {U | (cluster U p x).Finite ∧ n ≤ (cluster U p x).ncard} ≤
      ENNReal.ofReal (C * Real.exp (-c * n))

/-! ## Subgraphs given by sets of edges -/

lemma sub_le (A : Set G.edgeSet) : sub G A ≤ G := fun _ _ h ↦ h.1

lemma sub_mono {A B : Set G.edgeSet} (h : A ⊆ B) : sub G A ≤ sub G B :=
  fun _ _ ⟨ha, hA⟩ ↦ ⟨ha, h hA⟩

lemma mem_edgeSet_sub {A : Set G.edgeSet} {e : Sym2 V} :
    e ∈ (sub G A).edgeSet ↔ ∃ h : e ∈ G.edgeSet, (⟨e, h⟩ : G.edgeSet) ∈ A := by
  induction e with
  | _ x y => rfl

lemma openGraph_mono (U : Labels G) {p q : ℝ} (h : p ≤ q) : openGraph U p ≤ openGraph U q :=
  sub_mono fun _ he ↦ le_trans (mem_ofPred.1 he) h

lemma cluster_mono (U : Labels G) {p q : ℝ} (h : p ≤ q) (x : V) :
    cluster U p x ⊆ cluster U q x := fun _ hy ↦ hy.mono (openGraph_mono U h)

lemma mem_cluster_self (U : Labels G) (p : ℝ) (x : V) : x ∈ cluster U p x := .refl x

lemma cluster_eq_of_mem {U : Labels G} {p : ℝ} {x y : V} (h : y ∈ cluster U p x) :
    cluster U p y = cluster U p x :=
  Set.ext fun _ ↦ ⟨fun hz ↦ h.trans hz, fun hz ↦ h.symm.trans hz⟩

/-- If a graph `H` contains the edges of `G[q]` inside `K_q(x)`, then it connects `K_q(x)`. -/
lemma reachable_of_mem_cluster {U : Labels G} {q : ℝ} {x y : V} {H : SimpleGraph V}
    (hH : ∀ a b, a ∈ cluster U q x → b ∈ cluster U q x → (openGraph U q).Adj a b → H.Adj a b)
    (hy : y ∈ cluster U q x) : H.Reachable x y := by
  obtain ⟨p⟩ : (openGraph U q).Reachable x y := hy
  suffices ∀ {a b : V}, (openGraph U q).Walk a b → a ∈ cluster U q x → H.Reachable a b from
    this p (mem_cluster_self U q x)
  intro a b p ha
  induction p with
  | nil => rfl
  | cons hac p ih =>
    have hc := SimpleGraph.Reachable.trans ha hac.reachable
    exact (hH _ _ ha hc hac).reachable.trans (ih hc)

/-- An extended path in a subgraph is an extended path in the graph with the same edges. -/
lemma ExtendedPath.exists_mapLe {H : SimpleGraph V} (hH : H ≤ G) {x y : V}
    (P : ExtendedPath H x y) : ∃ Q : ExtendedPath G x y, Q.edges = P.edges := by
  cases P with
  | path p hp => exact ⟨.path (p.mapLe hH) (hp.mapLe hH), by ext e; simp [edges]⟩
  | rays r s hr hs hx hy hd =>
    exact ⟨.rays r s ⟨hr.1, fun n ↦ hH (hr.2 n)⟩ ⟨hs.1, fun n ↦ hH (hs.2 n)⟩ hx hy hd, rfl⟩

lemma ExtendedPath.edges_subset {x y : V} (P : ExtendedPath G x y) : P.edges ⊆ G.edgeSet := by
  cases P with
  | path p hp => exact fun e he ↦ p.edges_subset_edgeSet he
  | rays r s hr hs hx hy hd =>
    rintro e (⟨n, rfl⟩ | ⟨n, rfl⟩)
    exacts [hr.2 n, hs.2 n]

/-- The edges other than `e` whose labels are at most the label of `e`. -/
def lower (U : Labels G) (e : G.edgeSet) : Set G.edgeSet := {f | f ≠ e ∧ U f ≤ U e}

/-- The endpoints of an edge `e` of the forest are not joined by an extended path of other edges
whose labels are at most `U e`. -/
lemma not_extendedPath {U : Labels G} {x y : V} (h : (wmsf G U).Adj x y)
    (P : ExtendedPath (sub G (lower U ⟨s(x, y), h.1⟩)) x y) : False := by
  obtain ⟨hxy, H⟩ := h
  obtain ⟨Q, hQ⟩ := P.exists_mapLe (sub_le _)
  have key : ∀ f ∈ Q.edges, ∃ hf : f ∈ G.edgeSet, (⟨f, hf⟩ : G.edgeSet) ∈ lower U ⟨s(x, y), hxy⟩ :=
    fun f hf ↦ mem_edgeSet_sub.1 (P.edges_subset (hQ ▸ hf))
  obtain ⟨f, hf, hlt⟩ := H Q fun he ↦ by
    obtain ⟨_, h1, _⟩ := key _ he
    exact h1 rfl
  obtain ⟨_, _, h2⟩ := key _ hf
  exact h2.not_gt hlt

/-- In particular they are not joined by a walk of such edges. -/
lemma not_reachable {U : Labels G} {x y : V} (h : (wmsf G U).Adj x y) :
    ¬ (sub G (lower U ⟨s(x, y), h.1⟩)).Reachable x y := fun hr ↦ by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  exact not_extendedPath h (.path p hp)

end WiredMinimalSpanningForestEnds
