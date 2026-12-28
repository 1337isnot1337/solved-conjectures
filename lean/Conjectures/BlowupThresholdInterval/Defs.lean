import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# Blowup thresholds: definitions and the graphs `H k N`

A graph `G` is a blowup of `F` when it is the pullback of `F` along a map of vertex sets: the
fibres are the (possibly empty) independent sets that replace the vertices of `F`.
-/

namespace BlowupThresholdInterval

open SimpleGraph

/-- `G` is a blowup of `F`: every vertex of `F` is replaced by an independent set, possibly empty,
and every edge by a complete bipartite graph. The map `φ` sends a vertex of `G` to the vertex of
`F` that it replaces. -/
def IsBlowup {V W : Type*} (G : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  ∃ φ : V → W, ∀ u v, G.Adj u v ↔ F.Adj (φ u) (φ v)

/-- `G` has no subgraph isomorphic to `H`, and every graph on the same vertices with more edges
has one. -/
def MaximalFree {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Maximal (fun G' : SimpleGraph V => H.Free G') G

/-- `G` is maximal `H`-free exactly when it is `H`-free and every single new edge on the same
vertices creates a copy of `H`. -/
theorem maximalFree_iff {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    MaximalFree H G ↔ H.Free G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → H ⊑ G ⊔ SimpleGraph.edge u v := by
  constructor
  · refine fun h => ⟨h.1, fun u v hne hadj => ?_⟩
    by_contra hcon
    exact hadj (h.2 hcon le_sup_left (Or.inr (by simp [SimpleGraph.edge_adj, hne])))
  · refine fun h => ⟨h.1, fun G' hG' hle u v huv => ?_⟩
    by_contra hadj
    refine hG' ((h.2 u v huv.ne hadj).mono_right (sup_le hle ?_))
    exact (SimpleGraph.edge_le_iff _).2 (Or.inr huv)

/-- Every maximal `H`-free graph `G` with `δ(G) ≥ α |G|` is a blowup of `F`. -/
def IsTemplate {W X : Type*} (H : SimpleGraph W) (α : ℝ) (F : SimpleGraph X) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    MaximalFree H G → α * n ≤ G.minDegree → IsBlowup G F

/-- The blowup threshold `δ_B(H)`: the infimum of all `α ≥ 0` for which there is one finite
`H`-free graph `F` such that every maximal `H`-free graph `G` with `δ(G) ≥ α |G|` is a blowup
of `F`. -/
noncomputable def blowupThreshold {W : Type*} (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧ IsTemplate H α F}

/-- The variant of the blowup threshold in which the template `F` may be any finite graph. -/
noncomputable def blowupThreshold' {W : Type*} (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ ∃ (m : ℕ) (F : SimpleGraph (Fin m)), IsTemplate H α F}

/-- The vertices of `H k N`: the independent set `U` of `2N+2k+1` vertices `u i`, the ends `f j b`
of the `k` disjoint edges, the vertices `tri i r` of the `N` triangles, and the inner vertices
`y i`, `z i` of the path of length three from `u 0` to `tri i 0`. -/
inductive HV (k N : ℕ) : Type
  | u (i : Fin (2 * N + 2 * k + 1))
  | f (j : Fin k) (b : Bool)
  | tri (i : Fin N) (r : Fin 3)
  | y (i : Fin N)
  | z (i : Fin N)
  deriving DecidableEq, Fintype

/-- The edges of `H k N`, each listed in at least one direction. -/
def HRel {k N : ℕ} : HV k N → HV k N → Prop
  | .u _, .f _ _ => True
  | .f j b, .f j' b' => j = j' ∧ b ≠ b'
  | .tri i r, .tri i' r' => i = i' ∧ r ≠ r'
  | .u i, .y _ => i = 0
  | .y i, .z i' => i = i'
  | .z i, .tri i' r => i = i' ∧ r = 0
  | _, _ => False

/-- The graph `H_{k,N}` of the written proof. -/
def H (k N : ℕ) : SimpleGraph (HV k N) := SimpleGraph.fromRel HRel

lemma H_isContained {k N : ℕ} {V : Type*} {G : SimpleGraph V} (g : HV k N → V)
    (hg : Function.Injective g) (h : ∀ a b, HRel a b → G.Adj (g a) (g b)) : H k N ⊑ G := by
  refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
  intro a b hab
  rcases (SimpleGraph.fromRel_adj _ _ _).1 hab with ⟨-, h1 | h1⟩
  · exact h _ _ h1
  · exact (h _ _ h1).symm

lemma H_adj {k N : ℕ} {a b : HV k N} (h : HRel a b) (hne : a ≠ b) : (H k N).Adj a b :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩

/-- A proper colouring of `H k N` with three colours. -/
def Hcol {k N : ℕ} : HV k N → Fin 3
  | .u _ => 0
  | .f _ false => 1
  | .f _ true => 2
  | .tri _ 0 => 1
  | .tri _ 1 => 0
  | .tri _ 2 => 2
  | .y _ => 1
  | .z _ => 0

lemma Hcol_ne {k N : ℕ} {a b : HV k N} (h : (H k N).Adj a b) : Hcol a ≠ Hcol b := by
  have key : ∀ a b : HV k N, HRel a b → Hcol a ≠ Hcol b := by
    intro a b h
    rcases a with i | ⟨j, b1⟩ | ⟨i, r⟩ | i | i <;> rcases b with i' | ⟨j', b2⟩ | ⟨i', r'⟩ | i' | i' <;>
      simp only [HRel] at h
    · cases b2 <;> simp [Hcol]
    · simp [Hcol]
    · cases b1 <;> cases b2 <;> simp_all [Hcol]
    · obtain ⟨-, h⟩ := h
      fin_cases r <;> fin_cases r' <;> simp_all [Hcol]
    · simp [Hcol]
    · obtain ⟨-, rfl⟩ := h
      simp [Hcol]
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨-, h1 | h1⟩
  · exact key _ _ h1
  · exact (key _ _ h1).symm

lemma H_colorable (k N : ℕ) : (H k N).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk Hcol fun h => Hcol_ne h⟩

/-- `H k N` has chromatic number three. -/
theorem H_chromaticNumber {k N : ℕ} (hk : 1 ≤ k) : (H k N).chromaticNumber = 3 := by
  refine le_antisymm (H_colorable k N).chromaticNumber_le ?_
  have hc : (H k N).IsClique
      (({.u 0, .f ⟨0, hk⟩ false, .f ⟨0, hk⟩ true} : Finset (HV k N)) : Set (HV k N)) := by
    simp [SimpleGraph.isClique_iff, Set.pairwise_insert, H, HRel]
  have := hc.card_le_chromaticNumber
  simpa using this

/-- `H k N` is connected. -/
theorem H_connected {k N : ℕ} (hk : 1 ≤ k) : (H k N).Connected := by
  have key : ∀ a : HV k N, (H k N).Reachable (.u 0) a := by
    have hf : ∀ i j b, (H k N).Adj (.u i) (.f j b) := fun i j b => H_adj (by simp [HRel]) (by simp)
    have hy : ∀ i, (H k N).Adj (.u 0) (.y i) := fun i => H_adj (by simp [HRel]) (by simp)
    have hz : ∀ i, (H k N).Adj (.y i) (.z i) := fun i => H_adj (by simp [HRel]) (by simp)
    have hv : ∀ i, (H k N).Adj (.z i) (.tri i 0) := fun i => H_adj (by simp [HRel]) (by simp)
    have h0 : ∀ i, (H k N).Reachable (.u 0) (.tri i 0) := fun i =>
      ((hy i).reachable.trans (hz i).reachable).trans (hv i).reachable
    rintro (i | ⟨j, b⟩ | ⟨i, r⟩ | i | i)
    · exact (hf 0 ⟨0, hk⟩ false).reachable.trans (hf i ⟨0, hk⟩ false).symm.reachable
    · exact (hf 0 j b).reachable
    · by_cases hr : r = 0
      · subst hr; exact h0 i
      · refine (h0 i).trans (SimpleGraph.Adj.reachable (H_adj ⟨rfl, Ne.symm hr⟩ ?_))
        simp [Ne.symm hr]
    · exact (hy i).reachable
    · exact (hy i).reachable.trans (hz i).reachable
  have : Nonempty (HV k N) := ⟨.u 0⟩
  exact SimpleGraph.Connected.mk fun a b => (key a).symm.trans (key b)

end BlowupThresholdInterval
