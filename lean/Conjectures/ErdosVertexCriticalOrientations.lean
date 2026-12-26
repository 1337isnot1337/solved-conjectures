import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-!
# Removing edges from vertex-critical graphs of fixed dichromatic number

An orientation of a finite simple graph chooses one direction for every edge. A `q`-dicolouring
of an orientation is a `q`-colouring without monochromatic directed cycles, and the dichromatic
number of a graph is the least `q` such that every orientation has a `q`-dicolouring.
`deletionCounts e k` is the set of numbers of edges that can be deleted at once from some
`e`-edge graph that is vertex-critical at `k`, keeping the value `k`. So `f_d(e, k)` is its
greatest element.

The main statement is `extremal_deletion`:

* for `k ≥ 2`, at least `(k - 1) √(2e)` edges always remain;
* for every fixed `k ≥ 3` there is `C > 0` with `e - f_d(e, k) ≤ C √e` for all large `e`;
* `f_d(e, 2) = 0` for `e ≥ 3`;
* the only graph vertex-critical at `1` is the one-vertex graph.

The proof follows `results/erdos-vertex-critical-orientations/README.md`.
-/

open Finset
open scoped Classical

namespace ErdosVertexCriticalOrientations

/-! ## Definitions -/

/-- `D` chooses exactly one direction for every edge of `G`. -/
def Orientation {V : Type*} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  ∀ u v, (G.Adj u v ↔ D u v ∨ D v u) ∧ ¬ (D u v ∧ D v u)

/-- `D` has a colouring with `q` colours and no monochromatic directed cycle. -/
def Dicolorable {V : Type*} (D : V → V → Prop) (q : ℕ) : Prop :=
  ∃ c : V → Fin q, ∀ v : V,
    ¬ Relation.TransGen (fun x y => D x y ∧ c x = c y) v v

/-- `k` is the least number of colours that suffices for every orientation of `G`. -/
def HasDichromaticNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {q : ℕ | ∀ D : V → V → Prop, Orientation G D → Dicolorable D q} k

/-- `G` has dichromatic number `k`, and deleting any vertex lowers it. -/
def VertexCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasDichromaticNumber G k ∧
  ∀ v : V, ∃ q : ℕ, q < k ∧ HasDichromaticNumber (G.induce {w : V | w ≠ v}) q

/-- The numbers of edges that can be deleted simultaneously from an `e`-edge graph
vertex-critical at `k`, keeping the dichromatic number `k`. -/
def deletionCounts (e k : ℕ) : Set ℕ :=
  {r : ℕ | ∃ (n : ℕ) (G J : SimpleGraph (Fin n)),
    G.edgeSet.ncard = e ∧ VertexCritical G k ∧
    J ≤ G ∧ HasDichromaticNumber J k ∧ J.edgeSet.ncard + r = e}

/-! ## Cycles of a relation -/

section Relations

variable {V : Type*} {R : V → V → Prop}

/-- A cycle avoids the vertices that do not have both an incoming and an outgoing arc. -/
lemma transGen_avoid (X : V → Prop) (hX : ∀ x, X x → ∀ p s, R p x → R x s → False)
    {v : V} (h : Relation.TransGen R v v) :
    Relation.TransGen (fun a b => R a b ∧ ¬ X a ∧ ¬ X b) v v := by
  have key : ∀ a b, Relation.TransGen R a b → Relation.TransGen R b a →
      Relation.TransGen (fun a b => R a b ∧ ¬ X a ∧ ¬ X b) a b := by
    intro a b hab
    induction hab with
    | single hab =>
      intro hba
      obtain ⟨p, -, hp⟩ := Relation.TransGen.tail'_iff.1 hba
      obtain ⟨s, hs, -⟩ := Relation.TransGen.head'_iff.1 hba
      exact .single ⟨hab, fun hx => hX _ hx _ _ hp hab, fun hx => hX _ hx _ _ hab hs⟩
    | @tail b c hab hbc ih =>
      intro hca
      have hba : Relation.TransGen R b a := .head hbc hca
      have h1 := ih hba
      obtain ⟨p, -, hp⟩ := Relation.TransGen.tail'_iff.1 hab
      obtain ⟨s, hs, -⟩ := Relation.TransGen.head'_iff.1 (hca.trans hab)
      exact h1.tail ⟨hbc, fun hx => hX _ hx _ _ hp hbc, fun hx => hX _ hx _ _ hbc hs⟩
  exact key v v h h

/-- A relation along which a rank strictly increases has no cycle. -/
lemma not_transGen_of_rank (ρ : V → ℕ) (h : ∀ a b, R a b → ρ a < ρ b) (v : V) :
    ¬ Relation.TransGen R v v := by
  intro hv
  have : ∀ a b, Relation.TransGen R a b → ρ a < ρ b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)
  exact lt_irrefl _ (this v v hv)

/-- If every vertex has at most one neighbour of smaller rank, and neighbours have different
ranks, then an antisymmetric relation has no cycle. -/
lemma not_transGen_of_lower_neighbor [Finite V] (ρ : V → ℕ)
    (hanti : ∀ a b, R a b → ¬ R b a) (hne : ∀ a b, R a b → ρ a ≠ ρ b)
    (huniq : ∀ x y z, (R x y ∨ R y x) → (R x z ∨ R z x) → ρ y < ρ x → ρ z < ρ x → y = z)
    (v : V) : ¬ Relation.TransGen R v v := by
  intro hv
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {x | Relation.TransGen R x x} ρ
    (Set.toFinite _) ⟨v, hv⟩
  have hm' : Relation.TransGen R m m := hm
  obtain ⟨p, hmp, hpm⟩ := Relation.TransGen.tail'_iff.1 hm'
  obtain ⟨s, hms, hsm⟩ := Relation.TransGen.head'_iff.1 hm'
  have hp : Relation.TransGen R p p := Relation.TransGen.head' hpm hmp
  have hs : Relation.TransGen R s s := Relation.TransGen.tail' hsm hms
  have h1 : ρ p < ρ m := lt_of_le_of_ne (hmax p hp) (hne _ _ hpm)
  have h2 : ρ s < ρ m := lt_of_le_of_ne (hmax s hs) (hne _ _ hms).symm
  have : p = s := huniq m p s (Or.inr hpm) (Or.inl hms) h1 h2
  subst this
  exact hanti _ _ hpm hms

/-- In a finite acyclic relation there are sets of every size closed under predecessors. -/
lemma exists_lower_set [Finite V] (hR : ∀ x, ¬ Relation.TransGen R x x) (U : Finset V) :
    ∀ m, m ≤ U.card → ∃ L ⊆ U, L.card = m ∧ ∀ a ∈ L, ∀ b ∈ U, b ∉ L → ¬ R b a := by
  have : IsTrans V (Relation.TransGen R) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen R) := ⟨hR⟩
  have wf : WellFounded (Relation.TransGen R) := Finite.wellFounded_of_trans_of_irrefl _
  intro m
  induction m with
  | zero => exact fun _ => ⟨∅, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨L, hLU, hLc, hL⟩ := ih (by omega)
    have hne : (U \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hLU]
      omega
    obtain ⟨a, ha, hmin⟩ := wf.has_min (↑(U \ L) : Set V) hne
    rw [Finset.mem_coe, Finset.mem_sdiff] at ha
    refine ⟨insert a L, Finset.insert_subset ha.1 hLU, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha.2, hLc]
    · intro x hx b hbU hbL
      rw [Finset.mem_insert, not_or] at hbL
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact fun h => hmin b (by simpa using ⟨hbU, hbL.2⟩) (.single h)
      · exact hL x hx b hbU hbL.2

end Relations

/-! ## Orientations and colourings -/

/-- Every orientation of `G` has a `q`-dicolouring. -/
def Bound {V : Type*} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ D : V → V → Prop, Orientation G D → Dicolorable D q

/-- Every orientation of `G` has a `q`-colouring without monochromatic directed cycles
avoiding `v`. -/
def DelBound {V : Type*} (G : SimpleGraph V) (v : V) (q : ℕ) : Prop :=
  ∀ D : V → V → Prop, Orientation G D → ∃ c : V → Fin q, ∀ u,
    ¬ Relation.TransGen (fun x y => D x y ∧ c x = c y ∧ x ≠ v ∧ y ≠ v) u u

section Basic

variable {V W : Type*} {G : SimpleGraph V}

lemma Orientation.adj {D : V → V → Prop} (hD : Orientation G D) {u v : V} (h : D u v) :
    G.Adj u v := (hD u v).1.2 (Or.inl h)

lemma Orientation.asymm {D : V → V → Prop} (hD : Orientation G D) {u v : V} (h : D u v) :
    ¬ D v u := fun h' => (hD u v).2 ⟨h, h'⟩

/-- A graph has an orientation extending any antisymmetric choice on some of its edges. -/
lemma exists_orientation_extending (G : SimpleGraph V) (P : V → V → Prop)
    (hP : ∀ u v, P u v → G.Adj u v) (hP' : ∀ u v, P u v → ¬ P v u) :
    ∃ D, Orientation G D ∧ ∀ u v, P u v → D u v := by
  let _ : LinearOrder V := linearOrderOfSTO (WellOrderingRel (α := V))
  refine ⟨fun u v => P u v ∨ (G.Adj u v ∧ ¬ P v u ∧ ¬ P u v ∧ u < v), ?_, fun u v h => Or.inl h⟩
  intro u v
  constructor
  · constructor
    · intro h
      by_cases h1 : P u v
      · exact Or.inl (Or.inl h1)
      by_cases h2 : P v u
      · exact Or.inr (Or.inl h2)
      rcases lt_or_gt_of_ne h.ne with hlt | hlt
      · exact Or.inl (Or.inr ⟨h, h2, h1, hlt⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h1, h2, hlt⟩)
    · rintro ((h | h) | (h | h))
      · exact hP _ _ h
      · exact h.1
      · exact (hP _ _ h).symm
      · exact h.1.symm
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact hP' _ _ h1 h2
    · exact h2.2.1 h1
    · exact h1.2.1 h2
    · exact lt_asymm h1.2.2.2 h2.2.2.2

lemma exists_orientation (G : SimpleGraph V) : ∃ D, Orientation G D := by
  obtain ⟨D, hD, -⟩ := exists_orientation_extending G (fun _ _ => False) (by simp) (by simp)
  exact ⟨D, hD⟩

/-- `Bound` passes to any graph that maps injectively into `G` preserving edges. -/
lemma Bound.of_hom {G' : SimpleGraph W} {q : ℕ} (f : W → V) (hf : Function.Injective f)
    (hadj : ∀ a b, G'.Adj a b → G.Adj (f a) (f b)) (h : Bound G q) : Bound G' q := by
  intro D hD
  obtain ⟨E, hE, hext⟩ := exists_orientation_extending G
    (fun u v => ∃ a b, f a = u ∧ f b = v ∧ D a b)
    (by rintro _ _ ⟨a, b, rfl, rfl, hab⟩; exact hadj _ _ (hD.adj hab))
    (by
      rintro _ _ ⟨a, b, rfl, rfl, hab⟩ ⟨c, d, hc, hd, hcd⟩
      rw [hf hc, hf hd] at hcd
      exact hD.asymm hab hcd)
  obtain ⟨c, hc⟩ := h E hE
  refine ⟨c ∘ f, fun v hv => hc (f v) (Relation.TransGen.lift f ?_ v v hv)⟩
  exact fun a b hab => ⟨hext _ _ ⟨a, b, rfl, rfl, hab.1⟩, hab.2⟩

lemma Bound.anti {J : SimpleGraph V} {q : ℕ} (hJ : J ≤ G) (h : Bound G q) : Bound J q :=
  h.of_hom id Function.injective_id fun _ _ hab => hJ hab

lemma Bound.mono {q r : ℕ} (hqr : q ≤ r) (h : Bound G q) : Bound G r := by
  intro D hD
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨Fin.castLE hqr ∘ c, fun v hv => hc v (Relation.TransGen.mono ?_ v v hv)⟩
  exact fun a b hab => ⟨hab.1, Fin.castLE_injective hqr hab.2⟩

lemma hasDichromaticNumber_succ {q : ℕ} (h : Bound G (q + 1)) (h' : ¬ Bound G q) :
    HasDichromaticNumber G (q + 1) := by
  refine ⟨h, fun r hr => ?_⟩
  by_contra hlt
  exact h' (Bound.mono (by omega) hr)

lemma delBound_iff {v : V} {q : ℕ} (hq : 0 < q) :
    DelBound G v q ↔ Bound (G.induce {w : V | w ≠ v}) q := by
  constructor
  · intro h D hD
    obtain ⟨E, hE, hext⟩ := exists_orientation_extending G
      (fun x y => ∃ (hx : x ≠ v) (hy : y ≠ v), D ⟨x, hx⟩ ⟨y, hy⟩)
      (by rintro x y ⟨hx, hy, hxy⟩; exact hD.adj hxy)
      (by rintro x y ⟨hx, hy, hxy⟩ ⟨_, _, hyx⟩; exact hD.asymm hxy hyx)
    obtain ⟨c, hc⟩ := h E hE
    refine ⟨fun x => c x.1, fun u hu => hc u.1 (Relation.TransGen.lift Subtype.val ?_ u u hu)⟩
    exact fun a b hab => ⟨hext _ _ ⟨a.2, b.2, hab.1⟩, hab.2, a.2, b.2⟩
  · intro h D hD
    obtain ⟨c, hc⟩ := h (fun a b => D a.1 b.1) fun a b => by
      simpa using hD a.1 b.1
    refine ⟨fun x => if hx : x = v then ⟨0, hq⟩ else c ⟨x, hx⟩, fun u hu => ?_⟩
    obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.1 hu
    let g : V → {w : V | w ≠ v} := fun x => if hx : x = v then ⟨u, hw.2.2.1⟩ else ⟨x, hx⟩
    refine hc (g u) (Relation.TransGen.lift g ?_ u u hu)
    rintro a b ⟨hab, hcol, ha, hb⟩
    have hga : g a = ⟨a, ha⟩ := by simp [g, ha]
    have hgb : g b = ⟨b, hb⟩ := by simp [g, hb]
    change D (g a).1 (g b).1 ∧ c (g a) = c (g b)
    rw [hga, hgb]
    exact ⟨hab, by simpa [ha, hb] using hcol⟩

/-- The form in which vertex-criticality is proved. -/
lemma vertexCritical_of_delBound {q : ℕ} (hq : 0 < q) (h : HasDichromaticNumber G (q + 1))
    (hdel : ∀ v, DelBound G v q) : VertexCritical G (q + 1) := by
  refine ⟨h, fun v => ?_⟩
  have hb : ∃ r, Bound (G.induce {w : V | w ≠ v}) r := ⟨q, (delBound_iff hq).1 (hdel v)⟩
  refine ⟨Nat.find hb, ?_, Nat.find_spec hb, fun r hr => Nat.find_min' hb hr⟩
  exact Nat.lt_succ_of_le (Nat.find_min' hb ((delBound_iff hq).1 (hdel v)))

lemma delBound_of_vertexCritical {q : ℕ} (hq : 0 < q) (h : VertexCritical G (q + 1)) (v : V) :
    DelBound G v q := by
  obtain ⟨r, hr, h1, -⟩ := h.2 v
  exact (delBound_iff hq).2 (Bound.mono (by omega) h1)

/-- A graph whose orientations are all `1`-dicolourable is a forest. -/
lemma isAcyclic_of_bound_one (h : Bound G 1) : G.IsAcyclic := by
  intro u p hp
  obtain ⟨D, hD, hext⟩ := exists_orientation_extending G
    (fun x y => ∃ d ∈ p.darts, d.fst = x ∧ d.snd = y)
    (by rintro x y ⟨d, -, rfl, rfl⟩; exact d.adj)
    (by
      rintro x y ⟨d, hd, rfl, rfl⟩ ⟨d', hd', h1, h2⟩
      have hed : d.edge = d'.edge := by
        simp only [SimpleGraph.Dart.edge, h1, h2]
        exact Sym2.eq_swap
      have : d = d' := List.inj_on_of_nodup_map hp.isCircuit.isTrail.edges_nodup hd hd' hed
      subst this
      exact d.adj.ne h1)
  obtain ⟨c, hc⟩ := h D hD
  have walk : ∀ {a b : V} (w : G.Walk a b), (∀ d ∈ w.darts, d ∈ p.darts) → 0 < w.length →
      Relation.TransGen (fun x y => D x y ∧ c x = c y) a b := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a b d hab w ih =>
      intro hsub _
      have h1 : D a b ∧ c a = c b :=
        ⟨hext _ _ ⟨⟨(a, b), hab⟩, hsub _ (by simp), rfl, rfl⟩, Subsingleton.elim _ _⟩
      cases w with
      | nil => exact .single h1
      | cons hbd w' =>
        exact .head h1 (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (by simp))
  exact hc u (walk p (fun _ h => h) (by have := hp.three_le_length; omega))

end Basic

/-! ## The lower bound on the retained edges -/

/-- A subgraph of the same value as a vertex-critical graph has minimum degree at least `2q`. -/
lemma two_mul_le_degree {V : Type*} [Fintype V] {G J : SimpleGraph V} {q : ℕ}
    (hdel : ∀ v, DelBound G v q) (hJ : J ≤ G) (hJq : ¬ Bound J q) (v : V) :
    2 * q ≤ J.degree v := by
  by_contra hdeg
  apply hJq
  intro D hD
  obtain ⟨E, hE, hext⟩ := exists_orientation_extending G D (fun u w h => hJ (hD.adj h))
    (fun u w h => hD.asymm h)
  obtain ⟨c, hc⟩ := hdel v E hE
  have hcol : ∃ col : Fin q, ((J.neighborFinset v).filter fun u => c u = col).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ col : Fin q, 2 ≤
        ∑ col : Fin q, ((J.neighborFinset v).filter fun u => c u = col).card :=
      Finset.sum_le_sum fun col _ => hcon col
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      J.card_neighborFinset_eq_degree] at h1
    simp at h1
    omega
  obtain ⟨col, hcol⟩ := hcol
  refine ⟨Function.update c v col, fun u hu => ?_⟩
  have h2 := transGen_avoid (fun x => x = v) (fun x hx p s hp hs => by
    subst hx
    have hpx : p ≠ x := (hD.adj hp.1).ne
    have hxs : s ≠ x := (hD.adj hs.1).ne.symm
    have hcp : c p = col := by
      simpa [Function.update_of_ne hpx] using hp.2
    have hcs : c s = col := by
      have := hs.2
      rw [Function.update_self, Function.update_of_ne hxs] at this
      exact this.symm
    have : p = s := Finset.card_le_one.1 hcol p
      (by simp [(hD.adj hp.1).symm, hcp]) s (by simp [hD.adj hs.1, hcs])
    subst this
    exact hD.asymm hp.1 hs.1) hu
  obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.1 h2
  refine hc u (Relation.TransGen.mono ?_ u u h2)
  rintro a b ⟨⟨hab, he⟩, ha, hb⟩
  rw [Function.update_of_ne ha, Function.update_of_ne hb] at he
  exact ⟨hext _ _ hab, he, ha, hb⟩

lemma mul_card_le_card_edges {V : Type*} [Fintype V] {G J : SimpleGraph V} {q : ℕ}
    (hdel : ∀ v, DelBound G v q) (hJ : J ≤ G) (hJq : ¬ Bound J q) :
    q * Fintype.card V ≤ J.edgeFinset.card := by
  have h1 : ∑ _v : V, 2 * q ≤ ∑ v, J.degree v :=
    Finset.sum_le_sum fun v _ => two_mul_le_degree hdel hJ hJq v
  rw [J.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h1
  nlinarith

lemma ncard_edgeSet_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- At least `(k - 1) √(2e)` edges remain after any admissible simultaneous deletion. -/
theorem retained_edges_lower (k e r : ℕ) (hk : 2 ≤ k) (hr : r ∈ deletionCounts e k) :
    ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) ≤ (e : ℝ) - (r : ℝ) := by
  obtain ⟨n, G, J, hG, hcrit, hJ, hJk, hJr⟩ := hr
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have hq : 0 < q := by omega
  have hJq : ¬ Bound J q := fun h => by
    have := hJk.2 h
    omega
  have h1 := mul_card_le_card_edges (fun v => delBound_of_vertexCritical hq hcrit v) hJ hJq
  rw [Fintype.card_fin] at h1
  have h2 : 2 * e ≤ n * n := by
    have h3 := G.card_edgeFinset_le_card_choose_two
    rw [← ncard_edgeSet_eq, hG, Fintype.card_fin, Nat.choose_two_right] at h3
    have h4 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have h5 : Real.sqrt (2 * (e : ℝ)) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), sq]
    exact_mod_cast h2
  have h6 : (e : ℝ) - (r : ℝ) = (J.edgeSet.ncard : ℝ) := by
    rw [← hJr]
    push_cast
    ring
  rw [h6, ncard_edgeSet_eq]
  calc ((((q + 1 : ℕ)) : ℝ) - 1) * Real.sqrt (2 * (e : ℝ))
      = (q : ℝ) * Real.sqrt (2 * (e : ℝ)) := by push_cast; ring
    _ ≤ (q : ℝ) * n := by gcongr
    _ ≤ (J.edgeFinset.card : ℝ) := by exact_mod_cast h1

/-! ## The value two -/

lemma eq_of_vertexCritical_two {n e : ℕ} (he : 3 ≤ e) {G J : SimpleGraph (Fin n)}
    (hG : G.edgeSet.ncard = e) (hcrit : VertexCritical G 2) (hJ : J ≤ G)
    (hJk : HasDichromaticNumber J 2) : e ≤ J.edgeSet.ncard := by
  have hdel : ∀ v, DelBound G v 1 := fun v => delBound_of_vertexCritical one_pos hcrit v
  have hJq : ¬ Bound J 1 := fun h => by
    have := hJk.2 h
    omega
  have h1 := mul_card_le_card_edges hdel hJ hJq
  rw [Fintype.card_fin, one_mul] at h1
  rw [ncard_edgeSet_eq] at hG ⊢
  have hn : 3 ≤ n := by
    by_contra hn
    have h3 := G.card_edgeFinset_le_card_choose_two
    rw [hG, Fintype.card_fin] at h3
    have h4 : n.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [Nat.choose_self] at h4
    omega
  have hdeg : ∀ v, G.edgeFinset.card - G.degree v + 2 ≤ n := by
    intro v
    have hac : (G.induce ({v}ᶜ : Set (Fin n))).IsAcyclic :=
      isAcyclic_of_bound_one ((delBound_iff one_pos).1 (hdel v))
    have hcard : Fintype.card ({v}ᶜ : Set (Fin n)) = n - 1 := by
      rw [Fintype.card_compl_set]
      simp
    have : Nonempty ({v}ᶜ : Set (Fin n)) := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨F, hF, -, hFt⟩ := (SimpleGraph.connected_top
      (V := ({v}ᶜ : Set (Fin n)))).exists_isTree_le_of_le_of_isAcyclic le_top hac
    have h2 := hFt.card_edgeFinset
    have h3 := Finset.card_le_card (SimpleGraph.edgeFinset_mono hF)
    have h4 := G.card_edgeFinset_induce_compl_singleton v
    have h5 := G.card_edgeFinset_deleteIncidenceSet v
    omega
  have hsum : ∑ v, (G.edgeFinset.card - G.degree v + 2) ≤ ∑ _v : Fin n, n :=
    Finset.sum_le_sum fun v _ => hdeg v
  have hle : ∀ v, G.degree v ≤ G.edgeFinset.card := fun v => by
    rw [← G.card_incidenceFinset_eq_degree]
    refine Finset.card_le_card fun x hx => ?_
    rw [SimpleGraph.mem_incidenceFinset] at hx
    exact SimpleGraph.mem_edgeFinset.2 hx.1
  have hsplit : ∑ v, (G.edgeFinset.card - G.degree v + 2) + ∑ v, G.degree v =
      n * (G.edgeFinset.card + 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl
      (fun v _ => show G.edgeFinset.card - G.degree v + 2 + G.degree v
        = G.edgeFinset.card + 2 by have := hle v; omega)]
    simp
  rw [G.sum_degrees_eq_twice_card_edges] at hsplit
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have h5 : n * e + 2 * n ≤ n * n + 2 * e := by
    rw [hG] at hsplit hsum
    nlinarith
  have h6 : e ≤ n := by
    by_contra h
    obtain ⟨d, hd⟩ : ∃ d, e = n + d + 1 := ⟨e - n - 1, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    subst hd hm
    nlinarith
  omega

/-- The cycle on `n + 3` vertices is vertex-critical at two. -/
lemma cycle_critical (n : ℕ) : VertexCritical (SimpleGraph.cycleGraph (n + 3)) 2 := by
  have hdel : ∀ v, DelBound (SimpleGraph.cycleGraph (n + 3)) v 1 := by
    intro v D hD
    refine ⟨fun _ => 0, fun u hu => ?_⟩
    have hR : ∀ a b : Fin (n + 3), D a b ∧ a ≠ v ∧ b ≠ v →
        ¬ (D b a ∧ b ≠ v ∧ a ≠ v) := fun a b h h' => hD.asymm h.1 h'.1
    have key : ∀ x y : Fin (n + 3), (SimpleGraph.cycleGraph (n + 3)).Adj x y → y ≠ v →
        (y - v).val < (x - v).val → y = x - 1 := by
      intro x y hxy hy hlt
      rcases (SimpleGraph.cycleGraph_adj (n := n + 1)).1 hxy with h | h
      · rw [← h]
        abel
      · exfalso
        have h1 : y - v = (x - v) + 1 := by
          rw [← h]
          abel
        rw [h1, Fin.val_add_one] at hlt
        split_ifs at hlt with hl
        · apply hy
          rw [← sub_eq_zero, h1, hl, Fin.last_add_one]
        · omega
    refine not_transGen_of_lower_neighbor (R := fun a b => D a b ∧ a ≠ v ∧ b ≠ v)
      (fun x => (x - v).val) hR ?_ ?_ u (Relation.TransGen.mono ?_ u u hu)
    · intro a b h hρ
      have : a = b := sub_left_injective (Fin.ext hρ)
      exact (hD.adj h.1).ne this
    · intro x y z hy hz hyx hzx
      have h1 : y = x - 1 := by
        rcases hy with h | h
        · exact key x y (hD.adj h.1) h.2.2 hyx
        · exact key x y (hD.adj h.1).symm h.2.1 hyx
      have h2 : z = x - 1 := by
        rcases hz with h | h
        · exact key x z (hD.adj h.1) h.2.2 hzx
        · exact key x z (hD.adj h.1).symm h.2.1 hzx
      rw [h1, h2]
    · exact fun a b h => ⟨h.1, h.2.2⟩
  have htwo : Bound (SimpleGraph.cycleGraph (n + 3)) 2 := by
    intro D hD
    obtain ⟨c, hc⟩ := hdel 0 D hD
    refine ⟨fun x => if x = 0 then 1 else 0, fun u hu => ?_⟩
    have h1 := transGen_avoid (fun x : Fin (n + 3) => x = 0) (fun x hx p s hp _ => by
      subst hx
      have hp0 : p ≠ 0 := (hD.adj hp.1).ne
      have := hp.2
      simp [hp0] at this) hu
    refine hc u (Relation.TransGen.mono ?_ u u h1)
    rintro a b ⟨⟨hab, -⟩, ha, hb⟩
    exact ⟨hab, Subsingleton.elim _ _, ha, hb⟩
  have hone : ¬ Bound (SimpleGraph.cycleGraph (n + 3)) 1 := by
    intro h
    have h2 : (2 : Fin (n + 3)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_two, Fin.val_zero] at this
      omega
    obtain ⟨c, hc⟩ := h (fun x y => y = x + 1) (fun x y => by
      refine ⟨?_, fun h => ?_⟩
      · rw [SimpleGraph.cycleGraph_adj (n := n + 1), sub_eq_iff_eq_add', sub_eq_iff_eq_add',
          or_comm]
      · obtain ⟨h1, h3⟩ := h
        apply h2
        have : x + (2 : Fin (n + 3)) = x + 0 :=
          calc x + 2 = x + 1 + 1 := by rw [add_assoc]; rfl
            _ = y + 1 := by rw [← h1]
            _ = x + 0 := by rw [add_zero]; exact h3.symm
        exact add_left_cancel this)
    have path : ∀ (m : ℕ) (hm : m + 1 < n + 3), Relation.TransGen
        (fun x y : Fin (n + 3) => y = x + 1 ∧ c x = c y) 0 ⟨m + 1, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine .single ⟨Fin.ext ?_, Subsingleton.elim _ _⟩
        simp
      | succ m ih =>
        intro hm
        refine (ih (by omega)).tail ⟨Fin.ext ?_, Subsingleton.elim _ _⟩
        rw [Fin.val_add_one_of_lt]
        exact Fin.lt_def.2 (by simp; omega)
    refine hc 0 ((path (n + 1) (by omega)).tail ⟨?_, Subsingleton.elim _ _⟩)
    exact (Fin.last_add_one (n + 2)).symm
  exact vertexCritical_of_delBound one_pos (hasDichromaticNumber_succ htwo hone) hdel

/-- At value two no edge can be deleted. -/
theorem deletion_two (e : ℕ) (he : 3 ≤ e) : IsGreatest (deletionCounts e 2) 0 := by
  constructor
  · obtain ⟨n, rfl⟩ : ∃ n, e = n + 3 := ⟨e - 3, by omega⟩
    have hcard : (SimpleGraph.cycleGraph (n + 3)).edgeSet.ncard = n + 3 := by
      rw [ncard_edgeSet_eq]
      have := (SimpleGraph.cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
      simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at this
      have hE : (SimpleGraph.cycleGraph (n + 3)).edgeFinset.card = n + 3 := by omega
      convert hE
    exact ⟨n + 3, _, _, hcard, cycle_critical n, le_rfl, (cycle_critical n).1,
      by rw [hcard, add_zero]⟩
  · rintro r ⟨n, G, J, hG, hcrit, hJ, hJk, hJr⟩
    have := eq_of_vertexCritical_two he hG hcrit hJ hJk
    omega

/-! ## The value one -/

/-- The only graph vertex-critical at one is the one-vertex graph. -/
theorem vertexCritical_one_iff (n : ℕ) (G : SimpleGraph (Fin n)) :
    VertexCritical G 1 ↔ n = 1 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rcases Nat.eq_zero_or_pos n with rfl | hn'
      · have h0 : Bound G 0 := fun D _ => ⟨fun x => x.elim0, fun x => x.elim0⟩
        have := h.1.2 h0
        omega
      · omega
    · obtain ⟨q, hq, h1, -⟩ := h.2 ⟨0, by omega⟩
      have hq0 : q = 0 := by omega
      subst hq0
      obtain ⟨D, hD⟩ := exists_orientation (G.induce {w : Fin n | w ≠ ⟨0, by omega⟩})
      obtain ⟨c, -⟩ := h1 D hD
      exact (c ⟨⟨1, by omega⟩, by simp⟩).elim0
  · rintro rfl
    have hb : Bound G 1 := by
      intro D hD
      refine ⟨fun _ => 0, fun v hv => ?_⟩
      obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.1 hv
      exact (hD.adj hw.1).ne (Subsingleton.elim _ _)
    refine ⟨hasDichromaticNumber_succ hb fun h0 => ?_, fun v => ?_⟩
    · obtain ⟨D, hD⟩ := exists_orientation G
      obtain ⟨c, -⟩ := h0 D hD
      exact (c 0).elim0
    · have : IsEmpty {w : Fin 1 | w ≠ v} := ⟨fun w => w.2 (Subsingleton.elim _ _)⟩
      exact ⟨0, one_pos, fun D _ => ⟨isEmptyElim, isEmptyElim⟩, fun _ _ => Nat.zero_le _⟩

/-! ## The auxiliary graph -/

/-- A complete multipartite graph with large parts is not `(q - 1)`-dicolourable
(the counting argument of Mohar and Wu). -/
lemma exists_multipartite_not_bound (q : ℕ) (hq : 2 ≤ q) :
    ∃ N : ℕ, ¬ Bound (SimpleGraph.comap Prod.fst (⊤ : SimpleGraph (Fin q)) :
      SimpleGraph (Fin q × Fin N)) (q - 1) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 6 * q := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * r * (q - 1) := ⟨_, rfl⟩
  refine ⟨N, fun hbound => ?_⟩
  let V := Fin q × Fin N
  let bit : Fin q → Fin q → Fin N → Fin N → V × V := fun i j a b =>
    if i < j then ((i, a), (j, b)) else ((j, b), (i, a))
  let bad : Fin q → Fin q → Finset (Fin N) → Finset (Fin N) → Finset (V × V → Bool) :=
    fun i j A B => if i = j then ∅ else
      univ.filter fun f => ∀ a ∈ A, ∀ b ∈ B, f (bit i j a b) = decide (i < j)
  set M := Fintype.card (V × V) with hM
  have hbad : ∀ i j, ∀ A ∈ univ.powersetCard r, ∀ B ∈ univ.powersetCard r,
      (bad i j A B).card ≤ 2 ^ (M - r * r) := by
    intro i j A hA B hB
    by_cases hij : i = j
    · simp [bad, hij]
    set T : Finset (V × V) := (A ×ˢ B).image fun p => bit i j p.1 p.2 with hT
    have hTc : T.card = r * r := by
      rw [hT, Finset.card_image_of_injective, Finset.card_product,
        (Finset.mem_powersetCard.1 hA).2, (Finset.mem_powersetCard.1 hB).2]
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [bit] at h
      split_ifs at h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Prod.ext_iff.1 h1).2 (Prod.ext_iff.1 h2).2
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Prod.ext_iff.1 h2).2 (Prod.ext_iff.1 h1).2
    have hsub : bad i j A B ⊆ Fintype.piFinset
        fun p => if p ∈ T then {decide (i < j)} else univ := by
      intro f hf
      simp only [bad, ite_eq_right hij, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Fintype.mem_piFinset]
      intro p
      split_ifs with hp
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_product] at hab
        exact Finset.mem_singleton.2 (hf a hab.1 b hab.2)
      · exact Finset.mem_univ _
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ,
      Fintype.card_bool]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_univ_sdiff, hTc]
  have hgood : ∃ f : V × V → Bool, ∀ i j, ∀ A ∈ univ.powersetCard r,
      ∀ B ∈ univ.powersetCard r, f ∉ bad i j A B := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (V × V → Bool)) ⊆ univ.biUnion fun i => univ.biUnion fun j =>
        (univ.powersetCard r).biUnion fun A => (univ.powersetCard r).biUnion fun B =>
          bad i j A B := by
      intro f _
      obtain ⟨i, j, A, hA, B, hB, h⟩ := hcon f
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, j, A, hA, B, hB, h⟩
    have h1 : 2 ^ M ≤ q * (q * (2 ^ N * (2 ^ N * 2 ^ (M - r * r)))) := by
      have hP : ((univ : Finset (Fin N)).powersetCard r).card ≤ 2 ^ N := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_le_two_pow _ _
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ← hM] at h2
      refine h2.trans ?_
      refine (Finset.card_biUnion_le_card_mul _ _ (q * (2 ^ N * (2 ^ N * 2 ^ (M - r * r))))
        fun i _ => ?_).trans (by simp)
      refine (Finset.card_biUnion_le_card_mul _ _ (2 ^ N * (2 ^ N * 2 ^ (M - r * r)))
        fun j _ => ?_).trans (by simp)
      refine (Finset.card_biUnion_le_card_mul _ _ (2 ^ N * 2 ^ (M - r * r))
        fun A hA => ?_).trans (Nat.mul_le_mul_right _ hP)
      exact (Finset.card_biUnion_le_card_mul _ _ _ fun B hB => hbad i j A hA B hB).trans
        (Nat.mul_le_mul_right _ hP)
    have hrM : r * r ≤ M := by
      have hrN : r ≤ N := by
        rw [hN]
        calc r ≤ 2 * r * 1 := by omega
          _ ≤ 2 * r * (q - 1) := Nat.mul_le_mul_left _ (by omega)
      have hNV : N ≤ Fintype.card V := by
        simp only [V, Fintype.card_prod, Fintype.card_fin]
        exact Nat.le_mul_of_pos_left _ (by omega)
      rw [hM, Fintype.card_prod]
      exact Nat.mul_le_mul (hrN.trans hNV) (hrN.trans hNV)
    have h3 : q * q < 2 ^ (r * r - 2 * N) := by
      have h4 : q < 2 ^ q := Nat.lt_two_pow_self
      have h5 : q * q < 2 ^ (q + q) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' h4 h4
      refine h5.trans_le (Nat.pow_le_pow_right two_pos ?_)
      have h6 : 2 * N + (q + q) ≤ r * r := by
        obtain ⟨p, hp⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
        rw [hN, hr, hp, Nat.add_sub_cancel]
        nlinarith
      omega
    have h7 : 2 * N ≤ r * r := by
      have : 0 < 2 ^ (r * r - 2 * N) := by positivity
      by_contra h
      rw [Nat.sub_eq_zero_of_le (by omega), pow_zero] at h3
      nlinarith
    have h8 : 2 ^ M = 2 ^ (r * r - 2 * N) * (2 ^ N * (2 ^ N * 2 ^ (M - r * r))) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [h8, ← mul_assoc q q] at h1
    exact absurd (Nat.le_of_mul_le_mul_right h1 (by positivity)) (not_le.2 h3)
  obtain ⟨f, hf⟩ := hgood
  let K : SimpleGraph V := SimpleGraph.comap Prod.fst (⊤ : SimpleGraph (Fin q))
  have hK : ∀ u v : V, K.Adj u v ↔ u.1 ≠ v.1 := fun _ _ => Iff.rfl
  let D : V → V → Prop := fun u v => u.1 ≠ v.1 ∧
    (if u.1 < v.1 then f (u, v) = true else f (v, u) = false)
  have hD : Orientation K D := by
    intro u v
    rw [hK]
    rcases lt_trichotomy u.1 v.1 with h | h | h
    · simp only [D, ite_eq_left h, ite_eq_right h.asymm]
      cases f (u, v) <;> simp [h.ne, h.ne']
    · simp [D, h]
    · simp only [D, ite_eq_left h, ite_eq_right h.asymm]
      cases f (v, u) <;> simp [h.ne, h.ne']
  obtain ⟨c, hc⟩ := hbound D hD
  have hpart : ∀ i : Fin q, ∃ col : Fin (q - 1),
      2 * r ≤ (univ.filter fun a => c (i, a) = col).card := by
    intro i
    have : Nonempty (Fin (q - 1)) := ⟨⟨0, by omega⟩⟩
    exact Fintype.exists_le_card_fiber_of_mul_le_card (fun a => c (i, a))
      (by rw [Fintype.card_fin, Fintype.card_fin, hN, mul_comm])
  choose col hcol using hpart
  obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt col
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq (hcol i)
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq (hcol j)
  have hPcol : ∀ a ∈ P, c (i, a) = col i := fun a ha => (Finset.mem_filter.1 (hP ha)).2
  have hQcol : ∀ b ∈ Q, c (j, b) = col i := fun b hb => by
    rw [hcij]
    exact (Finset.mem_filter.1 (hQ hb)).2
  let P' : Finset V := P.image fun a => (i, a)
  let Q' : Finset V := Q.image fun b => (j, b)
  have hP'c : P'.card = 2 * r := by
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective i), hPc]
  have hQ'c : Q'.card = 2 * r := by
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective j), hQc]
  have hdisj : Disjoint P' Q' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    exact hij (congrArg Prod.fst hb).symm
  let R : V → V → Prop := fun x y => D x y ∧ c x = col i ∧ c y = col i
  have hRac : ∀ x, ¬ Relation.TransGen R x x := fun x h =>
    hc x (Relation.TransGen.mono (fun a b hab => ⟨hab.1, hab.2.1.trans hab.2.2.symm⟩) x x h)
  obtain ⟨L, hLU, hLc, hL⟩ := exists_lower_set hRac (P' ∪ Q') (2 * r)
    (by rw [Finset.card_union_of_disjoint hdisj]; omega)
  have hUcol : ∀ x ∈ P' ∪ Q', c x = col i := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact hPcol a ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      exact hQcol b hb
  -- One part fills at least half of the lower set and the other at least half of the rest.
  have main : ∀ (i₁ i₂ : Fin q) (S T : Finset (Fin N)), i₁ ≠ i₂ →
      S.image (fun a => (i₁, a)) ⊆ P' ∪ Q' → T.image (fun b => (i₂, b)) ⊆ P' ∪ Q' →
      r ≤ (S.filter fun a => (i₁, a) ∈ L).card → r ≤ (T.filter fun b => (i₂, b) ∉ L).card →
      False := by
    intro i₁ i₂ S T hne hS hT h1 h2
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq h1
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq h2
    refine hf i₁ i₂ A (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hAc⟩) B
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hBc⟩) ?_
    simp only [bad, ite_eq_right hne, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha b hb
    have ha' := Finset.mem_filter.1 (hA ha)
    have hb' := Finset.mem_filter.1 (hB hb)
    have haU : (i₁, a) ∈ P' ∪ Q' := hS (Finset.mem_image_of_mem _ ha'.1)
    have hbU : (i₂, b) ∈ P' ∪ Q' := hT (Finset.mem_image_of_mem _ hb'.1)
    have hnot : ¬ D (i₂, b) (i₁, a) := fun h =>
      hL _ ha'.2 _ hbU hb'.2 ⟨h, hUcol _ hbU, hUcol _ haU⟩
    have hDab : D (i₁, a) (i₂, b) := (((hD (i₁, a) (i₂, b)).1.1 hne).resolve_right hnot)
    have h3 := hDab.2
    change (if i₁ < i₂ then f ((i₁, a), (i₂, b)) = true
      else f ((i₂, b), (i₁, a)) = false) at h3
    by_cases hlt : i₁ < i₂
    · rw [ite_eq_left hlt] at h3
      simp [bit, hlt, h3]
    · rw [ite_eq_right hlt] at h3
      simp [bit, hlt, h3]
  have hcount : (P.filter fun a => (i, a) ∈ L).card + (Q.filter fun b => (j, b) ∈ L).card
      = 2 * r := by
    have h1 : (L ∩ P').card + (L ∩ Q').card = 2 * r := by
      rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hLU, hLc]
    have h2 : ∀ (i₀ : Fin q) (S : Finset (Fin N)),
        (L ∩ S.image fun a => (i₀, a)).card = (S.filter fun a => (i₀, a) ∈ L).card := by
      intro i₀ S
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image,
        Finset.card_image_of_injective _ (Prod.mk_right_injective i₀)]
    rwa [h2 i P, h2 j Q] at h1
  have hPsplit := Finset.card_filter_add_card_filter_not (s := P) fun a => (i, a) ∈ L
  have hQsplit := Finset.card_filter_add_card_filter_not (s := Q) fun b => (j, b) ∈ L
  rcases le_or_gt r (P.filter fun a => (i, a) ∈ L).card with h | h
  · exact main i j P Q hij Finset.subset_union_left Finset.subset_union_right h (by omega)
  · exact main j i Q P hij.symm Finset.subset_union_right Finset.subset_union_left
      (by omega) (by omega)

/-- For `q ≥ 2` there is a `q`-colourable graph with an orientation that is not
`(q - 1)`-dicolourable, such that deleting any vertex makes every orientation
`(q - 1)`-dicolourable. -/
lemma exists_gadget (q : ℕ) (hq : 2 ≤ q) :
    ∃ (s : ℕ) (S : SimpleGraph (Fin s)) (σ : Fin s → Fin q), 0 < s ∧
      (∀ x y, S.Adj x y → σ x ≠ σ y) ∧ ¬ Bound S (q - 1) ∧ ∀ w, DelBound S w (q - 1) := by
  let P : ℕ → Prop := fun s => ∃ S : SimpleGraph (Fin s),
    (∃ σ : Fin s → Fin q, ∀ x y, S.Adj x y → σ x ≠ σ y) ∧ ¬ Bound S (q - 1)
  have hex : ∃ s, P s := by
    obtain ⟨N, hN⟩ := exists_multipartite_not_bound q hq
    let e := Fintype.equivFin (Fin q × Fin N)
    refine ⟨_, (SimpleGraph.comap Prod.fst (⊤ : SimpleGraph (Fin q))).comap e.symm,
      ⟨fun x => (e.symm x).1, fun x y h => h⟩, fun h => hN ?_⟩
    exact h.of_hom e e.injective fun a b hab => by simpa using hab
  obtain ⟨S, ⟨σ, hσ⟩, hS⟩ := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra h
    have h0 : Nat.find hex = 0 := by omega
    have : IsEmpty (Fin (Nat.find hex)) := by
      rw [h0]
      infer_instance
    exact hS fun D _ => ⟨isEmptyElim, isEmptyElim⟩
  refine ⟨_, S, σ, hpos, hσ, hS, fun w => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have key : ∀ (s : ℕ) (hs : s = m + 1) (S : SimpleGraph (Fin s)) (σ : Fin s → Fin q),
      (∀ x y, S.Adj x y → σ x ≠ σ y) → ¬ P m → ∀ w, DelBound S w (q - 1) := by
    intro s hs S σ hσ hP w
    subst hs
    have hb : Bound (S.comap w.succAbove) (q - 1) := by
      by_contra h
      exact hP ⟨_, ⟨σ ∘ w.succAbove, fun x y hxy => hσ _ _ hxy⟩, h⟩
    refine (delBound_iff (by omega)).2 (hb.of_hom
      (fun x : {x : Fin (m + 1) | x ≠ w} => (Fin.exists_succAbove_eq x.2).choose)
      (fun x y h => ?_) (fun x y h => ?_))
    · have hx := (Fin.exists_succAbove_eq x.2).choose_spec
      have hy := (Fin.exists_succAbove_eq y.2).choose_spec
      refine Subtype.ext ?_
      rw [← hx, ← hy]
      exact congrArg _ h
    · change S.Adj (w.succAbove _) (w.succAbove _)
      rw [(Fin.exists_succAbove_eq x.2).choose_spec, (Fin.exists_succAbove_eq y.2).choose_spec]
      exact h
  exact key _ hm S σ hσ (Nat.find_min hex (by omega)) w

/-! ## Attaching the auxiliary graph to the edges of a base graph -/

section Construction

variable {P I : Type*} [Fintype P] [Fintype I] {s q : ℕ}

omit [Fintype P] in
/-- Take a base graph with edges `a i — b i` that has no `q`-colouring but has one after deleting
any vertex or edge. Attach a copy of `S` to every edge, giving `H`, and add the edges of `T`
between marked vertices of copies, giving `G`. Then `G` and `H` have dichromatic number `q + 1`
and `G` is vertex-critical. -/
lemma exists_host (hq : 2 ≤ q) (a b : I → P) (hab : ∀ i, a i ≠ b i)
    (hinj : Function.Injective fun i => s(a i, b i))
    (hcol : ∀ c : P → Fin q, ∃ i, c (a i) = c (b i))
    (hv : ∀ v, ∃ c : P → Fin q, ∀ i, a i ≠ v → b i ≠ v → c (a i) ≠ c (b i))
    (he : ∀ f, ∃ c : P → Fin q, (∀ i, i ≠ f → c (a i) ≠ c (b i)) ∧ c (a f) = c (b f))
    (S : SimpleGraph (Fin s)) (σ : Fin s → Fin q) (hs : 0 < s)
    (hσ : ∀ x y, S.Adj x y → σ x ≠ σ y) (hS : ¬ Bound S (q - 1))
    (hSdel : ∀ w, DelBound S w (q - 1))
    (L R : Finset I) (hLR : Disjoint L R) (T : Finset (I × I)) (hT : T ⊆ L ×ˢ R) :
    ∃ G H : SimpleGraph (P ⊕ I × Fin s), H ≤ G ∧ (∀ v, DelBound G v q) ∧
      HasDichromaticNumber G (q + 1) ∧ HasDichromaticNumber H (q + 1) ∧
      H.edgeSet.ncard = Fintype.card I * (1 + 2 * s + S.edgeSet.ncard) ∧
      G.edgeSet.ncard = Fintype.card I * (1 + 2 * s + S.edgeSet.ncard) + T.card := by
  let z : Fin s := ⟨0, hs⟩
  let φ : I × (Unit ⊕ Fin s ⊕ Fin s ⊕ S.edgeSet) → Sym2 (P ⊕ I × Fin s) := fun p =>
    match p.2 with
    | .inl _ => s(.inl (a p.1), .inl (b p.1))
    | .inr (.inl w) => s(.inl (a p.1), .inr (p.1, w))
    | .inr (.inr (.inl w)) => s(.inl (b p.1), .inr (p.1, w))
    | .inr (.inr (.inr e)) => Sym2.map (fun w => .inr (p.1, w)) e.1
  let ψ : I × I → Sym2 (P ⊕ I × Fin s) := fun p => s(.inr (p.1, z), .inr (p.2, z))
  let H : SimpleGraph (P ⊕ I × Fin s) := SimpleGraph.fromEdgeSet (Set.range φ)
  let G : SimpleGraph (P ⊕ I × Fin s) := SimpleGraph.fromEdgeSet (Set.range φ ∪ ψ '' T)
  have hHG : H ≤ G := SimpleGraph.fromEdgeSet_mono Set.subset_union_left
  have hTne : ∀ p ∈ T, p.1 ≠ p.2 ∧ p.1 ∈ L ∧ p.2 ∈ R ∧ p.1 ∉ R ∧ p.2 ∉ L := by
    intro p hp
    have h := Finset.mem_product.1 (hT hp)
    have h1 := Finset.disjoint_left.1 hLR h.1
    have h2 := Finset.disjoint_right.1 hLR h.2
    exact ⟨fun hc => h1 (hc ▸ h.2), h.1, h.2, h1, h2⟩
  -- The edges of `φ` and `ψ` are distinct and none is a loop.
  have hφdiag : ∀ p, ¬ (φ p).IsDiag := by
    rintro ⟨i, (_ | w | w | ⟨e, he'⟩)⟩
    · simpa [φ] using hab i
    · simp [φ]
    · simp [φ]
    · simp only [φ]
      rw [Sym2.isDiag_map fun x y h => (Prod.mk.inj (Sum.inr_injective h)).2]
      exact S.not_isDiag_of_mem_edgeSet he'
  have hφ : Function.Injective φ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    rcases x with _ | w | w | ⟨e, hee⟩ <;> rcases y with _ | w' | w' | ⟨e', hee'⟩
    all_goals
      try induction e using Sym2.ind with | _ x1 x2 => ?_
      try induction e' using Sym2.ind with | _ y1 y2 => ?_
      simp only [φ, Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false, false_and, or_false] at h
    · have : i = j := hinj (Sym2.eq_iff.2 h)
      subst this
      rfl
    · obtain ⟨h1, rfl, rfl⟩ := h
      rfl
    · obtain ⟨h1, rfl, rfl⟩ := h
      exact absurd h1 (hab i)
    · obtain ⟨h1, rfl, rfl⟩ := h
      exact absurd h1.symm (hab i)
    · obtain ⟨h1, rfl, rfl⟩ := h
      rfl
    · have hij : i = j := by
        rcases h with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> exact h
      subst hij
      have : s(x1, x2) = s(y1, y2) := by
        rw [Sym2.eq_iff]
        simpa using h
      simp [this]
  have hφψ : ∀ p, ∀ t ∈ T, φ p ≠ ψ t := by
    rintro ⟨i, x⟩ t ht h
    obtain ⟨hne, -⟩ := hTne t ht
    rcases x with _ | w | w | ⟨e, hee⟩
    all_goals
      try induction e using Sym2.ind with | _ x1 x2 => ?_
      simp only [φ, ψ, Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false, false_and, or_false] at h
    rcases h with ⟨⟨h1, -⟩, h2, -⟩ | ⟨⟨h1, -⟩, h2, -⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)
  have hψ : Set.InjOn ψ T := by
    intro p hp t ht h
    simp only [ψ, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext h1 h2
    · exact absurd (hTne p hp).2.1 (h1 ▸ (Finset.disjoint_right.1 hLR (hTne t ht).2.2.1))
  have hHedge : H.edgeSet = Set.range φ := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨p, rfl⟩
    exact hφdiag p
  have hGedge : G.edgeSet = Set.range φ ∪ ψ '' T := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ (⟨p, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hφdiag p
    · simpa [ψ] using (hTne t ht).1
  have hrange : (Set.range φ).ncard = Fintype.card I * (1 + 2 * s + S.edgeSet.ncard) := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hφ, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card (α := S.edgeSet)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    ring
  -- Description of the adjacencies.
  have hGadj : ∀ x y, G.Adj x y → (∃ p, φ p = s(x, y)) ∨ ∃ t ∈ T, ψ t = s(x, y) := by
    intro x y h
    have : s(x, y) ∈ G.edgeSet := h
    rw [hGedge] at this
    exact this
  have adj_base : ∀ x y, G.Adj (.inl x) (.inl y) → ∃ i, s(x, y) = s(a i, b i) := by
    intro x y h
    rcases hGadj _ _ h with ⟨⟨i, p⟩, hp⟩ | ⟨t, -, ht⟩
    · rcases p with _ | w | w | ⟨e, hee⟩
      · refine ⟨i, ?_⟩
        rw [Sym2.eq_iff]
        simp only [φ, Sym2.eq_iff, Sum.inl.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · simp [φ] at hp
      · simp [φ] at hp
      · induction e using Sym2.ind with | _ x1 x2 => ?_
        simp [φ] at hp
    · simp [ψ] at ht
  have adj_copy : ∀ i w y, G.Adj (.inr (i, w)) y →
      y = .inl (a i) ∨ y = .inl (b i) ∨ (∃ w', S.Adj w w' ∧ y = .inr (i, w')) ∨
        (∃ j, w = z ∧ ((i, j) ∈ T ∨ (j, i) ∈ T) ∧ y = .inr (j, z)) := by
    intro i w y h
    rcases hGadj _ _ h with ⟨⟨j, p⟩, hp⟩ | ⟨t, ht, htt⟩
    · rcases p with _ | w' | w' | ⟨e, hee⟩
      · simp [φ] at hp
      · simp only [φ, Sym2.eq_iff, reduceCtorEq, false_and, false_or, Sum.inr.injEq,
          Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, -⟩ := hp
        exact Or.inl rfl
      · simp only [φ, Sym2.eq_iff, reduceCtorEq, false_and, false_or, Sum.inr.injEq,
          Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, -⟩ := hp
        exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr (Or.inl ?_))
        induction e using Sym2.ind with | _ x1 x2 => ?_
        simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hp
        rcases hp with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h1)
          exact ⟨x2, hee, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h2)
          exact ⟨x1, S.symm.symm _ _ hee, rfl⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨t1, t2⟩ := t
      simp only [ψ, Sym2.eq_iff] at htt
      rcases htt with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h1)
        exact ⟨t2, rfl, Or.inl ht, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h2)
        exact ⟨t1, rfl, Or.inr ht, rfl⟩
  -- The colourings of the copies: the mark of a copy gets colour `mark i`.
  let zero : Fin q := ⟨0, by omega⟩
  let one : Fin q := ⟨1, by omega⟩
  have h01 : zero ≠ one := by simp [zero, one, Fin.ext_iff]
  let mark : I → Fin q := fun i => if i ∈ L then zero else one
  let κ : I → Fin s → Fin q := fun i w => Equiv.swap (σ z) (mark i) (σ w)
  have hκ : ∀ i w w', S.Adj w w' → κ i w ≠ κ i w' := fun i w w' h hc =>
    hσ w w' h ((Equiv.swap _ _).injective hc)
  have hκz : ∀ i, κ i z = mark i := fun i => Equiv.swap_apply_left _ _
  have hmarkT : ∀ i j, (i, j) ∈ T → mark i ≠ mark j := by
    intro i j h
    obtain ⟨-, hi, -, -, hj⟩ := hTne _ h
    simp only [mark, ite_eq_left hi, ite_eq_right hj]
    exact h01
  -- Vertex deletions.
  have hdel : ∀ v, DelBound G v q := by
    rintro (v₀ | ⟨f, w₀⟩) D hD
    · obtain ⟨c₀, hc₀⟩ := hv v₀
      let c : P ⊕ I × Fin s → Fin q := Sum.elim c₀ fun p => κ p.1 p.2
      refine ⟨c, fun u hu => ?_⟩
      have h1 := transGen_avoid (fun x => ∃ p, x = Sum.inr p) (fun x hx p t hp ht => by
        obtain ⟨⟨i, w⟩, rfl⟩ := hx
        have base : ∀ y, G.Adj (.inr (i, w)) y → c y = c (.inr (i, w)) →
            y = .inl (a i) ∨ y = .inl (b i) := by
          intro y hy hcy
          rcases adj_copy i w y hy with h | h | ⟨w', hw, rfl⟩ | ⟨j, rfl, hj, rfl⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hcy.symm (hκ i w w' hw)
          · simp only [c, Sum.elim_inr, hκz] at hcy
            rcases hj with hj | hj
            · exact absurd hcy.symm (hmarkT _ _ hj)
            · exact absurd hcy (hmarkT _ _ hj)
        have hpt : p = t := by
          have hp' := base p (hD.adj hp.1).symm hp.2.1
          have ht' := base t (hD.adj ht.1) ht.2.1.symm
          have hcc : c p = c t := hp.2.1.trans ht.2.1
          rcases hp' with rfl | rfl <;> rcases ht' with rfl | rfl
          · rfl
          · exact absurd hcc (hc₀ i (fun h => hp.2.2.1 (congrArg _ h))
              (fun h => ht.2.2.2 (congrArg _ h)))
          · exact absurd hcc.symm (hc₀ i (fun h => ht.2.2.2 (congrArg _ h))
              (fun h => hp.2.2.1 (congrArg _ h)))
          · rfl
        subst hpt
        exact hD.asymm hp.1 ht.1) hu
      obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.1 h1
      obtain ⟨⟨huy, hcc, hu', hy'⟩, hxu, hxy⟩ := hy
      rcases u with u | u
      swap
      · exact hxu ⟨_, rfl⟩
      rcases y with y | y
      swap
      · exact hxy ⟨_, rfl⟩
      obtain ⟨i, hi⟩ := adj_base u y (hD.adj huy)
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc₀ i (fun h => hu' (congrArg _ h)) (fun h => hy' (congrArg _ h)) hcc
      · exact hc₀ i (fun h => hy' (congrArg _ h)) (fun h => hu' (congrArg _ h)) hcc.symm
    · obtain ⟨c₁, hc₁, hc₁f⟩ := he f
      obtain ⟨col, hcol'⟩ : ∃ col : Fin q, col ≠ mark f := by
        by_cases h : mark f = zero
        · exact ⟨one, fun h' => h01 (h.symm.trans h'.symm)⟩
        · exact ⟨zero, fun h' => h h'.symm⟩
      let c₀ : P → Fin q := fun x => Equiv.swap (c₁ (a f)) col (c₁ x)
      have hc₀ : ∀ i, i ≠ f → c₀ (a i) ≠ c₀ (b i) := fun i hi h =>
        hc₁ i hi ((Equiv.swap _ _).injective h)
      have hc₀a : c₀ (a f) = col := Equiv.swap_apply_left _ _
      have hc₀b : c₀ (b f) = col := by
        simp only [c₀, ← hc₁f, Equiv.swap_apply_left]
      have hDf : Orientation S fun w w' => D (.inr (f, w)) (.inr (f, w')) := by
        intro w w'
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, (hD _ _).2⟩
        · have : H.Adj (.inr (f, w)) (.inr (f, w')) := by
            refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨(f, .inr (.inr (.inr ⟨s(w, w'), h⟩))),
              by simp [φ]⟩, by simpa using h.ne⟩
          exact (hD _ _).1.1 (hHG this)
        · have hG : G.Adj (.inr (f, w)) (.inr (f, w')) := (hD _ _).1.2 h
          rcases adj_copy f w _ hG with h1 | h1 | ⟨x, hx, h1⟩ | ⟨j, -, hj, h1⟩
          · simp at h1
          · simp at h1
          · rw [(Prod.mk.inj (Sum.inr_injective h1)).2]
            exact hx
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr_injective h1)
            rcases hj with hj | hj <;> exact absurd rfl (hTne _ hj).1
      obtain ⟨δ, hδ⟩ := hSdel w₀ _ hDf
      have hsub : q - 1 + 1 = q := by omega
      let col' : Fin (q - 1 + 1) := finCongr hsub.symm col
      let em : Fin s → Fin q := fun w => finCongr hsub (col'.succAbove (δ w))
      have hem : ∀ w, em w ≠ col := by
        intro w h
        apply Fin.succAbove_ne col' (δ w)
        have h' := congrArg (finCongr hsub.symm) h
        simp [em, col'] at h'
      have heminj : ∀ w w', em w = em w' → δ w = δ w' := fun w w' h =>
        Fin.succAbove_right_injective ((finCongr hsub).injective h)
      let τ := Equiv.swap (em z) (mark f)
      have hτcol : τ col = col := Equiv.swap_apply_of_ne_of_ne (hem z).symm hcol'
      have hτem : ∀ w, τ (em w) ≠ col := fun w h =>
        hem w (τ.injective (h.trans hτcol.symm))
      have hτz : τ (em z) = mark f := Equiv.swap_apply_left _ _
      let c : P ⊕ I × Fin s → Fin q := Sum.elim c₀ fun p =>
        if p.1 = f then τ (em p.2) else κ p.1 p.2
      refine ⟨c, fun u hu => ?_⟩
      -- No cycle passes through an intact copy.
      have h1 := transGen_avoid (fun x => ∃ i w, i ≠ f ∧ x = Sum.inr (i, w))
        (fun x hx p t hp ht => by
        obtain ⟨i, w, hi, rfl⟩ := hx
        have hcx : c (.inr (i, w)) = κ i w := by simp [c, hi]
        have base : ∀ y, G.Adj (.inr (i, w)) y → c y = c (.inr (i, w)) →
            y = .inl (a i) ∨ y = .inl (b i) := by
          intro y hy hcy
          rw [hcx] at hcy
          rcases adj_copy i w y hy with h | h | ⟨w', hw, rfl⟩ | ⟨j, rfl, hj, rfl⟩
          · exact Or.inl h
          · exact Or.inr h
          · simp only [c, Sum.elim_inr, ite_eq_right hi] at hcy
            exact absurd hcy.symm (hκ i w w' hw)
          · have hcj : c (.inr (j, z)) = mark j := by
              by_cases hj' : j = f
              · subst hj'
                simp [c, hτz]
              · simp [c, hj', hκz]
            rw [hcj, hκz] at hcy
            rcases hj with hj | hj
            · exact absurd hcy.symm (hmarkT _ _ hj)
            · exact absurd hcy (hmarkT _ _ hj)
        have hpt : p = t := by
          have hp' := base p (hD.adj hp.1).symm hp.2.1
          have ht' := base t (hD.adj ht.1) ht.2.1.symm
          have hcc : c p = c t := hp.2.1.trans ht.2.1
          rcases hp' with rfl | rfl <;> rcases ht' with rfl | rfl
          · rfl
          · exact absurd hcc (hc₀ i hi)
          · exact absurd hcc.symm (hc₀ i hi)
          · rfl
        subst hpt
        exact hD.asymm hp.1 ht.1) hu
      -- Base vertices and the damaged copy are not joined by monochromatic edges.
      have sep : ∀ x w, G.Adj (.inr (f, w)) (.inl x) → c (.inl x) ≠ c (.inr (f, w)) := by
        intro x w h hc
        have hx : c (.inl x) = col := by
          rcases adj_copy f w _ h with h | h | ⟨w', -, h⟩ | ⟨j, -, -, h⟩
          · rw [h]
            exact hc₀a
          · rw [h]
            exact hc₀b
          · simp at h
          · simp at h
        rw [hx] at hc
        simp only [c, Sum.elim_inr, ite_true] at hc
        exact hτem w hc.symm
      -- No cycle passes through a base vertex.
      have h2 := transGen_avoid (fun x => ∃ x₀, x = Sum.inl x₀) (fun x hx p t hp ht => by
        obtain ⟨x₀, rfl⟩ := hx
        have base : ∀ y, G.Adj (.inl x₀) y → c y = c (.inl x₀) →
            (¬ ∃ i w, i ≠ f ∧ y = Sum.inr (i, w)) →
            ∃ y₀, y = .inl y₀ ∧ s(x₀, y₀) = s(a f, b f) := by
          rintro (y | ⟨i, w⟩) hy hcy hint
          · obtain ⟨i, hi⟩ := adj_base _ _ hy
            refine ⟨y, rfl, ?_⟩
            have hif : i = f := by
              by_contra hif
              rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hc₀ i hif hcy.symm
              · exact hc₀ i hif hcy
            rwa [hif] at hi
          · by_cases hif : i = f
            · subst hif
              exact absurd hcy.symm (sep x₀ w hy.symm)
            · exact absurd ⟨i, w, hif, rfl⟩ hint
        obtain ⟨y, rfl, hy⟩ := base p (hD.adj hp.1.1).symm hp.1.2.1 hp.2.1
        obtain ⟨y', rfl, hy'⟩ := base t (hD.adj ht.1.1) ht.1.2.1.symm ht.2.2
        have : y = y' := Sym2.congr_right.1 (hy.trans hy'.symm)
        subst this
        exact hD.asymm hp.1.1 ht.1.1) h1
      -- What remains lies in the damaged copy.
      obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.1 h2
      have inside : ∀ x : P ⊕ I × Fin s, (¬ ∃ i w, i ≠ f ∧ x = Sum.inr (i, w)) →
          (¬ ∃ x₀, x = Sum.inl x₀) → ∃ w, x = .inr (f, w) := by
        rintro (x | ⟨i, w⟩) hx hx'
        · exact absurd ⟨x, rfl⟩ hx'
        · by_cases hi : i = f
          · exact ⟨w, by rw [hi]⟩
          · exact absurd ⟨i, w, hi, rfl⟩ hx
      let g : P ⊕ I × Fin s → Fin s := Sum.elim (fun _ => z) Prod.snd
      refine hδ (g u) (Relation.TransGen.lift g ?_ u u h2)
      rintro x y ⟨⟨⟨hxy, hcc, hx0, hy0⟩, hxi, hyi⟩, hxb, hyb⟩
      obtain ⟨wx, rfl⟩ := inside x hxi hxb
      obtain ⟨wy, rfl⟩ := inside y hyi hyb
      simp only [c, Sum.elim_inr, ite_true] at hcc
      exact ⟨hxy, heminj _ _ (τ.injective hcc), fun h => hx0 (by simp [g] at h; rw [h]),
        fun h => hy0 (by simp [g] at h; rw [h])⟩
  -- The lower bound, already in `H`.
  have hlow : ¬ Bound H q := by
    intro hH
    obtain ⟨E, hE⟩ : ∃ E, Orientation S E ∧ ¬ Dicolorable E (q - 1) := by
      by_contra hcon
      exact hS fun E hE => by
        by_contra h
        exact hcon ⟨E, hE, h⟩
    obtain ⟨hE, hEcol⟩ := hE
    let P0 : P ⊕ I × Fin s → P ⊕ I × Fin s → Prop := fun x y =>
      (∃ i, x = .inl (a i) ∧ y = .inl (b i)) ∨ (∃ i w, x = .inl (b i) ∧ y = .inr (i, w)) ∨
      (∃ i w, x = .inr (i, w) ∧ y = .inl (a i)) ∨
      (∃ i w w', x = .inr (i, w) ∧ y = .inr (i, w') ∧ E w w')
    have hP0 : ∀ x y, P0 x y → H.Adj x y := by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, w, rfl, rfl⟩ | ⟨i, w, rfl, rfl⟩ | ⟨i, w, w', rfl, rfl, h⟩)
      · exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨(i, .inl ()), rfl⟩, by simpa using hab i⟩
      · exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨(i, .inr (.inr (.inl w))), rfl⟩, by simp⟩
      · exact (SimpleGraph.fromEdgeSet_adj _).2
          ⟨⟨(i, .inr (.inl w)), Sym2.eq_swap⟩, by simp⟩
      · have h' := hE.adj h
        exact (SimpleGraph.fromEdgeSet_adj _).2
          ⟨⟨(i, .inr (.inr (.inr ⟨s(w, w'), h'⟩))), by simp [φ]⟩, by simpa using h'.ne⟩
    have hP0' : ∀ x y, P0 x y → ¬ P0 y x := by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, w, rfl, rfl⟩ | ⟨i, w, rfl, rfl⟩ | ⟨i, w, w', rfl, rfl, h⟩)
        (⟨j, h1, h2⟩ | ⟨j, u, h1, h2⟩ | ⟨j, u, h1, h2⟩ | ⟨j, u, u', h1, h2, h3⟩)
      all_goals simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
      · have : i = j := hinj (Sym2.eq_iff.2 (Or.inr ⟨h2, h1⟩))
        subst this
        exact hab i h2
      · obtain ⟨rfl, -⟩ := h1
        exact hab i h2.symm
      · obtain ⟨rfl, -⟩ := h2
        exact hab i h1
      · obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨-, rfl⟩ := h2
        exact hE.asymm h h3
    obtain ⟨D, hD, hext⟩ := exists_orientation_extending H P0 hP0 hP0'
    obtain ⟨c, hc⟩ := hH D hD
    obtain ⟨i, hi⟩ := hcol fun x => c (.inl x)
    -- The colour of the ends of edge `i` does not occur in its copy.
    have hne : ∀ w, c (.inr (i, w)) ≠ c (.inl (a i)) := by
      intro w h
      have s1 : D (.inl (a i)) (.inl (b i)) ∧ c (.inl (a i)) = c (.inl (b i)) :=
        ⟨hext _ _ (Or.inl ⟨i, rfl, rfl⟩), hi⟩
      have s2 : D (.inl (b i)) (.inr (i, w)) ∧ c (.inl (b i)) = c (.inr (i, w)) :=
        ⟨hext _ _ (Or.inr (Or.inl ⟨i, w, rfl, rfl⟩)), hi.symm.trans h.symm⟩
      have s3 : D (.inr (i, w)) (.inl (a i)) ∧ c (.inr (i, w)) = c (.inl (a i)) :=
        ⟨hext _ _ (Or.inr (Or.inr (Or.inl ⟨i, w, rfl, rfl⟩))), h⟩
      exact hc (.inl (a i)) (.head s1 (.head s2 (.single s3)))
    have hsub : q - 1 + 1 = q := by omega
    let col' : Fin (q - 1 + 1) := finCongr hsub.symm (c (.inl (a i)))
    have hex : ∀ w, ∃ d : Fin (q - 1), col'.succAbove d = finCongr hsub.symm (c (.inr (i, w))) :=
      fun w => Fin.exists_succAbove_eq fun h => hne w ((finCongr hsub.symm).injective h)
    choose δ hδ using hex
    refine hEcol ⟨δ, fun w hw => hc (.inr (i, w))
      (Relation.TransGen.lift (fun w => Sum.inr (i, w)) ?_ w w hw)⟩
    intro x y hxy
    refine ⟨hext _ _ (Or.inr (Or.inr (Or.inr ⟨i, x, y, rfl, rfl, hxy.1⟩))), ?_⟩
    refine (finCongr hsub.symm).injective ?_
    rw [← hδ x, ← hδ y, hxy.2]
  have hup : Bound G (q + 1) := by
    intro D hD
    rcases isEmpty_or_nonempty (P ⊕ I × Fin s) with h | ⟨⟨v⟩⟩
    · exact ⟨isEmptyElim, isEmptyElim⟩
    obtain ⟨c, hc⟩ := hdel v D hD
    let c' : P ⊕ I × Fin s → Fin (q + 1) := fun x => if x = v then Fin.last q else (c x).castSucc
    refine ⟨c', fun u hu => ?_⟩
    have h1 := transGen_avoid (fun x => x = v) (fun x hx p t hp _ => by
      subst hx
      have hpx : p ≠ x := (hD.adj hp.1).ne
      have h := hp.2
      simp only [c', ite_eq_right hpx, ite_true] at h
      exact (Fin.castSucc_lt_last _).ne h) hu
    refine hc u (Relation.TransGen.mono ?_ u u h1)
    rintro x y ⟨⟨hxy, hcc⟩, hx, hy⟩
    simp only [c', ite_eq_right hx, ite_eq_right hy] at hcc
    exact ⟨hxy, Fin.castSucc_injective _ hcc, hx, hy⟩
  refine ⟨G, H, hHG, hdel, hasDichromaticNumber_succ hup fun h => hlow (h.anti hHG),
    hasDichromaticNumber_succ (hup.anti hHG) hlow, ?_, ?_⟩
  · rw [hHedge, hrange]
  · have hdisj : Disjoint (Set.range φ) (ψ '' T) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨t, ht, h⟩
      exact hφψ p t ht h.symm
    rw [hGedge, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hrange,
      hψ.ncard_image, Set.ncard_coe_finset]

end Construction

/-! ## The base graph: a clique joined to an odd cycle -/

/-- Edge indices of the join of a clique on `m` vertices and a cycle on `n` vertices. -/
abbrev BaseEdge (m n : ℕ) := {p : Fin m × Fin m // p.1 < p.2} ⊕ (Fin m × Fin n) ⊕ Fin n

def baseA (m n : ℕ) : BaseEdge m n → Fin m ⊕ Fin n :=
  Sum.elim (fun p => .inl p.1.1) (Sum.elim (fun p => .inl p.1) fun y => .inr y)

def baseB (m n : ℕ) [NeZero n] : BaseEdge m n → Fin m ⊕ Fin n :=
  Sum.elim (fun p => .inl p.1.2) (Sum.elim (fun p => .inr p.2) fun y => .inr (y + 1))

section Base

variable {m n : ℕ}

lemma val_add_one_eq [NeZero n] (hn : 1 < n) (y : Fin n) :
    (y + 1).val = if y.val + 1 = n then 0 else y.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt hn]
  rw [Fin.val_add_eq_ite, h1]
  have := y.isLt
  split_ifs <;> omega

lemma base_ne [NeZero n] (hn : 1 < n) (i : BaseEdge m n) : baseA m n i ≠ baseB m n i := by
  rcases i with ⟨p, hp⟩ | p | y
  · simpa [baseA, baseB] using hp.ne
  · simp [baseA, baseB]
  · simp only [baseA, baseB, Sum.elim_inr, ne_eq, Sum.inr.injEq]
    intro h
    have := congrArg Fin.val h
    rw [val_add_one_eq hn] at this
    split_ifs at this <;> omega

lemma base_inj [NeZero n] (hn : 2 < n) :
    Function.Injective fun i : BaseEdge m n => s(baseA m n i, baseB m n i) := by
  rintro (⟨⟨x1, x2⟩, hx⟩ | ⟨x, y⟩ | y) (⟨⟨u1, u2⟩, hu⟩ | ⟨u, v⟩ | v) h <;>
    simp only [baseA, baseB, Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, and_false, false_and, or_false] at h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hx hu.asymm
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rcases h with ⟨rfl, -⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      have h3 := congrArg Fin.val h1
      have h4 := congrArg Fin.val h2
      rw [val_add_one_eq (by omega)] at h3 h4
      have := y.isLt
      have := v.isLt
      split_ifs at h3 h4 <;> omega

/-- The join of a clique on `q - 2` vertices and an odd cycle has no `q`-colouring. -/
lemma base_not_colorable (t : ℕ) (ht : 1 ≤ t)
    (c : Fin m ⊕ Fin (2 * t + 1) → Fin (m + 2)) :
    ∃ i, c (baseA m (2 * t + 1) i) = c (baseB m (2 * t + 1) i) := by
  by_contra hcon
  push Not at hcon
  have hn : 1 < 2 * t + 1 := by omega
  have hclique : Function.Injective fun x : Fin m => c (.inl x) := by
    intro x y h
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd h (hcon (.inl ⟨(x, y), hxy⟩))
    · exact hxy
    · exact absurd h.symm (hcon (.inl ⟨(y, x), hxy⟩))
  set A : Finset (Fin (m + 2)) := univ \ univ.image fun x : Fin m => c (.inl x) with hA
  have hAc : A.card = 2 := by
    rw [hA, Finset.card_univ_sdiff, Finset.card_image_of_injective _ hclique]
    simp
  have hmem : ∀ y, c (.inr y) ∈ A := by
    intro y
    simp only [hA, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
    exact fun x h => hcon (.inr (.inl (x, y))) h
  obtain ⟨α, β, -, hαβ⟩ := Finset.card_eq_two.1 hAc
  have hmem' : ∀ y, c (.inr y) = α ∨ c (.inr y) = β := fun y => by
    simpa [hαβ] using hmem y
  have hcyc : ∀ y : Fin (2 * t + 1), c (.inr y) ≠ c (.inr (y + 1)) := fun y =>
    hcon (.inr (.inr y))
  have hstep : ∀ j (hj : j ≤ t), c (.inr ⟨2 * j, by omega⟩) = c (.inr 0) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      have e1 : (⟨2 * j, by omega⟩ : Fin (2 * t + 1)) + 1 = ⟨2 * j + 1, by omega⟩ := by
        refine Fin.ext ?_
        rw [val_add_one_eq hn]
        exact ite_eq_right (by simp; omega)
      have e2 : (⟨2 * j + 1, by omega⟩ : Fin (2 * t + 1)) + 1 = ⟨2 * (j + 1), by omega⟩ := by
        refine Fin.ext ?_
        rw [val_add_one_eq hn]
        exact ite_eq_right (by simp; omega)
      have h1 := hcyc ⟨2 * j, by omega⟩
      have h2 := hcyc ⟨2 * j + 1, by omega⟩
      rw [e1] at h1
      rw [e2] at h2
      rcases hmem' ⟨2 * j, by omega⟩ with a | a <;>
        rcases hmem' ⟨2 * j + 1, by omega⟩ with b | b <;>
        rcases hmem' ⟨2 * (j + 1), by omega⟩ with d | d <;>
        simp_all
  have h1 := hcyc ⟨2 * t, by omega⟩
  have e : (⟨2 * t, by omega⟩ : Fin (2 * t + 1)) + 1 = 0 := by
    refine Fin.ext ?_
    rw [val_add_one_eq hn]
    exact ite_eq_left rfl
  rw [e, hstep t le_rfl] at h1
  exact h1 rfl

/-- The colour number `m + p % 2`, one of the two colours reserved for the cycle. -/
def cyc (m p : ℕ) : Fin (m + 2) := ⟨m + p % 2, by omega⟩

/-- The colour of clique vertex `x`. -/
def clq (x : Fin m) : Fin (m + 2) := ⟨x.val, by omega⟩

lemma clq_inj {x y : Fin m} : clq x = clq y ↔ x = y := by
  simp [clq, Fin.ext_iff]

lemma clq_ne_cyc (x : Fin m) (p : ℕ) : clq x ≠ cyc m p := by
  simp only [clq, cyc, ne_eq, Fin.mk.injEq]
  omega

lemma cyc_ne_succ (p : ℕ) : cyc m p ≠ cyc m (p + 1) := by
  simp only [cyc, ne_eq, Fin.mk.injEq]
  omega

/-- The distance from `z` to `y` along the cycle increases by one at each step short of `z`. -/
lemma val_sub_succ [NeZero n] (hn : 1 < n) (y z : Fin n) (h : y + 1 ≠ z) :
    (y + 1 - z).val = (y - z).val + 1 := by
  have e : y + 1 - z = (y - z) + 1 := by abel
  rw [e, val_add_one_eq hn, ite_eq_right]
  intro hc
  apply h
  have h1 : (y - z) + 1 = 0 := by
    refine Fin.ext ?_
    rw [val_add_one_eq hn, ite_eq_left hc]
    rfl
  rw [← e, sub_eq_zero] at h1
  exact h1

/-- After deleting a vertex the base graph has a `(m + 2)`-colouring. -/
lemma base_vertex [NeZero n] (hn : 1 < n) (v : Fin m ⊕ Fin n) :
    ∃ c : Fin m ⊕ Fin n → Fin (m + 2), ∀ i, baseA m n i ≠ v → baseB m n i ≠ v →
      c (baseA m n i) ≠ c (baseB m n i) := by
  rcases v with x₀ | z
  · refine ⟨Sum.elim clq fun y => if y.val = 0 then clq x₀ else cyc m y.val, ?_⟩
    rintro (⟨⟨x1, x2⟩, hx⟩ | ⟨x, y⟩ | y) ha hb
    · simpa [baseA, baseB, clq_inj] using hx.ne
    · have hx : x ≠ x₀ := fun h => ha (by simp [baseA, h])
      simp only [baseA, baseB, Sum.elim_inl, Sum.elim_inr]
      split_ifs
      · simpa [clq_inj] using hx
      · exact clq_ne_cyc _ _
    · simp only [baseA, baseB, Sum.elim_inr, val_add_one_eq hn]
      have := y.isLt
      by_cases h0 : y.val = 0
      · have h1 : y.val + 1 ≠ n := by omega
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right (by omega)]
        exact clq_ne_cyc _ _
      · rw [ite_eq_right h0]
        by_cases h1 : y.val + 1 = n
        · rw [ite_eq_left h1, ite_eq_left rfl]
          exact (clq_ne_cyc _ _).symm
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
          exact cyc_ne_succ _
  · refine ⟨Sum.elim clq fun y => cyc m (y - z).val, ?_⟩
    rintro (⟨⟨x1, x2⟩, hx⟩ | ⟨x, y⟩ | y) ha hb
    · simpa [baseA, baseB, clq_inj] using hx.ne
    · simpa [baseA, baseB] using clq_ne_cyc _ _
    · have h : y + 1 ≠ z := fun h => hb (by simp [baseB, h])
      simp only [baseA, baseB, Sum.elim_inr, val_sub_succ hn y z h]
      exact cyc_ne_succ _

/-- After deleting an edge the base graph has a `(m + 2)`-colouring, and the ends of the
deleted edge get the same colour. -/
lemma base_edge (t : ℕ) (ht : 1 ≤ t) (f : BaseEdge m (2 * t + 1)) :
    ∃ c : Fin m ⊕ Fin (2 * t + 1) → Fin (m + 2),
      (∀ i, i ≠ f → c (baseA m (2 * t + 1) i) ≠ c (baseB m (2 * t + 1) i)) ∧
      c (baseA m (2 * t + 1) f) = c (baseB m (2 * t + 1) f) := by
  have hn : 1 < 2 * t + 1 := by omega
  rcases f with ⟨⟨u1, u2⟩, hu⟩ | ⟨x₀, z⟩ | z
  · have hu' : u1 < u2 := hu
    refine ⟨Sum.elim (fun x => if x = u2 then clq u1 else clq x)
      fun y => if y.val = 0 then clq u2 else cyc m y.val, ?_, ?_⟩
    swap
    · simp [baseA, baseB, hu'.ne]
    rintro (⟨⟨x1, x2⟩, hx⟩ | ⟨x, y⟩ | y) hi
    · have hx' : x1 < x2 := hx
      simp only [baseA, baseB, Sum.elim_inl]
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hx'.ne
      · rw [ne_eq, clq_inj]
        rintro rfl
        subst h1
        exact absurd hu' hx'.asymm
      · rw [ne_eq, clq_inj]
        rintro rfl
        subst h2
        exact hi rfl
      · simpa [clq_inj] using hx'.ne
    · simp only [baseA, baseB, Sum.elim_inl, Sum.elim_inr]
      split_ifs with h1 h2 h2
      · simpa [clq_inj] using hu'.ne
      · exact clq_ne_cyc _ _
      · simpa [clq_inj] using h1
      · exact clq_ne_cyc _ _
    · simp only [baseA, baseB, Sum.elim_inr, val_add_one_eq hn]
      have := y.isLt
      by_cases h0 : y.val = 0
      · rw [ite_eq_left h0, ite_eq_right (show y.val + 1 ≠ 2 * t + 1 by omega),
          ite_eq_right (by omega)]
        exact clq_ne_cyc _ _
      · rw [ite_eq_right h0]
        by_cases h1 : y.val + 1 = 2 * t + 1
        · rw [ite_eq_left h1, ite_eq_left rfl]
          exact (clq_ne_cyc _ _).symm
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
          exact cyc_ne_succ _
  · refine ⟨Sum.elim clq fun y => if y = z then clq x₀ else cyc m (y - z).val, ?_, ?_⟩
    swap
    · simp [baseA, baseB]
    rintro (⟨⟨x1, x2⟩, hx⟩ | ⟨x, y⟩ | y) hi
    · simpa [baseA, baseB, clq_inj] using hx.ne
    · simp only [baseA, baseB, Sum.elim_inl, Sum.elim_inr]
      split_ifs with h
      · rw [ne_eq, clq_inj]
        rintro rfl
        subst h
        exact hi rfl
      · exact clq_ne_cyc _ _
    · have hne : y + 1 ≠ y := by
        intro h
        exact base_ne (m := m) hn (.inr (.inr y)) (by simp [baseA, baseB, h])
      simp only [baseA, baseB, Sum.elim_inr]
      split_ifs with h1 h2 h2
      · exact absurd (h2.trans h1.symm) hne
      · exact clq_ne_cyc _ _
      · exact (clq_ne_cyc _ _).symm
      · rw [val_sub_succ hn y z h2]
        exact cyc_ne_succ _
  · refine ⟨Sum.elim clq fun y => cyc m (y - (z + 1)).val, ?_, ?_⟩
    swap
    · have h1 : z - (z + 1) = ⟨2 * t, by omega⟩ := by
        rw [sub_eq_iff_eq_add]
        have h2 : (⟨2 * t, by omega⟩ : Fin (2 * t + 1)) + 1 = 0 := by
          refine Fin.ext ?_
          rw [val_add_one_eq hn]
          exact ite_eq_left rfl
        rw [add_comm z 1, ← add_assoc, h2, zero_add]
      simp only [baseA, baseB, Sum.elim_inr, sub_self, h1]
      simp [cyc]
    rintro (⟨⟨x1, x2⟩, hx⟩ | ⟨x, y⟩ | y) hi
    · simpa [baseA, baseB, clq_inj] using hx.ne
    · simpa [baseA, baseB] using clq_ne_cyc _ _
    · have h : y + 1 ≠ z + 1 := fun h => hi (by rw [add_right_cancel h])
      simp only [baseA, baseB, Sum.elim_inr, val_sub_succ hn y _ h]
      exact cyc_ne_succ _

end Base

/-! ## Every large edge count -/

/-- For every fixed `k ≥ 3`, every large `e` has a vertex-critical `e`-edge graph of dichromatic
number `k` keeping its value on a subgraph with `O(√e)` edges. -/
theorem exists_sharp_deletion (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
      ∃ r ∈ deletionCounts e k, (e : ℝ) - (r : ℝ) ≤ C * Real.sqrt (e : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 + 1 := ⟨k - 3, by omega⟩
  obtain ⟨s, S, σ, hs, hσ, hS, hSdel⟩ := exists_gadget (m + 2) (by omega)
  set M := 1 + 2 * s + S.edgeSet.ncard with hM
  set c₀ := Fintype.card {p : Fin m × Fin m // p.1 < p.2} with hc₀
  set K := M * (c₀ + 3 * (m + 1)) with hK
  have hKpos : 0 < K := Nat.mul_pos (by omega) (by omega)
  refine ⟨2 * (K : ℝ), by positivity, 4 * K * K, fun e he => ?_⟩
  set w := Nat.sqrt e with hw
  set t := w + 1 with ht
  have hwK : 2 * K ≤ w := by
    rw [hw, Nat.le_sqrt]
    calc 2 * K * (2 * K) = 4 * K * K := by ring
      _ ≤ e := he
  have ht1 : 1 ≤ t := by omega
  let f : Fin t → BaseEdge m (2 * t + 1) := fun i => .inr (.inr ⟨i.val, by omega⟩)
  let g : Fin t → BaseEdge m (2 * t + 1) := fun i => .inr (.inr ⟨t + i.val, by omega⟩)
  have hf : Function.Injective f := fun i j h => by
    simpa [f, Fin.ext_iff] using h
  have hg : Function.Injective g := fun i j h => by
    simpa [g, Fin.ext_iff] using h
  have hLR : Disjoint (univ.image f) (univ.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hx'
    simp [f, g, Fin.ext_iff] at h
    omega
  have hI : Fintype.card (BaseEdge m (2 * t + 1)) = c₀ + (m + 1) * (2 * t + 1) := by
    simp only [BaseEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← hc₀]
    ring
  set h := Fintype.card (BaseEdge m (2 * t + 1)) * M with hh
  have hhK : h ≤ K * t := by
    rw [hh, hK, hI, mul_assoc, mul_comm M]
    refine Nat.mul_le_mul_right _ ?_
    have h1 : c₀ ≤ c₀ * t := Nat.le_mul_of_pos_right _ ht1
    nlinarith [Nat.mul_le_mul_left (m + 1) (show 2 * t + 1 ≤ 3 * t by omega)]
  have hhw : h ≤ 2 * K * w := by
    have h1 : t ≤ 2 * w := by omega
    calc h ≤ K * t := hhK
      _ ≤ K * (2 * w) := Nat.mul_le_mul_left _ h1
      _ = 2 * K * w := by ring
  have hhe : h ≤ e :=
    hhw.trans ((Nat.mul_le_mul_right _ hwK).trans (Nat.sqrt_le e))
  have het : e - h ≤ (univ.image f ×ˢ univ.image g).card := by
    rw [Finset.card_product, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    have h1 : e < t * t := Nat.lt_succ_sqrt e
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq het
  obtain ⟨G, H, hHG, hdel, hG, hH, hHc, hGc⟩ :=
    exists_host (q := m + 2) (by omega) (baseA m (2 * t + 1)) (baseB m (2 * t + 1))
      (base_ne (by omega)) (base_inj (by omega)) (base_not_colorable t ht1)
      (base_vertex (by omega)) (base_edge t ht1) S σ hs hσ hS hSdel _ _ hLR T hT
  rw [← hM, ← hh] at hHc hGc
  -- Move the graphs to `Fin n`.
  let eq := Fintype.equivFin ((Fin m ⊕ Fin (2 * t + 1)) ⊕ BaseEdge m (2 * t + 1) × Fin s)
  have htr : ∀ (F : SimpleGraph ((Fin m ⊕ Fin (2 * t + 1)) ⊕ BaseEdge m (2 * t + 1) × Fin s)),
      (F.comap eq.symm).edgeSet.ncard = F.edgeSet.ncard ∧
      (HasDichromaticNumber F (m + 2 + 1) →
        HasDichromaticNumber (F.comap eq.symm) (m + 2 + 1)) := by
    intro F
    have hfwd : ∀ r, Bound F r → Bound (F.comap eq.symm) r := fun r hr =>
      hr.of_hom eq.symm eq.symm.injective fun _ _ hab => hab
    have hbwd : ∀ r, Bound (F.comap eq.symm) r → Bound F r := fun r hr =>
      hr.of_hom eq eq.injective fun a b hab => by simpa using hab
    refine ⟨?_, fun hF => ⟨hfwd _ hF.1, fun r hr => hF.2 (hbwd _ hr)⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (SimpleGraph.Iso.comap eq.symm F).mapEdgeSet
  have hcrit : VertexCritical (G.comap eq.symm) (m + 2 + 1) := by
    refine vertexCritical_of_delBound (by omega) ((htr G).2 hG) fun v => ?_
    have hb := (delBound_iff (by omega)).1 (hdel (eq.symm v))
    refine (delBound_iff (by omega)).2 (hb.of_hom
      (fun x => ⟨eq.symm x.1, fun hx => x.2 (eq.symm.injective hx)⟩)
      (fun x y hxy => ?_) fun _ _ hab => hab)
    exact Subtype.ext (eq.symm.injective (congrArg Subtype.val hxy))
  refine ⟨e - h, ⟨_, G.comap eq.symm, H.comap eq.symm, ?_, hcrit,
    fun _ _ h => hHG h, (htr H).2 hH, ?_⟩, ?_⟩
  · rw [(htr G).1, hGc, hTc]
    omega
  · rw [(htr H).1, hHc]
    omega
  · have h1 : (e : ℝ) - ((e - h : ℕ) : ℝ) = (h : ℝ) := by
      rw [Nat.cast_sub hhe]
      ring
    rw [h1]
    have h2 : (w : ℝ) ≤ Real.sqrt e := Real.nat_sqrt_le_real_sqrt
    calc (h : ℝ) ≤ 2 * (K : ℝ) * (w : ℝ) := by exact_mod_cast hhw
      _ ≤ 2 * (K : ℝ) * Real.sqrt e := by gcongr

/-! ## The main theorem -/

/-- **Erdős's fixed-parameter edge deletion question.** At least `(k - 1) √(2e)` edges always
remain; for fixed `k ≥ 3` and large `e` the greatest number `f` of deletable edges satisfies
`e - f = O(√e)`; for `k = 2` it is zero; and the only graph vertex-critical at `1` has one
vertex. -/
theorem extremal_deletion :
    (∀ (k e r : ℕ), 2 ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) ≤ (e : ℝ) - (r : ℝ)) ∧
    (∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℕ,
      ∀ e : ℕ, e₀ ≤ e → ∃ f : ℕ, IsGreatest (deletionCounts e k) f ∧
        (e : ℝ) - (f : ℝ) ≤ C * Real.sqrt (e : ℝ)) ∧
    (∀ e : ℕ, 3 ≤ e → IsGreatest (deletionCounts e 2) 0) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), VertexCritical G 1 ↔ n = 1) := by
  refine ⟨retained_edges_lower, fun k hk => ?_, deletion_two, vertexCritical_one_iff⟩
  obtain ⟨C, hC, e₀, h⟩ := exists_sharp_deletion k hk
  refine ⟨C, hC, e₀, fun e he => ?_⟩
  obtain ⟨r, hr, hle⟩ := h e he
  have hbdd : BddAbove (deletionCounts e k) := by
    refine ⟨e, fun x hx => ?_⟩
    obtain ⟨n, G, J, -, -, -, -, hx⟩ := hx
    omega
  have hmax : IsGreatest (deletionCounts e k) (sSup (deletionCounts e k)) :=
    ⟨Nat.sSup_mem ⟨r, hr⟩ hbdd, fun x hx => le_csSup hbdd hx⟩
  refine ⟨_, hmax, ?_⟩
  have h1 : (r : ℝ) ≤ (sSup (deletionCounts e k) : ℕ) := by exact_mod_cast hmax.2 hr
  linarith

end ErdosVertexCriticalOrientations
