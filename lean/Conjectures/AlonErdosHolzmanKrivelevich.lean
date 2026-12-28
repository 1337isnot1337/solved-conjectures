import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Clique saturation under a maximum degree bound

This file formalizes `results/alon-erdos-holzman-krivelevich/saturation.md` and
`uniform.md`.

A graph is `K_k`-saturated when it is maximal among `K_k`-free graphs on its vertex set
(`IsKSaturated`, `isKSaturated_iff`).

Conjecture 1 of Alon, Erdős, Holzman and Krivelevich (`coreParam_eq`, `isLeast_coreValues`):
for every `k ≥ 4` and `2/3 ≤ c < 1` the core parameter `K_k(c)` equals `2(k-2)`.
The same value is obtained with cores instead of pre-cores (`coreValuesCore_eq`).
For fixed `k ≥ 4` and `2/3 < c < 1` the least number of edges of a `K_k`-saturated graph on
`n` vertices with maximum degree at most `⌊cn⌋` is `2(k-2)n + O_{k,c}(1)`
(`satNumber_asymptotic`).

When `k` varies (`minMaxDegree_bounds`, `satNumber_bounds`), for `3 ≤ k ≤ n`:
`√((k-2)n/3) ≤ M_k(n) ≤ 201√((k-2)n)`, and for integers `200√((k-2)n) ≤ D ≤ n-1`,
`(k-2)n²/(6D) ≤ F_k(n,D) ≤ 30000(k-2)n²/D`.

Supporting results of the note stated separately: Hajnal's clique inequality
(`hajnal_inequality`), completion of pre-cores to cores (`IsPreCore.exists_core`), the
fractional matching form of feasibility (`exists_weighting_iff_fractional_matching`), the
explicit sparse saturated graphs (`exists_sparse_saturated`) and the lower bound with bounded
error for every `c < 1` (`edges_lower_bound`).
-/

namespace AlonErdosHolzmanKrivelevich

open Finset SimpleGraph

open scoped Classical

/-! ## Saturated graphs -/

section Saturated

variable {V W : Type*}

/-- `G` is `K_k`-saturated: maximal among the `K_k`-free graphs on its vertices. -/
def IsKSaturated (k : ℕ) (G : SimpleGraph V) : Prop :=
  Maximal (fun H : SimpleGraph V => H.CliqueFree k) G

/-- The usual form: `K_k`-free, and adding any missing edge creates a `k`-clique. -/
theorem isKSaturated_iff {k : ℕ} {G : SimpleGraph V} :
    IsKSaturated k G ↔ G.CliqueFree k ∧
      ∀ u v, u ≠ v → ¬G.Adj u v → ¬(G ⊔ edge u v).CliqueFree k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u v huv hn hfree => hn ?_⟩
    exact h2 hfree le_sup_left (Or.inr ((edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun H hH hle u v huv => ?_⟩
    by_contra hn
    refine h2 u v huv.ne hn (hH.anti (sup_le hle ?_))
    intro a b hab
    rw [edge_adj] at hab
    rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [huv, huv.symm]

/-- A clique of `G ⊔ edge u v` which is not a clique of `G` gives, after removing `u` and `v`,
a clique of `G` joined to both. -/
lemma clique_of_sup_edge [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : u ≠ v) {t : ℕ} {T : Finset V}
    (hT : (G ⊔ edge u v).IsNClique (t + 2) T) (hn : ¬G.IsNClique (t + 2) T) :
    u ∈ T ∧ v ∈ T ∧ G.IsNClique t ((T.erase u).erase v) ∧
      ∀ s ∈ (T.erase u).erase v, G.Adj u s ∧ G.Adj v s := by
  have hadj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬(a = u ∧ b = v ∨ a = v ∧ b = u) → G.Adj a b := by
    intro a ha b hb hab hne
    rcases hT.isClique ha hb hab with h | h
    · exact h
    · rw [edge_adj] at h
      exact absurd h.1 hne
  have key : u ∈ T ∧ v ∈ T := by
    by_contra h
    refine hn ⟨fun a ha b hb hab => hadj a ha b hb hab ?_, hT.card_eq⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h ⟨ha, hb⟩, h ⟨hb, ha⟩]
  obtain ⟨hu, hv⟩ := key
  have hv' : v ∈ T.erase u := mem_erase.2 ⟨huv.symm, hv⟩
  refine ⟨hu, hv, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ha hb
    refine hadj a ha.1.1 b hb.1.1 hab ?_
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    exacts [ha.1.2 h, ha.2 h]
  · rw [card_erase_of_mem hv', card_erase_of_mem hu, hT.card_eq]
    omega
  · intro s hs
    simp only [mem_erase] at hs
    obtain ⟨hsv, hsu, hsT⟩ := hs
    exact ⟨hadj u hu s hsT (Ne.symm hsu) (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [hsv h, huv h]),
      hadj v hv s hsT (Ne.symm hsv) (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [huv h.symm, hsu h])⟩

/-- In a saturated graph two nonadjacent vertices have a `(k-2)`-clique among their common
neighbors. -/
lemma IsKSaturated.common_clique {L : ℕ} {G : SimpleGraph V} (hG : IsKSaturated (L + 2) G)
    {u v : V} (huv : u ≠ v) (hn : ¬G.Adj u v) :
    ∃ S, G.IsNClique L S ∧ ∀ s ∈ S, G.Adj u s ∧ G.Adj v s := by
  have h := (isKSaturated_iff.1 hG).2 u v huv hn
  simp only [CliqueFree, not_forall, not_not] at h
  obtain ⟨T, hT⟩ := h
  obtain ⟨-, -, h1, h2⟩ := clique_of_sup_edge huv hT (hG.1 T)
  exact ⟨_, h1, h2⟩

/-- Two vertices joined to a common `(k-2)`-clique of a subgraph are never adjacent in a
`K_k`-free supergraph. -/
lemma not_adj_of_common_clique {L : ℕ} {B G : SimpleGraph V} (hle : B ≤ G)
    (hG : G.CliqueFree (L + 2)) {u v : V} {S : Finset V} (hS : B.IsNClique L S)
    (hu : ∀ s ∈ S, B.Adj u s) (hv : ∀ s ∈ S, B.Adj v s) : ¬G.Adj u v := by
  intro h
  have h1 : G.IsNClique (L + 1) (insert v S) := (hS.mono hle).insert fun s hs => hle (hv s hs)
  refine hG _ (h1.insert (a := u) fun s hs => ?_)
  rcases mem_insert.1 hs with rfl | hs
  exacts [h, hle (hu s hs)]

lemma degree_eq_card [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = (univ.filter (G.Adj v)).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

/-- Saturation, degrees and the number of edges are preserved by renaming the vertices. -/
lemma exists_fin_copy [Fintype V] {n k d e : ℕ} (hn : Fintype.card V = n) (G : SimpleGraph V)
    (hG : IsKSaturated k G) (hd : ∀ v, G.degree v ≤ d) (he : G.edgeFinset.card ≤ e) :
    ∃ G' : SimpleGraph (Fin n), IsKSaturated k G' ∧ (∀ v, G'.degree v ≤ d) ∧
      G'.edgeFinset.card ≤ e := by
  let f : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  let φ : G.comap f ≃g G := Iso.comap f G
  refine ⟨G.comap f, ?_, fun v => ?_, ?_⟩
  · refine ⟨hG.1.comap φ.toEmbedding.isContained, fun H hH hle => ?_⟩
    have hH' : (H.comap f.symm).CliqueFree k :=
      hH.comap (Iso.comap f.symm H).toEmbedding.isContained
    have h1 : G ≤ H.comap f.symm := by
      intro a b hab
      exact hle (show G.Adj (f (f.symm a)) (f (f.symm b)) by simpa using hab)
    have h2 := hG.2 hH' h1
    intro a b hab
    have : (H.comap f.symm).Adj (f a) (f b) := by simpa using hab
    exact h2 this
  · exact le_of_eq_of_le (by convert (φ.degree_eq v).symm) (hd (φ v))
  · exact le_of_eq_of_le (by convert φ.card_edgeFinset_eq) he

end Saturated

/-! ## Cores, weights and the parameter `K_k(c)` -/

section Core

variable {V : Type*} [DecidableEq V]

/-- Conditions (1)–(4) of the authors: a `k`-pre-core. -/
structure IsPreCore (k : ℕ) (G : SimpleGraph V) (ℋ : Finset (Finset V)) : Prop where
  free : G.CliqueFree k
  member_free : ∀ H ∈ ℋ, G.CliqueFreeOn (H : Set V) (k - 1)
  inter : ∀ H ∈ ℋ, ∀ H' ∈ ℋ, ∃ S, S ⊆ H ∩ H' ∧ G.IsNClique (k - 2) S
  extend : ∀ H ∈ ℋ, ∀ v ∉ H, ∃ S, S ⊆ insert v H ∧ G.IsNClique (k - 1) S

/-- A `k`-core: a pre-core which also satisfies condition (5). -/
structure IsCore (k : ℕ) (G : SimpleGraph V) (ℋ : Finset (Finset V)) : Prop
    extends IsPreCore k G ℋ where
  missing : ∀ x y, x ≠ y → ¬G.Adj x y →
    (∃ S, G.IsNClique (k - 2) S ∧ ∀ s ∈ S, G.Adj x s ∧ G.Adj y s) ∨
    (∃ S, G.IsNClique (k - 3) S ∧ (∀ s ∈ S, G.Adj x s ∧ G.Adj y s) ∧
      ∃ H ∈ ℋ, insert x (insert y S) ⊆ H)

/-- Nonnegative weights of sum one with load at most `c` at every vertex. -/
structure IsWeighting (c : ℝ) (ℋ : Finset (Finset V)) (y : Finset V → ℝ) : Prop where
  nonneg : ∀ H ∈ ℋ, 0 ≤ y H
  sum_one : ∑ H ∈ ℋ, y H = 1
  load : ∀ v, ∑ H ∈ ℋ.filter (v ∈ ·), y H ≤ c

/-- `∑ |H| y_H`. -/
def cost (ℋ : Finset (Finset V)) (y : Finset V → ℝ) : ℝ := ∑ H ∈ ℋ, (H.card : ℝ) * y H

/-- The values `∑ |H| y_H` over all weighted `k`-pre-cores on finite vertex sets. -/
def coreValues (k : ℕ) (c : ℝ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (ℋ : Finset (Finset V)) (y : Finset V → ℝ),
    IsPreCore k G ℋ ∧ IsWeighting c ℋ y ∧ x = cost ℋ y}

/-- The same values, over weighted `k`-cores. -/
def coreValuesCore (k : ℕ) (c : ℝ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (ℋ : Finset (Finset V)) (y : Finset V → ℝ),
    IsCore k G ℋ ∧ IsWeighting c ℋ y ∧ x = cost ℋ y}

/-- The core parameter `K_k(c)`. -/
noncomputable def coreParam (k : ℕ) (c : ℝ) : ℝ := sInf (coreValues k c)

/-- Feasibility of the weights is the fractional matching condition `ν*(H) ≥ 1/c` of the
authors' Definition 4. -/
theorem exists_weighting_iff_fractional_matching {c : ℝ} (hc : 0 < c)
    (ℋ : Finset (Finset V)) :
    (∃ y, IsWeighting c ℋ y) ↔ ∃ f : Finset V → ℝ, (∀ H ∈ ℋ, 0 ≤ f H) ∧
      (∀ v, ∑ H ∈ ℋ.filter (v ∈ ·), f H ≤ 1) ∧ 1 / c ≤ ∑ H ∈ ℋ, f H := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun H => y H / c, fun H hH => div_nonneg (hy.nonneg H hH) hc.le, fun v => ?_, ?_⟩
    · rw [← sum_div, div_le_one hc]
      exact hy.load v
    · rw [← sum_div, hy.sum_one]
  · rintro ⟨f, h0, h1, h2⟩
    have hs : 0 < ∑ H ∈ ℋ, f H := lt_of_lt_of_le (by positivity) h2
    refine ⟨fun H => f H / ∑ H ∈ ℋ, f H, fun H hH => div_nonneg (h0 H hH) hs.le, ?_,
      fun v => ?_⟩
    · rw [← sum_div, div_self hs.ne']
    · rw [← sum_div, div_le_iff₀ hs]
      refine (h1 v).trans ?_
      rw [div_le_iff₀ hc] at h2
      linarith

/-- Every pre-core becomes a core by adding edges, with the same family. -/
theorem IsPreCore.exists_core [Finite V] {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph V}
    {ℋ : Finset (Finset V)} (h : IsPreCore k G ℋ) : ∃ G', G ≤ G' ∧ IsCore k G' ℋ := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  obtain ⟨M, hle, hM⟩ := Finite.exists_le_maximal
    (p := fun M : SimpleGraph V => M.CliqueFree (t + 3) ∧
      ∀ H ∈ ℋ, M.CliqueFreeOn (H : Set V) (t + 2)) ⟨h.free, h.member_free⟩
  refine ⟨M, hle, ⟨hM.1.1, hM.1.2, fun H hH H' hH' => ?_, fun H hH v hv => ?_⟩, ?_⟩
  · obtain ⟨S, hS, hc⟩ := h.inter H hH H' hH'
    exact ⟨S, hS, hc.mono hle⟩
  · obtain ⟨S, hS, hc⟩ := h.extend H hH v hv
    exact ⟨S, hS, hc.mono hle⟩
  intro x y hxy hn
  have hnot : ¬((M ⊔ edge x y).CliqueFree (t + 3) ∧
      ∀ H ∈ ℋ, (M ⊔ edge x y).CliqueFreeOn (H : Set V) (t + 2)) := by
    intro hP
    have := hM.2 hP le_sup_left
    exact hn (this (Or.inr ((edge_adj x y x y).2 ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)))
  rcases not_and_or.1 hnot with h1 | h1
  · left
    simp only [CliqueFree, not_forall, not_not] at h1
    obtain ⟨T, hT⟩ := h1
    obtain ⟨-, -, h1, h2⟩ := clique_of_sup_edge hxy (t := t + 1) hT (hM.1.1 T)
    exact ⟨_, h1, h2⟩
  · right
    simp only [CliqueFreeOn, not_forall, not_not] at h1
    obtain ⟨H, hH, T, hTH, hT⟩ := h1
    obtain ⟨hx, hy, h1, h2⟩ := clique_of_sup_edge hxy (t := t) hT (hM.1.2 H hH hTH)
    refine ⟨_, h1, h2, H, hH, fun a ha => ?_⟩
    apply mem_coe.1
    apply hTH
    rw [Finset.mem_insert, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hx
    · exact hy
    exact (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2

/-- Allowing pre-cores in place of cores does not change the set of values. -/
theorem coreValuesCore_eq {k : ℕ} (hk : 3 ≤ k) (c : ℝ) : coreValuesCore k c = coreValues k c := by
  ext x
  constructor
  · rintro ⟨V, i1, i2, G, ℋ, y, h, hy, hx⟩
    exact ⟨V, i1, i2, G, ℋ, y, h.toIsPreCore, hy, hx⟩
  · rintro ⟨V, i1, i2, G, ℋ, y, h, hy, hx⟩
    obtain ⟨G', -, h'⟩ := h.exists_core hk
    exact ⟨V, i1, i2, G', ℋ, y, h', hy, hx⟩

/-! ## Hajnal's clique inequality and the lower bound -/

/-- **Hajnal's clique inequality**: for a nonempty family of `s`-cliques whose union has no
`(s+1)`-clique, the union and the intersection have total size at least `2s`. -/
theorem hajnal_inequality {G : SimpleGraph V} {s : ℕ} (F : Finset (Finset V)) (hF : F.Nonempty)
    (hc : ∀ Q ∈ F, G.IsNClique s Q) (hfree : G.CliqueFreeOn ((F.sup id : Finset V) : Set V) (s + 1)) :
    2 * s ≤ (F.sup id).card + (F.inf' hF id).card := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton Q =>
    have := (hc Q (mem_singleton_self Q)).card_eq
    simp [this, two_mul]
  | cons Q F hQ hF ih =>
    have hsub : F.sup id ⊆ (cons Q F hQ).sup id := by
      rw [sup_cons]; exact le_sup_right
    have ih := ih (fun R hR => hc R (mem_cons_of_mem hR))
      (fun t ht => hfree (ht.trans (coe_subset.2 hsub)))
    set U := F.sup id with hU
    set D := F.inf' hF id with hD
    have hQc := hc Q (mem_cons_self Q F)
    have hU' : (cons Q F hQ).sup id = Q ∪ U := by rw [sup_cons]; rfl
    have hD' : (cons Q F hQ).inf' (cons_nonempty hQ) id = Q ∩ D := by
      rw [inf'_cons hF]; rfl
    rw [hU', hD']
    have hDR : ∀ R ∈ F, D ⊆ R := fun R hR => inf'_le id hR
    have hDU : D ⊆ U := by
      obtain ⟨R, hR⟩ := hF
      exact (hDR R hR).trans (le_sup (f := id) hR)
    have hcl : G.IsClique ((D ∪ (Q ∩ U) : Finset V) : Set V) := by
      have key : ∀ a ∈ D, ∀ b ∈ U, a ≠ b → G.Adj a b := by
        intro a ha b hb hab
        rw [hU, mem_sup] at hb
        obtain ⟨R, hR, hbR⟩ := hb
        exact (hc R (mem_cons_of_mem hR)).isClique (hDR R hR ha) hbR hab
      intro a ha b hb hab
      rcases mem_union.1 (mem_coe.1 ha) with ha | ha <;>
        rcases mem_union.1 (mem_coe.1 hb) with hb | hb
      · exact key a ha b (hDU hb) hab
      · exact key a ha b (mem_inter.1 hb).2 hab
      · exact (key b hb a (mem_inter.1 ha).2 hab.symm).symm
      · exact hQc.isClique (mem_inter.1 ha).1 (mem_inter.1 hb).1 hab
    have hle : (D ∪ (Q ∩ U)).card ≤ s := by
      by_contra h
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show s + 1 ≤ (D ∪ (Q ∩ U)).card by omega)
      refine hfree (t := T) ?_ ⟨hcl.subset (coe_subset.2 hT), hTc⟩
      rw [coe_subset, hU']
      exact hT.trans (union_subset (hDU.trans subset_union_right)
        (inter_subset_right.trans subset_union_right))
    have e1 := card_union_add_card_inter D (Q ∩ U)
    have e2 : D ∩ (Q ∩ U) = Q ∩ D := by
      ext a
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hDU h.2⟩⟩
    have e3 := card_union_add_card_inter Q U
    have e4 := hQc.card_eq
    rw [e2] at e1
    omega

/-- If a weighting with `c < 1` exists, every member of the pre-core has at least `2(k-2)`
vertices. -/
lemma two_mul_le_card {L : ℕ} {c : ℝ} (hc : c < 1) {G : SimpleGraph V}
    {ℋ : Finset (Finset V)} {y : Finset V → ℝ} (h : IsPreCore (L + 2) G ℋ)
    (hy : IsWeighting c ℋ y) {H : Finset V} (hH : H ∈ ℋ) : 2 * L ≤ H.card := by
  by_contra hlt
  set F := H.powerset.filter (fun Q => G.IsNClique L Q) with hF
  have hmem : ∀ H' ∈ ℋ, ∃ Q ∈ F, Q ⊆ H' := by
    intro H' hH'
    obtain ⟨S, hS, hSc⟩ := h.inter H hH H' hH'
    exact ⟨S, mem_filter.2 ⟨mem_powerset.2 (hS.trans inter_subset_left), hSc⟩,
      hS.trans inter_subset_right⟩
  have hne : F.Nonempty := by
    obtain ⟨Q, hQ, -⟩ := hmem H hH
    exact ⟨Q, hQ⟩
  have hsup : F.sup id ⊆ H :=
    Finset.sup_le fun Q hQ => mem_powerset.1 (mem_filter.1 hQ).1
  have hhaj := hajnal_inequality (G := G) (s := L) F hne (fun Q hQ => (mem_filter.1 hQ).2)
    (fun t ht => h.member_free H hH (ht.trans (coe_subset.2 hsup)))
  have := card_le_card hsup
  obtain ⟨v, hv⟩ : (F.inf' hne id).Nonempty := card_pos.1 (by omega)
  have hall : ℋ.filter (v ∈ ·) = ℋ := by
    refine filter_true_of_mem fun H' hH' => ?_
    obtain ⟨Q, hQ, hQH⟩ := hmem H' hH'
    exact hQH (inf'_le (f := id) hQ hv)
  have := hy.load v
  rw [hall, hy.sum_one] at this
  linarith

theorem two_mul_le_cost {L : ℕ} {c : ℝ} (hc : c < 1) {G : SimpleGraph V}
    {ℋ : Finset (Finset V)} {y : Finset V → ℝ} (h : IsPreCore (L + 2) G ℋ)
    (hy : IsWeighting c ℋ y) : 2 * (L : ℝ) ≤ cost ℋ y := by
  calc 2 * (L : ℝ) = ∑ H ∈ ℋ, 2 * (L : ℝ) * y H := by rw [← mul_sum, hy.sum_one, mul_one]
    _ ≤ cost ℋ y := by
      refine sum_le_sum fun H hH => mul_le_mul_of_nonneg_right ?_ (hy.nonneg H hH)
      exact_mod_cast two_mul_le_card hc h hy hH

end Core

/-! ## Three sets from ordered cycles -/

section Cycles

/-- Adjacency in the cycle on `Fin n`. -/
def CycAdj {n : ℕ} (a b : Fin n) : Prop := (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

instance {n : ℕ} : DecidableRel (CycAdj (n := n)) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- Independent vertex sets of the cycle. -/
def CycIndep {n : ℕ} (s : Finset (Fin n)) : Prop := ∀ a ∈ s, ∀ b ∈ s, ¬CycAdj a b

instance {n : ℕ} (s : Finset (Fin n)) : Decidable (CycIndep s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, ∀ b ∈ s, ¬CycAdj a b))

lemma block_card {r : ℕ} (hr : r = 2 ∨ r = 3) :
    ∀ s : Finset (Fin (3 * r)), CycIndep s → s.card ≤ r + 1 := by
  rcases hr with rfl | rfl <;> decide +kernel

lemma block_card_two_labels {r : ℕ} (hr : r = 2 ∨ r = 3) :
    ∀ X : Fin 3, ∀ s : Finset (Fin (3 * r)), CycIndep s → (∀ a ∈ s, a.val % 3 ≠ X.val) →
      s.card ≤ r := by
  rcases hr with rfl | rfl <;> decide +kernel

lemma block_class {r : ℕ} (hr : r = 2 ∨ r = 3) :
    ∀ X : Fin 3, (univ.filter fun a : Fin (3 * r) => a.val % 3 = X.val).card = r ∧
      CycIndep (univ.filter fun a : Fin (3 * r) => a.val % 3 = X.val) := by
  rcases hr with rfl | rfl <;> decide +kernel

/-- An independent set of size `r+1` through `a` in which only `a` has the label of `a`. -/
lemma block_rooted {r : ℕ} (hr : r = 2 ∨ r = 3) :
    ∀ a : Fin (3 * r), ∃ s : Finset (Fin (3 * r)), CycIndep s ∧ s.card = r + 1 ∧ a ∈ s ∧
      ∀ b ∈ s, b.val % 3 = a.val % 3 → b = a := by
  rcases hr with rfl | rfl <;> decide +kernel

variable {m : ℕ} (r : Fin m → ℕ)

/-- Vertices of the ordered cycles: block `i` is a cycle of length `3 r i`. -/
abbrev CV := Σ i : Fin m, Fin (3 * r i)

/-- The label `A = 0`, `B = 1`, `C = 2` of a vertex. -/
def lab (p : CV r) : ℕ := p.2.val % 3

/-- The one-sided adjacency of `J`: consecutive in a block, or from an `A` in an earlier block
to a `B` in a later one. -/
def JRel (p q : CV r) : Prop :=
  (∃ h : p.1 = q.1, CycAdj (Fin.cast (by rw [h]) p.2) q.2) ∨ (p.1 < q.1 ∧ lab r p = 0 ∧ lab r q = 1)

/-- The graph `J` of the note. -/
def J : SimpleGraph (CV r) := SimpleGraph.fromRel (JRel r)

/-- The core graph `G₀`, the complement of `J`. -/
def G0 : SimpleGraph (CV r) := (J r)ᶜ

/-- The part of a vertex set in block `i`. -/
def part (s : Finset (CV r)) (i : Fin m) : Finset (Fin (3 * r i)) :=
  univ.filter fun a => (⟨i, a⟩ : CV r) ∈ s

lemma card_eq_sum_part (s : Finset (CV r)) : s.card = ∑ i, (part r s i).card := by
  have : s = univ.sigma (part r s) := by
    ext ⟨i, a⟩
    simp [part]
  conv_lhs => rw [this]
  rw [card_sigma]

lemma jrel_same (i : Fin m) (a b : Fin (3 * r i)) : JRel r ⟨i, a⟩ ⟨i, b⟩ ↔ CycAdj a b := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact absurd h (lt_irrefl _)
  · exact fun h => Or.inl ⟨rfl, h⟩

lemma G0_adj (p q : CV r) : (G0 r).Adj p q ↔ p ≠ q ∧ ¬JRel r p q ∧ ¬JRel r q p := by
  simp only [G0, J, compl_adj, fromRel_adj]
  tauto

lemma part_indep {s : Finset (CV r)} (hs : (G0 r).IsClique (s : Set (CV r))) (i : Fin m) :
    CycIndep (part r s i) := by
  intro a ha b hb hab
  simp only [part, mem_filter, mem_univ, true_and] at ha hb
  have h1 : JRel r ⟨i, a⟩ ⟨i, b⟩ := (jrel_same r i a b).2 hab
  by_cases h : a = b
  · subst h
    have hr : 3 * r i ≠ 1 := by omega
    have := a.isLt
    unfold CycAdj at hab
    have e : (a.val + 1) % (3 * r i) = a.val := by tauto
    rcases lt_or_ge (a.val + 1) (3 * r i) with h | h
    · rw [Nat.mod_eq_of_lt h] at e; omega
    · have h' : a.val + 1 = 3 * r i := by omega
      rw [h', Nat.mod_self] at e; omega
  · have hne : (⟨i, a⟩ : CV r) ≠ ⟨i, b⟩ := by simpa using h
    exact ((G0_adj r _ _).1 (hs ha hb hne)).2.1 h1

/-- Two label classes give independent sets of `J` of size at most `L`. -/
lemma card_le_of_two_labels (hr : ∀ i, r i = 2 ∨ r i = 3) {s : Finset (CV r)}
    (hs : (G0 r).IsClique (s : Set (CV r))) (X : Fin 3) (hX : ∀ p ∈ s, lab r p ≠ X.val) :
    s.card ≤ ∑ i, r i := by
  rw [card_eq_sum_part r s]
  refine sum_le_sum fun i _ => block_card_two_labels (hr i) X _ (part_indep r hs i) ?_
  intro a ha
  simp only [part, mem_filter, mem_univ, true_and] at ha
  exact hX _ ha

/-- All three classes give at most `L + 1`. -/
lemma card_le_succ (hr : ∀ i, r i = 2 ∨ r i = 3) {s : Finset (CV r)}
    (hs : (G0 r).IsClique (s : Set (CV r))) : s.card ≤ (∑ i, r i) + 1 := by
  set B := univ.filter fun i => (part r s i).card = r i + 1 with hB
  have hfull : ∀ i ∈ B, ∀ X : Fin 3, ∃ a ∈ part r s i, a.val % 3 = X.val := by
    intro i hi X
    by_contra h
    push Not at h
    have := block_card_two_labels (hr i) X _ (part_indep r hs i) h
    have := (mem_filter.1 hi).2
    omega
  have key : ∀ i ∈ B, ∀ j ∈ B, ¬i < j := by
    intro i hi j hj hij
    obtain ⟨a, ha, ha'⟩ := hfull i hi 0
    obtain ⟨b, hb, hb'⟩ := hfull j hj 1
    simp only [part, mem_filter, mem_univ, true_and] at ha hb
    have hne : (⟨i, a⟩ : CV r) ≠ ⟨j, b⟩ := fun h => hij.ne (congrArg Sigma.fst h)
    exact ((G0_adj r _ _).1 (hs ha hb hne)).2.1 (Or.inr ⟨hij, ha', hb'⟩)
  have hB1 : B.card ≤ 1 := card_le_one.2 fun i hi j hj =>
    le_antisymm (le_of_not_gt (key j hj i hi)) (le_of_not_gt (key i hi j hj))
  calc s.card = ∑ i, (part r s i).card := card_eq_sum_part r s
    _ ≤ ∑ i, (r i + if i ∈ B then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      have := block_card (hr i) _ (part_indep r hs i)
      split_ifs with h
      · exact this
      · have : (part r s i).card ≠ r i + 1 := fun e => h (mem_filter.2 ⟨mem_univ _, e⟩)
        omega
    _ = (∑ i, r i) + B.card := by
      rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
    _ ≤ (∑ i, r i) + 1 := by omega

/-- A set given block by block is a clique of `G₀` if its parts are independent and no `A`
of an earlier block meets a `B` of a later one. -/
lemma sigma_clique (t : ∀ i, Finset (Fin (3 * r i))) (h1 : ∀ i, CycIndep (t i))
    (h2 : ∀ i j, i < j → ∀ a ∈ t i, ∀ b ∈ t j, ¬(a.val % 3 = 0 ∧ b.val % 3 = 1)) :
    (G0 r).IsClique (univ.sigma t : Set (CV r)) := by
  rintro ⟨i, a⟩ ha ⟨j, b⟩ hb hab
  simp only [coe_sigma, coe_univ, Set.mem_sigma_iff, Set.mem_univ, mem_coe, true_and] at ha hb
  have key : ∀ (i j : Fin m) (a : Fin (3 * r i)) (b : Fin (3 * r j)), a ∈ t i → b ∈ t j →
      ¬JRel r ⟨i, a⟩ ⟨j, b⟩ := by
    intro i j a b ha hb h
    rcases h with ⟨h, hc⟩ | ⟨h, h0, h1'⟩
    · change i = j at h
      subst h
      exact h1 i a ha b hb hc
    · exact h2 i j h a ha b hb ⟨h0, h1'⟩
  exact (G0_adj r _ _).2 ⟨hab, key i j a b ha hb, key j i b a hb ha⟩

lemma exists_class_clique (hr : ∀ i, r i = 2 ∨ r i = 3) (Z : Fin 3) :
    ∃ s : Finset (CV r), (G0 r).IsNClique (∑ i, r i) s ∧ ∀ p ∈ s, lab r p = Z.val := by
  set t := fun i => univ.filter fun a : Fin (3 * r i) => a.val % 3 = Z.val with ht
  have hmem : ∀ i, ∀ a ∈ t i, a.val % 3 = Z.val := fun i a ha => (mem_filter.1 ha).2
  refine ⟨univ.sigma t, ⟨sigma_clique r t (fun i => (block_class (hr i) Z).2) ?_, ?_⟩, ?_⟩
  · intro i j _ a ha b hb
    have := hmem i a ha
    have := hmem j b hb
    omega
  · rw [card_sigma]
    exact sum_congr rfl fun i _ => (block_class (hr i) Z).1
  · rintro ⟨i, a⟩ h
    exact hmem i a (mem_sigma.1 h).2

/-- Every vertex is the only one of its class in some independent set of `J` of size `L+1`. -/
lemma exists_rooted_clique (hr : ∀ i, r i = 2 ∨ r i = 3) (v : CV r) :
    ∃ s : Finset (CV r), (G0 r).IsNClique ((∑ i, r i) + 1) s ∧ v ∈ s ∧
      ∀ p ∈ s, lab r p = lab r v → p = v := by
  obtain ⟨i, a⟩ := v
  obtain ⟨R, hR1, hR2, hR3, hR4⟩ := block_rooted (hr i) a
  have hlt : a.val % 3 < 3 := Nat.mod_lt _ (by norm_num)
  let Z : Fin m → Fin 3 := fun j => if a.val % 3 < 2 then 2 else if j < i then 1 else 0
  let t : ∀ j, Finset (Fin (3 * r j)) := fun j =>
    if h : j = i then R.map (finCongr (by rw [h])).toEmbedding
    else univ.filter fun b => b.val % 3 = (Z j).val
  have ti : t i = R := by
    simp only [t, dite_eq_left]
    ext b
    simp
  have tne : ∀ j, j ≠ i → t j = univ.filter fun b => b.val % 3 = (Z j).val :=
    fun j h => dite_eq_right h
  have hZ : ∀ j, j ≠ i → ∀ b ∈ t j, b.val % 3 = (Z j).val := by
    intro j h b hb
    rw [tne j h] at hb
    exact (mem_filter.1 hb).2
  have hZne : ∀ j, (Z j).val ≠ a.val % 3 := by
    intro j
    simp only [Z]
    split_ifs with h1 h2 <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
  refine ⟨univ.sigma t, ⟨sigma_clique r t (fun j => ?_) ?_, ?_⟩, ?_, ?_⟩
  · by_cases h : j = i
    · subst h
      rw [ti]
      exact hR1
    · rw [tne j h]
      exact (block_class (hr j) (Z j)).2
  · rintro j j' hjj b hb b' hb' ⟨h0, h1⟩
    by_cases hA : a.val % 3 < 2
    · have hC : ∀ l, l ≠ i → ∀ x ∈ t l, x.val % 3 = 2 := by
        intro l hl x hx
        rw [hZ l hl x hx]
        simp [Z, hA]
      by_cases hj : j = i
      · have := hC j' (by omega) b' hb'
        omega
      · have := hC j hj b hb
        omega
    · have hE : ∀ l, l < i → ∀ x ∈ t l, x.val % 3 = 1 := by
        intro l hl x hx
        rw [hZ l hl.ne x hx]
        simp [Z, hA, hl]
      have hF : ∀ l, i < l → ∀ x ∈ t l, x.val % 3 = 0 := by
        intro l hl x hx
        rw [hZ l hl.ne' x hx]
        simp [Z, hA, not_lt.2 hl.le]
      rcases lt_or_ge j i with hj | hj
      · have := hE j hj b hb
        omega
      · have := hF j' (lt_of_le_of_lt hj hjj) b' hb'
        omega
  · rw [card_sigma]
    have : ∀ j, (t j).card = r j + if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst h
        rw [ti, ite_eq_left rfl]
        exact hR2
      · rw [tne j h, ite_eq_right h]
        exact (block_class (hr j) (Z j)).1
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib]
    simp
  · exact mem_sigma.2 ⟨mem_univ _, ti ▸ hR3⟩
  · rintro ⟨j, b⟩ hb hl
    have hb := (mem_sigma.1 hb).2
    change b.val % 3 = a.val % 3 at hl
    by_cases h : j = i
    · subst h
      rw [ti] at hb
      rw [hR4 b hb hl]
    · exact absurd ((hZ j h b hb).symm.trans hl) (hZne j)

/-- The set of vertices whose label is not `X`. -/
def Hset (X : Fin 3) : Finset (CV r) := univ.filter fun p => lab r p ≠ X.val

/-- The family `{A ∪ B, B ∪ C, C ∪ A}`. -/
def fam : Finset (Finset (CV r)) := univ.image (Hset r)

lemma card_CV : Fintype.card (CV r) = 3 * ∑ i, r i := by
  rw [Fintype.card_sigma, mul_sum]
  simp

lemma card_Hset (hr : ∀ i, r i = 2 ∨ r i = 3) (X : Fin 3) :
    (Hset r X).card = 2 * ∑ i, r i := by
  have h : (univ.filter fun p : CV r => lab r p = X.val).card = ∑ i, r i := by
    rw [card_eq_sum_part]
    refine sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (block_class (hr i) X).1
    congr 1
    ext a
    rw [part, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp [lab]
  have := card_filter_add_card_filter_not (s := (univ : Finset (CV r)))
    (fun p => lab r p = X.val)
  rw [h, card_univ, card_CV r] at this
  unfold Hset
  simp only [ne_eq]
  omega

/-- The ordered cycles give a `(L+2)`-pre-core. -/
theorem orderedCycles_isPreCore (hr : ∀ i, r i = 2 ∨ r i = 3) :
    IsPreCore ((∑ i, r i) + 2) (G0 r) (fam r) := by
  set L := ∑ i, r i with hL
  refine ⟨fun s hs => ?_, fun H hH s hsH hs => ?_, fun H hH H' hH' => ?_, fun H hH v hv => ?_⟩
  · have := card_le_succ r hr hs.isClique
    have := hs.card_eq
    omega
  · obtain ⟨X, -, rfl⟩ := mem_image.1 hH
    have := card_le_of_two_labels r hr hs.isClique X
      (fun p hp => (mem_filter.1 (hsH hp)).2)
    have := hs.card_eq
    omega
  · obtain ⟨X, -, rfl⟩ := mem_image.1 hH
    obtain ⟨Y, -, rfl⟩ := mem_image.1 hH'
    have other : ∀ X Y : Fin 3, ∃ Z : Fin 3, Z.val ≠ X.val ∧ Z.val ≠ Y.val := by decide
    obtain ⟨Z, hZX, hZY⟩ := other X Y
    obtain ⟨s, hs, hlab⟩ := exists_class_clique r hr Z
    refine ⟨s, fun p hp => ?_, hs⟩
    simp only [mem_inter, Hset, mem_filter, mem_univ, true_and, hlab p hp]
    exact ⟨hZX, hZY⟩
  · obtain ⟨X, -, rfl⟩ := mem_image.1 hH
    have hvX : lab r v = X.val := by
      simpa [Hset] using hv
    obtain ⟨s, hs, -, hu⟩ := exists_rooted_clique r hr v
    refine ⟨s, fun p hp => ?_, hs⟩
    rw [mem_insert]
    by_cases h : lab r p = X.val
    · exact Or.inl (hu p hp (h.trans hvX.symm))
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, h⟩)

lemma Hset_injective (hr : ∀ i, r i = 2 ∨ r i = 3) (hL : 1 ≤ ∑ i, r i) :
    Function.Injective (Hset r) := by
  intro X Y h
  by_contra hXY
  obtain ⟨s, hs, hlab⟩ := exists_class_clique r hr Y
  obtain ⟨p, hp⟩ : s.Nonempty := card_pos.1 (by rw [hs.card_eq]; omega)
  have h1 : p ∈ Hset r X := mem_filter.2
    ⟨mem_univ _, by rw [hlab p hp]; exact fun e => hXY (Fin.ext e).symm⟩
  rw [h] at h1
  exact (mem_filter.1 h1).2 (hlab p hp)

/-- Weights `1/3` on the three sets have load `2/3` and cost `2L`. -/
theorem orderedCycles_weighting (hr : ∀ i, r i = 2 ∨ r i = 3) (hL : 1 ≤ ∑ i, r i) {c : ℝ}
    (hc : 2 / 3 ≤ c) :
    IsWeighting c (fam r) (fun _ => 1 / 3) ∧
      cost (fam r) (fun _ => 1 / 3) = 2 * ((∑ i, r i : ℕ) : ℝ) := by
  have hinj := Hset_injective r hr hL
  refine ⟨⟨fun _ _ => by norm_num, ?_, fun v => ?_⟩, ?_⟩
  · rw [fam, sum_image hinj.injOn]
    norm_num
  · have h2 : ∀ x : ℕ, x < 3 → (univ.filter fun X : Fin 3 => x ≠ X.val).card = 2 := by decide
    have : ((fam r).filter (v ∈ ·)).card = 2 := by
      rw [fam, filter_image, card_image_of_injective _ hinj]
      have := h2 (lab r v) (Nat.mod_lt _ (by norm_num))
      convert this using 2
      ext X
      simp [Hset]
    rw [sum_const, this]
    norm_num
    linarith
  · rw [cost, fam, sum_image hinj.injOn]
    simp only [card_Hset r hr, sum_const, card_univ, Fintype.card_fin]
    push_cast
    ring

/-- Every `L ≥ 2` is a sum of twos and threes. -/
lemma exists_blocks {L : ℕ} (hL : 2 ≤ L) :
    ∃ (m : ℕ) (r : Fin m → ℕ), (∀ i, r i = 2 ∨ r i = 3) ∧ ∑ i, r i = L := by
  obtain ⟨n, hn⟩ : ∃ n, L / 2 = n + 1 := ⟨L / 2 - 1, by omega⟩
  refine ⟨n + 1, Fin.cons (2 + L % 2) (fun _ => 2), fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; omega
    · simp
  · rw [Fin.sum_cons]
    simp
    omega

end Cycles

/-! ## Conjecture 1 -/

/-- `2(k-2)` is the least value of `∑ |H| y_H` over weighted `k`-pre-cores. -/
theorem isLeast_coreValues {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 2 / 3 ≤ c) (hc1 : c < 1) :
    IsLeast (coreValues k c) (2 * ((k : ℝ) - 2)) := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 2 := ⟨k - 2, by omega⟩
  have hcast : ((L + 2 : ℕ) : ℝ) - 2 = L := by push_cast; ring
  rw [hcast]
  constructor
  · obtain ⟨m, r, hr, hsum⟩ := exists_blocks (L := L) (by omega)
    have h1 := orderedCycles_isPreCore r hr
    have h2 := orderedCycles_weighting r hr (by omega) hc
    rw [hsum] at h1 h2
    exact ⟨CV r, inferInstance, inferInstance, G0 r, fam r, _, h1, h2.1, h2.2.symm⟩
  · rintro x ⟨V, _, _, G, ℋ, y, h, hy, rfl⟩
    exact two_mul_le_cost hc1 h hy

/-- **Conjecture 1** of Alon, Erdős, Holzman and Krivelevich, with `c_k = 2/3` for every `k`:
`K_k(c) = 2(k-2)` for `k ≥ 4` and `2/3 ≤ c < 1`. -/
theorem coreParam_eq {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 2 / 3 ≤ c) (hc1 : c < 1) :
    coreParam k c = 2 * ((k : ℝ) - 2) :=
  (isLeast_coreValues hk hc hc1).csInf_eq

/-- Conjecture 1 in the form stated by the authors. -/
theorem conjecture_one : ∀ k : ℕ, 4 ≤ k → ∃ ck : ℝ, 0 < ck ∧ ck < 1 ∧
    ∀ c : ℝ, ck ≤ c → c < 1 → coreParam k c = 2 * ((k : ℝ) - 2) :=
  fun _ hk => ⟨2 / 3, by norm_num, by norm_num, fun _ hc hc1 => coreParam_eq hk hc hc1⟩

/-! ## Finite graphs -/

/-- `F_k(n,D)`: the least number of edges of a `K_k`-saturated graph on `n` vertices with all
degrees at most `D`; `⊤` if there is none. -/
noncomputable def satNumber (k n D : ℕ) : ℕ∞ :=
  ⨅ (G : SimpleGraph (Fin n)) (_ : IsKSaturated k G ∧ ∀ v, G.degree v ≤ D),
    (G.edgeFinset.card : ℕ∞)

lemma satNumber_spec {k n D : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKSaturated k G)
    (hd : ∀ v, G.degree v ≤ D) :
    ∃ G' : SimpleGraph (Fin n), IsKSaturated k G' ∧ (∀ v, G'.degree v ≤ D) ∧
      satNumber k n D = G'.edgeFinset.card ∧ G'.edgeFinset.card ≤ G.edgeFinset.card := by
  let S : Finset (SimpleGraph (Fin n)) :=
    univ.filter fun H => IsKSaturated k H ∧ ∀ v, H.degree v ≤ D
  have hGS : G ∈ S := mem_filter.2 ⟨mem_univ _, hG, hd⟩
  obtain ⟨M, hM, hmin⟩ := S.exists_min_image (fun H => H.edgeFinset.card) ⟨G, hGS⟩
  obtain ⟨hMs, hMd⟩ := (mem_filter.1 hM).2
  refine ⟨M, hMs, hMd, le_antisymm (iInf₂_le M ⟨hMs, hMd⟩) (le_iInf₂ fun H hH => ?_),
    hmin G hGS⟩
  exact_mod_cast hmin H (mem_filter.2 ⟨mem_univ _, hH⟩)

lemma card_filter_mod_le (t m a : ℕ) :
    (univ.filter fun j : Fin t => j.val % m = a).card ≤ t / m + 1 := by
  have h := card_le_card_of_injOn (s := univ.filter fun j : Fin t => j.val % m = a)
    (t := range (t / m + 1)) (fun j => j.val / m)
    (fun j _ => by
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le))
    (fun x hx y hy hxy => by
      have hx' := (mem_filter.1 hx).2
      have hy' := (mem_filter.1 hy).2
      have hxy' : x.val / m = y.val / m := hxy
      apply Fin.ext
      rw [← Nat.div_add_mod x.val m, ← Nat.div_add_mod y.val m, hx', hy', hxy'])
  simpa using h

/-- The number of `j < t` whose residue mod `3` lies in a set of two residues. -/
lemma three_mul_card_two_classes (t x : ℕ) (hx : x < 3) :
    3 * (univ.filter fun j : Fin t => x ≠ j.val % 3).card ≤ 2 * t + 3 := by
  have h : ∀ t, (univ.filter fun j : Fin t => x ≠ j.val % 3).card
      = ((range t).filter fun j => x ≠ j % 3).card := by
    intro t
    refine card_bij (fun j _ => j.val) (fun j hj => ?_) (fun a _ b _ h => Fin.ext h) ?_
    · simp only [mem_filter, mem_univ, true_and] at hj
      simp [hj]
    · intro b hb
      simp only [mem_filter, mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  rw [h]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 3
    · have : ∀ t < 3, ∀ x < 3, 3 * ((range t).filter fun j => x ≠ j % 3).card ≤ 2 * t + 3 := by
        decide
      exact this t ht x hx
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
      have hs : ((range (u + 3)).filter fun j => x ≠ j % 3).card
          = ((range u).filter fun j => x ≠ j % 3).card + 2 := by
        simp only [card_filter, sum_range_succ]
        have : (if x ≠ u % 3 then 1 else 0) + (if x ≠ (u + 1) % 3 then 1 else 0)
            + (if x ≠ (u + 2) % 3 then 1 else 0) = 2 := by
          simp only [ne_eq, ite_not]
          split_ifs <;> omega
        omega
      have := ih u (by omega)
      omega

/-- The finite graphs of the note: for `n ≥ 3L` a saturated graph with few edges. -/
theorem exists_sparse_saturated {L n : ℕ} (hL : 2 ≤ L) (hn : 3 * L ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsKSaturated (L + 2) G ∧
      (∀ v, G.degree v ≤ max (2 * L) ((2 * n + 3 * L) / 3)) ∧
      G.edgeFinset.card ≤ 2 * L * (n - 3 * L) + (3 * L).choose 2 := by
  obtain ⟨m, r, hr, hsum⟩ := exists_blocks hL
  have hcore := orderedCycles_isPreCore r hr
  rw [hsum] at hcore
  have hcardV : Fintype.card (CV r) = 3 * L := by rw [card_CV r, hsum]
  set t := n - 3 * L with ht
  let Xc : Fin t → Fin 3 := fun j => ⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩
  let B : SimpleGraph (CV r ⊕ Fin t) :=
    SimpleGraph.fromRel fun a b => match a, b with
      | Sum.inl p, Sum.inl q => (G0 r).Adj p q
      | Sum.inl p, Sum.inr j => p ∈ Hset r (Xc j)
      | _, _ => False
  have Bll : ∀ p q, B.Adj (Sum.inl p) (Sum.inl q) ↔ (G0 r).Adj p q := by
    intro p q
    simp only [B, fromRel_adj, ne_eq, Sum.inl.injEq]
    exact ⟨fun h => h.2.elim id Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩
  have Blr : ∀ p j, B.Adj (Sum.inl p) (Sum.inr j) ↔ p ∈ Hset r (Xc j) := by
    intro p j
    simp [B]
  have Brr : ∀ i j, ¬B.Adj (Sum.inr i) (Sum.inr j) := by
    intro i j
    simp [B]
  have hfam : ∀ X, Hset r X ∈ fam r := fun X => mem_image_of_mem _ (mem_univ X)
  have lift : ∀ (S : Finset (CV r)) (s : ℕ), (G0 r).IsNClique s S →
      B.IsNClique s (S.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    intro S s hS
    refine ⟨fun a ha b hb hab => ?_, by rw [card_map]; exact hS.card_eq⟩
    obtain ⟨p, hp, rfl⟩ := mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hb
    exact (Bll p q).2 (hS.isClique hp hq fun h => hab (by rw [h]))
  have hfree : B.CliqueFree (L + 2) := by
    intro T hT
    by_cases h : ∃ j, Sum.inr j ∈ T
    · obtain ⟨j, hj⟩ := h
      set S := T.toLeft with hS
      have hTS : T = insert (Sum.inr j) (S.map ⟨Sum.inl, Sum.inl_injective⟩) := by
        ext (p | i)
        · simp [hS]
        · simp only [mem_insert, Sum.inr.injEq, mem_map, Function.Embedding.coeFn_mk,
            reduceCtorEq, and_false, exists_false, or_false]
          constructor
          · intro hi
            by_contra hij
            exact Brr i j (hT.isClique hi hj (by simpa using hij))
          · rintro rfl; exact hj
      have hSc : (G0 r).IsClique (S : Set (CV r)) := by
        intro p hp q hq hpq
        rw [mem_coe, hS, mem_toLeft] at hp hq
        exact (Bll p q).1 (hT.isClique hp hq (by simpa using hpq))
      have hSH : (S : Set (CV r)) ⊆ (Hset r (Xc j) : Set (CV r)) := by
        intro p hp
        rw [mem_coe, hS, mem_toLeft] at hp
        exact (Blr p j).1 (hT.isClique hp hj (by simp))
      have hcard : S.card = L + 1 := by
        have h1 := hT.card_eq
        rw [hTS, card_insert_of_notMem (by simp), card_map] at h1
        omega
      exact hcore.member_free _ (hfam _) hSH ⟨hSc, by simpa using hcard⟩
    · push Not at h
      have hTS : T = T.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (p | i)
        · simp
        · simp [h i]
      refine hcore.free T.toLeft ⟨fun p hp q hq hpq => ?_, ?_⟩
      · rw [mem_coe, mem_toLeft] at hp hq
        exact (Bll p q).1 (hT.isClique hp hq (by simpa using hpq))
      · have := hT.card_eq
        rw [hTS, card_map] at this
        exact this
  obtain ⟨G, hBG, hG⟩ := Finite.exists_le_maximal
    (p := fun H : SimpleGraph (CV r ⊕ Fin t) => H.CliqueFree (L + 2)) hfree
  have hGfree : G.CliqueFree (L + 2) := hG.1
  have nrr : ∀ i j, ¬G.Adj (Sum.inr i) (Sum.inr j) := by
    intro i j
    obtain ⟨S, hS, hSc⟩ := hcore.inter _ (hfam (Xc i)) _ (hfam (Xc j))
    have hSc : (G0 r).IsNClique L S := hSc
    refine not_adj_of_common_clique hBG hGfree (lift S L hSc) ?_ ?_ <;>
      intro s hs <;> obtain ⟨p, hp, rfl⟩ := mem_map.1 hs
    · exact ((Blr p i).2 (mem_inter.1 (hS hp)).1).symm
    · exact ((Blr p j).2 (mem_inter.1 (hS hp)).2).symm
  have nlr : ∀ p j, G.Adj (Sum.inl p) (Sum.inr j) → p ∈ Hset r (Xc j) := by
    intro p j hadj
    by_contra hp
    obtain ⟨S, hS, hSc⟩ := hcore.extend _ (hfam (Xc j)) p hp
    have hSc : (G0 r).IsNClique (L + 1) S := hSc
    have hpS : p ∈ S := by
      by_contra hpS
      refine hcore.member_free _ (hfam (Xc j)) (t := S) (fun q hq => ?_) hSc
      rcases mem_insert.1 (hS hq) with rfl | h
      · exact absurd hq hpS
      · exact h
    have hE : (G0 r).IsNClique L (S.erase p) :=
      ⟨hSc.isClique.subset (coe_subset.2 (erase_subset _ _)),
        by rw [card_erase_of_mem hpS, hSc.card_eq]; rfl⟩
    refine not_adj_of_common_clique hBG hGfree (lift _ L hE) ?_ ?_ hadj <;>
      intro s hs <;> obtain ⟨q, hq, rfl⟩ := mem_map.1 hs <;>
      obtain ⟨hqp, hqS⟩ := mem_erase.1 hq
    · exact (Bll p q).2 (hSc.isClique hpS hqS hqp.symm)
    · refine ((Blr q j).2 ?_).symm
      exact (mem_insert.1 (hS hqS)).resolve_left hqp
  -- degrees of the added vertices
  have degr : ∀ j, G.degree (Sum.inr j) ≤ 2 * L := by
    intro j
    rw [degree_eq_card]
    have : univ.filter (G.Adj (Sum.inr j)) ⊆
        (Hset r (Xc j)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      rintro (p | i) h
      · have h := (mem_filter.1 h).2
        exact mem_map_of_mem _ (nlr p j h.symm)
      · exact absurd (mem_filter.1 h).2 (nrr j i)
    refine (card_le_card this).trans ?_
    rw [card_map, card_Hset r hr, hsum]
  have degl : ∀ p, G.degree (Sum.inl p) ≤ (2 * n + 3 * L) / 3 := by
    intro p
    rw [degree_eq_card]
    have : univ.filter (G.Adj (Sum.inl p)) ⊆
        (univ.erase p).disjSum (univ.filter fun j : Fin t => lab r p ≠ j.val % 3) := by
      rintro (q | j) h
      · have h := (mem_filter.1 h).2
        rw [inl_mem_disjSum]
        exact mem_erase.2 ⟨fun e => h.ne (by rw [e]), mem_univ _⟩
      · have h := nlr p j (mem_filter.1 h).2
        rw [inr_mem_disjSum]
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
    refine (card_le_card this).trans ?_
    rw [card_disjSum, card_erase_of_mem (mem_univ _), card_univ, hcardV]
    have := three_mul_card_two_classes t (lab r p) (Nat.mod_lt _ (by norm_num))
    omega
  have hedges : G.edgeFinset.card ≤ 2 * L * t + (3 * L).choose 2 := by
    have hsub : G.edgeFinset ⊆
        (⊤ : SimpleGraph (CV r)).edgeFinset.map
          (Function.Embedding.sym2Map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        univ.biUnion (fun j : Fin t => G.incidenceFinset (Sum.inr j)) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        rw [mem_union, mem_biUnion]
        rcases a with p | i
        · rcases b with q | j
          · left
            refine mem_map.2 ⟨s(p, q), ?_, rfl⟩
            rw [mem_edgeFinset, mem_edgeSet, top_adj]
            exact fun e => he.ne (by rw [e])
          · right
            refine ⟨j, mem_univ _, ?_⟩
            rw [mem_incidenceFinset]
            exact ⟨he, Sym2.mem_mk_right _ _⟩
        · right
          refine ⟨i, mem_univ _, ?_⟩
          rw [mem_incidenceFinset]
          exact ⟨he, Sym2.mem_mk_left _ _⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_map, card_edgeFinset_top_eq_card_choose_two, hcardV, add_comm]
    refine Nat.add_le_add_right (card_biUnion_le.trans ?_) _
    refine (sum_le_sum (g := fun _ => 2 * L) fun j _ => ?_).trans (by simp [mul_comm])
    rw [card_incidenceFinset_eq_degree]
    exact degr j
  refine exists_fin_copy (V := CV r ⊕ Fin t) (by simp [hcardV]; omega) G hG (fun v => ?_)
    hedges
  rcases v with p | j
  exacts [(degl p).trans (le_max_right _ _), (degr j).trans (le_max_left _ _)]

/-- The direct lower bound with bounded error, valid for every `c < 1`. -/
theorem edges_lower_bound {L : ℕ} (hL : 1 ≤ L) {c : ℝ} (hc : c < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), IsKSaturated (L + 2) G →
      (∀ v, (G.degree v : ℝ) ≤ c * n) → 2 * (L : ℝ) * n - C ≤ G.edgeFinset.card := by
  set d : ℝ := 2 * (L : ℝ) with hd
  set η : ℝ := (1 - c) / (8 * d) with hη
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd0 : 0 < d := by positivity
  have hη0 : 0 < η := by
    have : 0 < 1 - c := by linarith
    positivity
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * d / η) (2 * (1 + 2 * d) / (1 - c)))
  refine ⟨d * (2 * d / η), N, fun n hn G hG hdeg => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 2 * d < η * n := by
    have := (le_max_left _ _).trans_lt (hN.trans_le hnN)
    rw [div_lt_iff₀ hη0] at this
    linarith
  have hn2 : 2 * (1 + 2 * d) < (1 - c) * n := by
    have := (le_max_right _ _).trans_lt (hN.trans_le hnN)
    rw [div_lt_iff₀ h1c] at this
    linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (1 - c) * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1c.le (not_lt.1 h)
    linarith
  set e := G.edgeFinset.card with he
  have hC : 0 ≤ d * (2 * d / η) := by positivity
  by_cases hbig : d * n ≤ e
  · linarith
  push Not at hbig
  set S := univ.filter fun v => η * n < (G.degree v : ℝ) with hS
  have hsum : ∑ v, (G.degree v : ℝ) = 2 * e := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hScard : (S.card : ℝ) ≤ 2 * d / η := by
    have h1 : (S.card : ℝ) * (η * n) ≤ ∑ v ∈ S, (G.degree v : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2.le
    have h2 : ∑ v ∈ S, (G.degree v : ℝ) ≤ ∑ v, (G.degree v : ℝ) :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have h3 : ((S.card : ℝ) * η) * n ≤ (2 * d) * n := by nlinarith
    rw [le_div_iff₀ hη0]
    exact le_of_mul_le_mul_right h3 hn0
  -- every vertex of degree less than `2d` outside `S` has `d` neighbours in `S`
  have key : ∀ v, (G.degree v : ℝ) < 2 * d →
      2 * L ≤ (univ.filter fun u => G.Adj v u ∧ u ∈ S).card := by
    intro v hv
    by_contra hlt
    set Nv := univ.filter (G.Adj v) with hNv
    set X := insert v (Nv ∪ (Nv \ S).biUnion fun u => univ.filter (G.Adj u)) with hX
    set Wv := univ \ X with hW
    have hNvc : (Nv.card : ℝ) ≤ 2 * d := by
      rw [hNv, ← degree_eq_card]
      exact hv.le
    have hXc : (X.card : ℝ) ≤ 1 + 2 * d + 2 * d * (η * n) := by
      have h1 : X.card ≤ 1 + Nv.card + ∑ u ∈ Nv \ S, G.degree u := by
        refine (card_insert_le _ _).trans ?_
        have := card_union_le Nv ((Nv \ S).biUnion fun u => univ.filter (G.Adj u))
        have h2 := card_biUnion_le (s := Nv \ S) (t := fun u => univ.filter (G.Adj u))
        simp only [← degree_eq_card] at h2 this ⊢
        omega
      have h2 : ∑ u ∈ Nv \ S, (G.degree u : ℝ) ≤ (Nv \ S).card • (η * n) := by
        refine sum_le_card_nsmul _ _ _ fun u hu => ?_
        have := (mem_sdiff.1 hu).2
        simpa [hS] using this
      rw [nsmul_eq_mul] at h2
      have h3 : ((Nv \ S).card : ℝ) ≤ 2 * d :=
        le_trans (by exact_mod_cast card_le_card sdiff_subset) hNvc
      have h4 : (X.card : ℝ) ≤ 1 + Nv.card + ∑ u ∈ Nv \ S, (G.degree u : ℝ) := by
        exact_mod_cast h1
      have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ η * (n : ℝ))
      linarith
    have hηd : 2 * d * (η * n) = (1 - c) * n / 4 := by
      rw [hη]; field_simp; ring
    have hWc : c * n < Wv.card := by
      have h1 : (Wv.card : ℝ) = n - X.card := by
        have := card_sdiff_add_card_eq_card (subset_univ X)
        rw [card_univ, Fintype.card_fin] at this
        rw [eq_sub_iff_add_eq]
        exact_mod_cast this
      nlinarith
    have hc0 : 0 ≤ c * n := le_trans (Nat.cast_nonneg _) (hdeg v)
    have hWne : Wv.Nonempty := by
      rw [← card_pos]
      exact_mod_cast hc0.trans_lt hWc
    set F := (Nv ∩ S).powerset.filter (fun Q => G.IsNClique L Q) with hF
    have hcl : ∀ w ∈ Wv, ∃ Q ∈ F, ∀ q ∈ Q, G.Adj w q := by
      intro w hw
      have hwX := (mem_sdiff.1 hw).2
      have hwv : v ≠ w := fun h => hwX (h ▸ mem_insert_self _ _)
      have hnadj : ¬G.Adj v w := fun h =>
        hwX (mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)))
      obtain ⟨Q, hQ, hQadj⟩ := hG.common_clique hwv hnadj
      refine ⟨Q, mem_filter.2 ⟨mem_powerset.2 fun q hq => ?_, hQ⟩, fun q hq => (hQadj q hq).2⟩
      have hqN : q ∈ Nv := mem_filter.2 ⟨mem_univ _, (hQadj q hq).1⟩
      refine mem_inter.2 ⟨hqN, ?_⟩
      by_contra hqS
      refine hwX (mem_insert_of_mem (mem_union_right _ (mem_biUnion.2
        ⟨q, mem_sdiff.2 ⟨hqN, hqS⟩, mem_filter.2 ⟨mem_univ _, (hQadj q hq).2.symm⟩⟩)))
    have hFne : F.Nonempty := by
      obtain ⟨w, hw⟩ := hWne
      obtain ⟨Q, hQ, -⟩ := hcl w hw
      exact ⟨Q, hQ⟩
    have hsup : F.sup id ⊆ Nv ∩ S :=
      Finset.sup_le fun Q hQ => mem_powerset.1 (mem_filter.1 hQ).1
    have hfreeN : G.CliqueFreeOn ((F.sup id : Finset (Fin n)) : Set (Fin n)) (L + 1) := by
      intro T hT hTc
      refine hG.1 _ (hTc.insert (a := v) fun u hu => ?_)
      exact (mem_filter.1 (mem_inter.1 (hsup (hT hu))).1).2
    have hhaj := hajnal_inequality (G := G) (s := L) F hFne
      (fun Q hQ => (mem_filter.1 hQ).2) hfreeN
    have hNS : Nv ∩ S = univ.filter fun u => G.Adj v u ∧ u ∈ S := by
      ext u
      simp [hNv]
    have := card_le_card hsup
    rw [hNS] at this
    obtain ⟨u, hu⟩ : (F.inf' hFne id).Nonempty := card_pos.1 (by omega)
    have huW : Wv ⊆ univ.filter (G.Adj u) := by
      intro w hw
      obtain ⟨Q, hQ, hQadj⟩ := hcl w hw
      exact mem_filter.2 ⟨mem_univ _, (hQadj u (inf'_le (f := id) hQ hu)).symm⟩
    have h1 := card_le_card huW
    rw [← degree_eq_card] at h1
    have h2 : (Wv.card : ℝ) ≤ G.degree u := by exact_mod_cast h1
    linarith [hdeg u]
  -- charging
  set T := univ \ S with hT
  have hcharge : ∀ v ∈ T,
      2 * d ≤ (G.degree v : ℝ) + ((univ.filter fun u => G.Adj v u ∧ u ∈ S).card : ℝ) := by
    intro v _
    rcases lt_or_ge (G.degree v : ℝ) (2 * d) with h | h
    · have h1 := key v h
      have h2 : (univ.filter fun u => G.Adj v u ∧ u ∈ S).card ≤ G.degree v := by
        rw [degree_eq_card]
        exact card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.1⟩
      have h3 : d ≤ ((univ.filter fun u => G.Adj v u ∧ u ∈ S).card : ℝ) := by
        rw [hd]; exact_mod_cast h1
      have h4 : ((univ.filter fun u => G.Adj v u ∧ u ∈ S).card : ℝ) ≤ G.degree v := by
        exact_mod_cast h2
      linarith
    · linarith [(Nat.cast_nonneg _ :
        (0 : ℝ) ≤ ((univ.filter fun u => G.Adj v u ∧ u ∈ S).card : ℝ))]
  have hdouble : ∑ v ∈ T, (univ.filter fun u => G.Adj v u ∧ u ∈ S).card
      ≤ ∑ v ∈ S, G.degree v := by
    have h1 : ∀ v, (univ.filter fun u => G.Adj v u ∧ u ∈ S) = S.filter (G.Adj v) := by
      intro v
      ext u
      simp [and_comm]
    simp only [h1, card_filter]
    rw [sum_comm]
    refine sum_le_sum fun u _ => ?_
    rw [degree_eq_card, card_filter]
    refine (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (le_of_eq ?_)
    exact sum_congr rfl fun v _ => by simp only [adj_comm]
  have h1 := card_nsmul_le_sum T _ _ hcharge
  rw [nsmul_eq_mul, sum_add_distrib] at h1
  have h2 : ∑ v ∈ T, ((univ.filter fun u => G.Adj v u ∧ u ∈ S).card : ℝ)
      ≤ ∑ v ∈ S, (G.degree v : ℝ) := by exact_mod_cast hdouble
  have h3 : ∑ v ∈ T, (G.degree v : ℝ) + ∑ v ∈ S, (G.degree v : ℝ) = 2 * e := by
    rw [hT, sum_sdiff (subset_univ S), hsum]
  have h4 : (T.card : ℝ) = n - S.card := by
    have := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at this
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  rw [h4] at h1
  have h5 := mul_le_mul_of_nonneg_left hScard hd0.le
  nlinarith

/-- For fixed `k ≥ 4` and `2/3 < c < 1`, `F_k(n, ⌊cn⌋) = 2(k-2)n + O_{k,c}(1)`. -/
theorem satNumber_asymptotic {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 2 / 3 < c) (hc1 : c < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N, ∃ e : ℕ, satNumber k n ⌊c * n⌋₊ = e ∧
      |(e : ℝ) - 2 * ((k : ℝ) - 2) * n| ≤ C := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 2 := ⟨k - 2, by omega⟩
  have hL : 2 ≤ L := by omega
  have hcast : ((L + 2 : ℕ) : ℝ) - 2 = L := by push_cast; ring
  obtain ⟨C, N, hlow⟩ := edges_lower_bound (L := L) (by omega) hc1
  have h3 : 0 < 3 * c - 2 := by linarith
  obtain ⟨N', hN'⟩ := exists_nat_gt ((3 * (L : ℝ) + 3) / (3 * c - 2) + (6 * L + 3) / c)
  refine ⟨max C ((3 * L).choose 2 : ℕ), max N (max N' (3 * L)), fun n hn => ?_⟩
  rw [hcast]
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnN' : (N' : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 3 * L ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hc0 : 0 < c := by linarith
  have hbig : 3 * (L : ℝ) + 3 ≤ (3 * c - 2) * n ∧ 6 * (L : ℝ) + 3 ≤ c * n := by
    have a : 0 ≤ (3 * (L : ℝ) + 3) / (3 * c - 2) := by positivity
    have b : 0 ≤ (6 * (L : ℝ) + 3) / c := by positivity
    have h1 : (3 * (L : ℝ) + 3) / (3 * c - 2) ≤ n := by linarith
    have h2 : (6 * (L : ℝ) + 3) / c ≤ n := by linarith
    rw [div_le_iff₀ h3] at h1
    rw [div_le_iff₀ hc0] at h2
    constructor <;> linarith
  obtain ⟨G, hG, hdeg, hedge⟩ := exists_sparse_saturated hL hn3
  have hfl : max (2 * L) ((2 * n + 3 * L) / 3) ≤ ⌊c * n⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_max, max_le_iff]
    refine ⟨by push_cast; linarith [hbig.2, (Nat.cast_nonneg L : (0:ℝ) ≤ L)], ?_⟩
    have h1 : (((2 * n + 3 * L) / 3 : ℕ) : ℝ) ≤ ((2 * n + 3 * L : ℕ) : ℝ) / 3 := Nat.cast_div_le
    push_cast at h1
    linarith [hbig.1]
  obtain ⟨M, hM, hMd, hsat, hle⟩ := satNumber_spec hG fun v => (hdeg v).trans hfl
  refine ⟨M.edgeFinset.card, hsat, ?_⟩
  have h1 := hlow n hnN M hM fun v =>
    le_trans (Nat.cast_le.2 (hMd v)) (Nat.floor_le (by positivity))
  have h2 : M.edgeFinset.card ≤ 2 * L * n + (3 * L).choose 2 := by
    have := Nat.mul_le_mul_left (2 * L) (Nat.sub_le n (3 * L))
    omega
  have h2' : (M.edgeFinset.card : ℝ) ≤ 2 * L * n + ((3 * L).choose 2 : ℕ) := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · linarith [le_max_left C (((3 * L).choose 2 : ℕ) : ℝ)]
  · linarith [le_max_right C (((3 * L).choose 2 : ℕ) : ℝ)]

/-! ## When the forbidden clique size varies: lower bounds -/

/-- The common-neighbor count: `d(v)(D + L - 1) ≥ L(n - 1)`. -/
lemma degree_count {L n D : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKSaturated (L + 2) G)
    (hD : ∀ v, G.degree v ≤ D) (v : Fin n) :
    L * (n - 1 - G.degree v) ≤ G.degree v * (D - 1) := by
  set Nv := univ.filter (G.Adj v) with hNv
  set W := univ \ insert v Nv with hW
  have hWc : W.card = n - 1 - G.degree v := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert v Nv))
    rw [card_insert_of_notMem (by simp [hNv]), card_univ, Fintype.card_fin, ← hW,
      hNv, ← degree_eq_card] at h1
    omega
  have h1 : ∀ w ∈ W, L ≤ (Nv.filter fun u => G.Adj u w).card := by
    intro w hw
    have hw' := (mem_sdiff.1 hw).2
    rw [mem_insert, not_or] at hw'
    have hnadj : ¬G.Adj v w := fun h => hw'.2 (mem_filter.2 ⟨mem_univ _, h⟩)
    obtain ⟨Q, hQ, hQadj⟩ := hG.common_clique (Ne.symm hw'.1) hnadj
    rw [← hQ.card_eq]
    refine card_le_card fun q hq => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (hQadj q hq).1⟩, ?_⟩
    exact (hQadj q hq).2.symm
  have h2 : ∀ u ∈ Nv, (W.filter fun w => G.Adj u w).card ≤ D - 1 := by
    intro u hu
    have hvu : G.Adj u v := (mem_filter.1 hu).2.symm
    have : (W.filter fun w => G.Adj u w) ⊆ (univ.filter (G.Adj u)).erase v := by
      intro w hw
      obtain ⟨hwW, hadj⟩ := mem_filter.1 hw
      refine mem_erase.2 ⟨fun h => ?_, mem_filter.2 ⟨mem_univ _, hadj⟩⟩
      exact (mem_sdiff.1 hwW).2 (h ▸ mem_insert_self _ _)
    refine (card_le_card this).trans ?_
    rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hvu⟩), ← degree_eq_card]
    exact Nat.sub_le_sub_right (hD u) 1
  have key : ∑ w ∈ W, (Nv.filter fun u => G.Adj u w).card
      = ∑ u ∈ Nv, (W.filter fun w => G.Adj u w).card := by
    simp only [card_filter]
    exact sum_comm
  have h3 := card_nsmul_le_sum W _ _ h1
  have h4 := sum_le_card_nsmul Nv _ _ h2
  rw [smul_eq_mul] at h3 h4
  rw [← hWc, mul_comm, degree_eq_card, ← hNv]
  omega

/-- In a saturated graph on `n ≥ k` vertices with all degrees at most `D`, every degree is at
least `(k-2)n/(3D)`, and `D ≥ k-2`. -/
lemma degree_lower {L n D : ℕ} (hL : 1 ≤ L) (hn : L + 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : IsKSaturated (L + 2) G) (hD : ∀ v, G.degree v ≤ D) :
    L ≤ D ∧ ∀ v, L * n ≤ 3 * D * G.degree v := by
  have hLD : L ≤ D := by
    have : ∃ u v : Fin n, u ≠ v ∧ ¬G.Adj u v := by
      by_contra h
      push Not at h
      obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
        (n := L + 2) (by simpa using hn)
      exact hG.1 T ⟨fun a _ b _ hab => h a b hab, hT⟩
    obtain ⟨u, v, huv, hn⟩ := this
    obtain ⟨Q, hQ, hQadj⟩ := hG.common_clique huv hn
    refine le_trans ?_ (hD u)
    rw [degree_eq_card, ← hQ.card_eq]
    exact card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, (hQadj q hq).1⟩
  refine ⟨hLD, fun v => ?_⟩
  have h1 := degree_count hG hD v
  have h2 : G.degree v < n := by
    simpa using G.degree_lt_card_verts v
  have hD1 : 1 ≤ D := le_trans hL hLD
  have h3 : L * (n - 1) ≤ G.degree v * (D + L - 1) := by
    have e1 : n - 1 = (n - 1 - G.degree v) + G.degree v := by omega
    have e2 : D + L - 1 = (D - 1) + L := by omega
    rw [e1, e2, mul_add, mul_add, mul_comm L (G.degree v)]
    omega
  have h4 : G.degree v * (D + L - 1) ≤ G.degree v * (2 * D) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 * (L * n) ≤ 3 * (L * (n - 1)) := by
    have : 2 * n ≤ 3 * (n - 1) := by omega
    calc 2 * (L * n) = L * (2 * n) := by ring
      _ ≤ L * (3 * (n - 1)) := Nat.mul_le_mul_left _ this
      _ = 3 * (L * (n - 1)) := by ring
  have h6 : 3 * D * G.degree v * 2 = 3 * (G.degree v * (2 * D)) := by ring
  omega

/-- Lower bound for the maximum degree: `(k-2)n ≤ 3D²`. -/
lemma sq_lower {L n D : ℕ} (hL : 1 ≤ L) (hn : L + 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : IsKSaturated (L + 2) G) (hD : ∀ v, G.degree v ≤ D) : L * n ≤ 3 * D ^ 2 := by
  have h := (degree_lower hL hn hG hD).2 ⟨0, by omega⟩
  have := Nat.mul_le_mul_left (3 * D) (hD ⟨0, by omega⟩)
  nlinarith

/-- Lower bound for the number of edges: `(k-2)n² ≤ 6 D e`. -/
lemma edges_lower_uniform {L n D : ℕ} (hL : 1 ≤ L) (hn : L + 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : IsKSaturated (L + 2) G) (hD : ∀ v, G.degree v ≤ D) :
    L * n ^ 2 ≤ 6 * D * G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ => (degree_lower hL hn hG hD).2 v
  rw [sum_const, card_univ, Fintype.card_fin, ← mul_sum, G.sum_degrees_eq_twice_card_edges,
    smul_eq_mul] at h
  calc L * n ^ 2 = n * (L * n) := by ring
    _ ≤ 3 * D * (2 * G.edgeFinset.card) := h
    _ = 6 * D * G.edgeFinset.card := by ring

/-! ## The complete multipartite graph -/

/-- For `1 ≤ r ≤ n` the Turán graph with `r` parts is `K_{r+1}`-saturated. -/
lemma turan_saturated {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    IsKSaturated (r + 1) (turanGraph n r) := by
  rw [isKSaturated_iff]
  refine ⟨turanGraph_cliqueFree hr, fun u v huv hna hfree => ?_⟩
  have huv' : u.val % r = v.val % r := by
    simpa [turanGraph] using hna
  let f : Fin r → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using h)
  set a : Fin r := ⟨u.val % r, Nat.mod_lt _ hr⟩ with ha
  set S := (univ.erase a).map ⟨f, hf⟩ with hS
  have hSmem : ∀ x ∈ S, x.val % r = x.val ∧ x.val ≠ u.val % r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    refine ⟨Nat.mod_eq_of_lt i.isLt, fun h => ?_⟩
    exact (mem_erase.1 hi).1 (Fin.ext h)
  have hSc : (turanGraph n r ⊔ edge u v).IsNClique (r - 1) S := by
    refine ⟨fun x hx y hy hxy => Or.inl ?_, by simp [hS, card_erase_of_mem]⟩
    have h1 := (hSmem x hx).1
    have h2 := (hSmem y hy).1
    show x.val % r ≠ y.val % r
    rw [h1, h2]
    exact fun h => hxy (Fin.ext h)
  have h1 : (turanGraph n r ⊔ edge u v).IsNClique (r - 1 + 1) (insert v S) := by
    refine hSc.insert fun x hx => Or.inl ?_
    show v.val % r ≠ x.val % r
    rw [(hSmem x hx).1, ← huv']
    exact (hSmem x hx).2.symm
  have h2 : (turanGraph n r ⊔ edge u v).IsNClique (r - 1 + 1 + 1) (insert u (insert v S)) := by
    refine h1.insert fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    · refine Or.inl ?_
      show u.val % r ≠ x.val % r
      rw [(hSmem x hx).1]
      exact (hSmem x hx).2.symm
  have e : r - 1 + 1 + 1 = r + 1 := by omega
  rw [e] at h2
  exact hfree _ h2

/-! ## An array of cliques -/

section Array

variable {m : ℕ}

/-- Circular distance in `ZMod m` is at most `d`. -/
def Close (d : ℕ) (x y : ZMod m) : Prop := ∃ t : ℤ, t.natAbs ≤ d ∧ x = y + t

/-- Circular distance one. -/
def Step (x y : ZMod m) : Prop := x = y + 1 ∨ y = x + 1

lemma Close.symm {d : ℕ} {x y : ZMod m} (h : Close d x y) : Close d y x := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨-t, by simpa, by push_cast; ring⟩

lemma close_self (d : ℕ) (x : ZMod m) : Close d x x := ⟨0, by simp, by simp⟩

lemma Step.symm {x y : ZMod m} (h : Step x y) : Step y x := Or.symm h

lemma Step.close {x y : ZMod m} (h : Step x y) : Close 1 x y := by
  rcases h with rfl | h
  · exact ⟨1, le_rfl, by simp⟩
  · exact ⟨-1, le_rfl, by rw [h]; push_cast; ring⟩

lemma Close.trans {d e : ℕ} {x y z : ZMod m} (h : Close d x y) (h' : Close e y z) :
    Close (d + e) x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s + t, by omega, by push_cast; ring⟩

lemma Close.mono {d e : ℕ} (hde : d ≤ e) {x y : ZMod m} (h : Close d x y) : Close e x y := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht.trans hde, h⟩

lemma natCast_ne_zero_of_lt {d : ℕ} (hd : 0 < d) (hdm : d < m) : ((d : ℕ) : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hd h) (by omega)

lemma one_ne_zero' (hm : 3 < m) : (1 : ZMod m) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (m := m) (d := 1) one_pos (by omega)

lemma two_ne_zero' (hm : 3 < m) : (2 : ZMod m) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (m := m) (d := 2) two_pos (by omega)

lemma three_ne_zero' (hm : 3 < m) : (3 : ZMod m) ≠ 0 := by
  simpa using natCast_ne_zero_of_lt (m := m) (d := 3) three_pos (by omega)

lemma Step.ne (hm : 3 < m) {x y : ZMod m} (h : Step x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h <;> exact one_ne_zero' hm (by linear_combination -h)

/-- Two neighbours of the same point are within distance two but never at distance one. -/
lemma step_step (hm : 3 < m) {x y z : ZMod m} (h1 : Step x y) (h2 : Step x z) :
    Close 2 y z ∧ ¬Step y z := by
  refine ⟨h1.symm.close.trans h2.close, fun h => ?_⟩
  have h01 := one_ne_zero' hm
  have h03 := three_ne_zero' hm
  have d : y - z = 0 ∨ y - z = 2 ∨ y - z = -2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (by linear_combination h2 - h1)
    · exact Or.inr (Or.inr (by linear_combination -h1 - h2))
    · exact Or.inr (Or.inl (by linear_combination h1 + h2))
    · exact Or.inl (by linear_combination h1 - h2)
  have e : y - z = 1 ∨ y - z = -1 :=
    h.imp (fun h => by linear_combination h) (fun h => by linear_combination -h)
  rcases d with d | d | d <;> rcases e with e | e
  · exact h01 (by linear_combination d - e)
  · exact h01 (by linear_combination e - d)
  · exact h01 (by linear_combination e - d)
  · exact h03 (by linear_combination e - d)
  · exact h03 (by linear_combination d - e)
  · exact h01 (by linear_combination d - e)

/-- An index is a pair of residues; its support is the set of its coordinates. -/
abbrev Idx (m : ℕ) := ZMod m × ZMod m

/-- Disjoint supports. -/
def Disj (p q : Idx m) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Edge of type 1: first distance at least three, second distance one. -/
def T1 (p q : Idx m) : Prop := Disj p q ∧ ¬Close 2 p.1 q.1 ∧ Step p.2 q.2

/-- Edge of type 2: first distance one, second distance at least three. -/
def T2 (p q : Idx m) : Prop := Disj p q ∧ Step p.1 q.1 ∧ ¬Close 2 p.2 q.2

lemma Disj.symm {p q : Idx m} (h : Disj p q) : Disj q p :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

lemma T1.symm {p q : Idx m} (h : T1 p q) : T1 q p :=
  ⟨h.1.symm, fun c => h.2.1 c.symm, h.2.2.symm⟩

lemma T2.symm {p q : Idx m} (h : T2 p q) : T2 q p :=
  ⟨h.1.symm, h.2.1.symm, fun c => h.2.2 c.symm⟩

/-- The auxiliary graph on indices. -/
def Aux (p q : Idx m) : Prop := T1 p q ∨ T2 p q

lemma Aux.symm {p q : Idx m} (h : Aux p q) : Aux q p := h.imp T1.symm T2.symm

lemma T1.not_T2 {p q : Idx m} (h : T1 p q) : ¬T2 p q :=
  fun h' => h.2.1 (h'.2.1.close.mono (by omega))

/-- The auxiliary graph is triangle-free. -/
lemma aux_triangle_free (hm : 3 < m) {p q s : Idx m} (hpq : Aux p q) (hps : Aux p s)
    (hqs : Aux q s) : False := by
  have k1 : ∀ p q s : Idx m, T1 p q → T1 p s → Aux q s → False := by
    intro p q s h1 h2 h
    obtain ⟨c, n⟩ := step_step hm h1.2.2 h2.2.2
    rcases h with h | h
    · exact n h.2.2
    · exact h.2.2 c
  have k2 : ∀ p q s : Idx m, T2 p q → T2 p s → Aux q s → False := by
    intro p q s h1 h2 h
    obtain ⟨c, n⟩ := step_step hm h1.2.1 h2.2.1
    rcases h with h | h
    · exact h.2.1 c
    · exact n h.2.1
  rcases hpq with a | a <;> rcases hps with b | b
  · exact k1 p q s a b hqs
  · rcases hqs with c | c
    · exact k1 q p s a.symm c (Or.inr b)
    · exact k2 s p q b.symm c.symm (Or.inl a)
  · rcases hqs with c | c
    · exact k1 s p q b.symm c.symm (Or.inr a)
    · exact k2 q p s a.symm c (Or.inl b)
  · exact k2 p q s a b hqs

/-- Vertices of the array: an index, a row and two residues mod three. -/
abbrev AV (m L : ℕ) := Idx m × Fin L × (ZMod 3 × ZMod 3)

variable {L : ℕ}

/-- The chosen orientation of the edges of the auxiliary graph. -/
noncomputable def Before [NeZero m] (p q : Idx m) : Prop :=
  Fintype.equivFin (Idx m) p < Fintype.equivFin (Idx m) q

/-- Rule (1): `v = u + 1` on equal rows and `v = u` otherwise. -/
def Rule (i j : Fin L) (u v : ZMod 3) : Prop := v = u + if i = j then 1 else 0

/-- Rule (1) on an edge directed from `x` to `y`, in the coordinate of its type. -/
def Directed (x y : AV m L) : Prop :=
  (T1 x.1 y.1 ∧ Rule x.2.1 y.2.1 x.2.2.1 y.2.2.1) ∨
    (T2 x.1 y.1 ∧ Rule x.2.1 y.2.1 x.2.2.2 y.2.2.2)

/-- Adjacency in the array. -/
def ARel [NeZero m] (x y : AV m L) : Prop :=
  (x.1 = y.1 ∧ x.2.1 ≠ y.2.1) ∨ (Before x.1 y.1 ∧ Directed x y)

/-- The array graph. -/
def arrayGraph (m L : ℕ) [NeZero m] : SimpleGraph (AV m L) := SimpleGraph.fromRel ARel

lemma Directed.aux {x y : AV m L} (h : Directed x y) : Aux x.1 y.1 := h.imp And.left And.left

lemma aux_irrefl {p : Idx m} : ¬Aux p p := by
  rintro (h | h) <;> exact h.1.1 rfl

variable [NeZero m]

lemma adj_same {x y : AV m L} (h : x.1 = y.1) :
    (arrayGraph m L).Adj x y ↔ x.2.1 ≠ y.2.1 := by
  have hn : ¬Aux x.1 y.1 := by rw [h]; exact aux_irrefl
  have hn' : ¬Aux y.1 x.1 := fun a => hn a.symm
  unfold arrayGraph
  rw [fromRel_adj]
  constructor
  · rintro ⟨-, (⟨-, h⟩ | ⟨-, h⟩) | (⟨-, h⟩ | ⟨-, h⟩)⟩
    · exact h
    · exact absurd h.aux hn
    · exact h.symm
    · exact absurd h.aux hn'
  · intro hr
    exact ⟨fun e => hr (by rw [e]), Or.inl (Or.inl ⟨h, hr⟩)⟩

lemma adj_diff {x y : AV m L} (h : x.1 ≠ y.1) :
    (arrayGraph m L).Adj x y ↔
      (Before x.1 y.1 ∧ Directed x y) ∨ (Before y.1 x.1 ∧ Directed y x) := by
  unfold arrayGraph ARel
  rw [fromRel_adj]
  constructor
  · rintro ⟨-, (⟨e, -⟩ | h') | (⟨e, -⟩ | h')⟩
    exacts [absurd e h, Or.inl h', absurd e.symm h, Or.inr h']
  · intro h'
    exact ⟨fun e => h (by rw [e]), h'.imp Or.inr Or.inr⟩

lemma adj_aux {x y : AV m L} (h : x.1 ≠ y.1) (hadj : (arrayGraph m L).Adj x y) :
    Aux x.1 y.1 := by
  rcases (adj_diff h).1 hadj with ⟨-, h⟩ | ⟨-, h⟩
  exacts [h.aux, h.aux.symm]

omit [NeZero m] in
/-- Along one directed edge, two rows cannot occur at both ends. -/
lemma rows_clash {p q : Idx m} {i j : Fin L} (hij : i ≠ j)
    {a a' b b' : ZMod 3 × ZMod 3} (h1 : Directed (p, i, a) (q, i, b))
    (h2 : Directed (p, i, a) (q, j, b')) (h3 : Directed (p, j, a') (q, i, b))
    (h4 : Directed (p, j, a') (q, j, b')) : False := by
  have key : ∀ u u' v v' : ZMod 3, Rule i i u v → Rule i j u v' → Rule j i u' v →
      Rule j j u' v' → False := by
    intro u u' v v' e1 e2 e3 e4
    simp only [Rule, ite_true, ite_eq_right hij, ite_eq_right hij.symm, add_zero] at e1 e2 e3 e4
    have : (2 : ZMod 3) = 0 := by linear_combination -e1 + e2 + e3 - e4
    exact absurd this (by decide)
  rcases h1 with ⟨t, e1⟩ | ⟨t, e1⟩
  · have n : ¬T2 p q := t.not_T2
    exact key _ _ _ _ e1 (h2.resolve_right fun h => n h.1).2 (h3.resolve_right fun h => n h.1).2
      (h4.resolve_right fun h => n h.1).2
  · have n : ¬T1 p q := fun t' => t'.not_T2 t
    exact key _ _ _ _ e1 (h2.resolve_left fun h => n h.1).2 (h3.resolve_left fun h => n h.1).2
      (h4.resolve_left fun h => n h.1).2

/-- A clique of the array graph has at most `L + 1` vertices. -/
lemma array_clique_card (hm : 3 < m) {s : Finset (AV m L)}
    (hs : (arrayGraph m L).IsClique (s : Set (AV m L))) : s.card ≤ L + 1 := by
  have row_inj : ∀ p, Set.InjOn (fun x : AV m L => x.2.1) (s.filter fun x => x.1 = p) := by
    intro p x hx y hy h
    obtain ⟨hx, hxp⟩ := mem_filter.1 hx
    obtain ⟨hy, hyp⟩ := mem_filter.1 hy
    by_contra hne
    exact (adj_same (hxp.trans hyp.symm)).1 (hs hx hy hne) h
  have rows : ∀ p, ((s.filter fun x => x.1 = p).image fun x => x.2.1).card
      = (s.filter fun x => x.1 = p).card := fun p => card_image_of_injOn (row_inj p)
  have rows_le : ∀ t : Finset (Fin L), t.card ≤ L := fun t => by
    simpa using card_le_univ t
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  by_cases h1 : ∀ y ∈ s, y.1 = x.1
  · have : s.filter (fun y => y.1 = x.1) = s := filter_true_of_mem h1
    have h2 := rows x.1
    rw [this] at h2
    have := rows_le (s.image fun x => x.2.1)
    omega
  push Not at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have hxy : x.1 ≠ y.1 := hyx.symm
  have haux : Aux x.1 y.1 := adj_aux hxy (hs hx hy fun e => hxy (by rw [e]))
  have two : ∀ z ∈ s, z.1 = x.1 ∨ z.1 = y.1 := by
    intro z hz
    by_contra h
    rw [not_or] at h
    exact aux_triangle_free hm haux
      (adj_aux (Ne.symm h.1) (hs hx hz fun e => h.1 (by rw [e])))
      (adj_aux (Ne.symm h.2) (hs hy hz fun e => h.2 (by rw [e])))
  set A := s.filter fun z => z.1 = x.1 with hA
  set B := s.filter fun z => z.1 = y.1 with hB
  have hsAB : s ⊆ A ∪ B := by
    intro z hz
    rcases two z hz with h | h
    exacts [mem_union_left _ (mem_filter.2 ⟨hz, h⟩), mem_union_right _ (mem_filter.2 ⟨hz, h⟩)]
  have cross : ∀ u ∈ A, ∀ v ∈ B, (Before x.1 y.1 ∧ Directed u v) ∨
      (Before y.1 x.1 ∧ Directed v u) := by
    intro u hu v hv
    obtain ⟨hu, hux⟩ := mem_filter.1 hu
    obtain ⟨hv, hvy⟩ := mem_filter.1 hv
    have hne : u.1 ≠ v.1 := by rw [hux, hvy]; exact hxy
    have := (adj_diff hne).1 (hs hu hv fun e => hne (by rw [e]))
    rwa [hux, hvy] at this
  have hinter : ((A.image fun x => x.2.1) ∩ (B.image fun x => x.2.1)).card ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    rw [mem_inter, mem_image, mem_image] at hi hj
    obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbi⟩⟩ := hi
    obtain ⟨⟨a', ha', rfl⟩, ⟨b', hb', hbj⟩⟩ := hj
    have hax := (mem_filter.1 ha).2
    have hax' := (mem_filter.1 ha').2
    have hby := (mem_filter.1 hb).2
    have hby' := (mem_filter.1 hb').2
    have ea : a = (x.1, a.2.1, a.2.2) := by rw [← hax]
    have ea' : a' = (x.1, a'.2.1, a'.2.2) := by rw [← hax']
    have eb : b = (y.1, a.2.1, b.2.2) := by rw [← hby, ← hbi]
    have eb' : b' = (y.1, a'.2.1, b'.2.2) := by rw [← hby', ← hbj]
    have nb : Before x.1 y.1 → ¬Before y.1 x.1 := fun h h' => lt_asymm h h'
    rcases cross a ha b hb with ⟨o, -⟩ | ⟨o, -⟩
    · have d : ∀ u ∈ A, ∀ v ∈ B, Directed u v := fun u hu v hv =>
        ((cross u hu v hv).resolve_right fun h => nb o h.1).2
      have h1 := d a ha b hb
      have h2 := d a ha b' hb'
      have h3 := d a' ha' b hb
      have h4 := d a' ha' b' hb'
      rw [ea, eb] at h1
      rw [ea, eb'] at h2
      rw [ea', eb] at h3
      rw [ea', eb'] at h4
      exact rows_clash hij h1 h2 h3 h4
    · have d : ∀ u ∈ A, ∀ v ∈ B, Directed v u := fun u hu v hv =>
        ((cross u hu v hv).resolve_left fun h => nb h.1 o).2
      have h1 := d a ha b hb
      have h2 := d a' ha' b hb
      have h3 := d a ha b' hb'
      have h4 := d a' ha' b' hb'
      rw [ea, eb] at h1
      rw [ea', eb] at h2
      rw [ea, eb'] at h3
      rw [ea', eb'] at h4
      exact rows_clash hij h1 h2 h3 h4
  have e1 := card_union_add_card_inter (A.image fun x => x.2.1) (B.image fun x => x.2.1)
  have e2 := rows_le ((A.image fun x => x.2.1) ∪ (B.image fun x => x.2.1))
  have e3 : A.card = (A.image fun x => x.2.1).card := (rows x.1).symm
  have e4 : B.card = (B.image fun x => x.2.1).card := (rows y.1).symm
  have e5 := (card_le_card hsAB).trans (card_union_le _ _)
  omega

/-- At most seven residues are at distance at most `3` from a given residue. -/
lemma card_close (a : ZMod m) : (univ.filter fun x => Close 3 x a).card ≤ 7 := by
  have : (univ.filter fun x => Close 3 x a) ⊆
      (Icc (-3 : ℤ) 3).image (fun t : ℤ => a + t) := by
    intro x hx
    obtain ⟨t, ht, h⟩ := (mem_filter.1 hx).2
    exact mem_image.2 ⟨t, mem_Icc.2 (by omega), h.symm⟩
  refine (card_le_card this).trans (card_image_le.trans ?_)
  simp

lemma card_close_two (a b : ZMod m) :
    (univ.filter fun x => Close 3 x a ∨ Close 3 x b).card ≤ 14 := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have := card_close a
  have := card_close b
  omega

end Array

/-! ## Filling out the order -/

/-- The graph built from the array, for `k = L+2` and any `m > 3` with `9 L m² ≤ n` and
`252 L m + 14(n/m + 1) ≤ D`: saturated on `n` vertices, maximum degree at most `D` and at most
`252 L m n` edges. -/
theorem exists_array_saturated {L n D m : ℕ} [NeZero m] (hm : 3 < m)
    (hfit : 9 * L * m ^ 2 ≤ n) (hD : 252 * L * m + 14 * (n / m + 1) ≤ D) :
    ∃ G : SimpleGraph (Fin n), IsKSaturated (L + 2) G ∧ (∀ v, G.degree v ≤ D) ∧
      G.edgeFinset.card ≤ 252 * L * m * n := by
  have hcardA : Fintype.card (AV m L) = 9 * L * m ^ 2 := by
    simp [ZMod.card]
    ring
  set t := n - 9 * L * m ^ 2 with ht
  let grp : Fin t → ZMod m := fun j => (j.val : ZMod m)
  let B : SimpleGraph (AV m L ⊕ Fin t) :=
    SimpleGraph.fromRel fun a b => match a, b with
      | Sum.inl x, Sum.inl y => (arrayGraph m L).Adj x y
      | Sum.inl x, Sum.inr j => x.1.1 = grp j ∨ x.1.2 = grp j
      | _, _ => False
  have Bll : ∀ x y, B.Adj (Sum.inl x) (Sum.inl y) ↔ (arrayGraph m L).Adj x y := by
    intro x y
    simp only [B, fromRel_adj, ne_eq, Sum.inl.injEq]
    exact ⟨fun h => h.2.elim id Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩
  have Blr : ∀ x j, B.Adj (Sum.inl x) (Sum.inr j) ↔ (x.1.1 = grp j ∨ x.1.2 = grp j) := by
    intro x j
    simp [B]
  have Brr : ∀ i j, ¬B.Adj (Sum.inr i) (Sum.inr j) := by
    intro i j
    simp [B]
  -- an `L`-clique at the index `z`
  have mk : ∀ (z : Idx m) (u : Fin L → ZMod 3 × ZMod 3),
      ∃ S : Finset (AV m L ⊕ Fin t), B.IsNClique L S ∧
        ∀ s ∈ S, ∃ l, s = Sum.inl (z, l, u l) := by
    intro z u
    let f : Fin L → AV m L ⊕ Fin t := fun l => Sum.inl (z, l, u l)
    have hf : Function.Injective f := fun a b h => (Prod.mk.injEq _ _ _ _ ▸
      (Prod.mk.injEq _ _ _ _ ▸ Sum.inl.inj h).2).1
    refine ⟨univ.map ⟨f, hf⟩, ⟨fun a ha b hb hab => ?_, by simp⟩, fun s hs => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := mem_map.1 hb
      have h1 : ((z, i, u i) : AV m L).1 = ((z, j, u j) : AV m L).1 := rfl
      refine (Bll _ _).2 ((adj_same h1).2 fun h => hab ?_)
      change i = j at h
      rw [h]
    · obtain ⟨l, -, rfl⟩ := mem_map.1 hs
      exact ⟨l, rfl⟩
  have hfree : B.CliqueFree (L + 2) := by
    intro T hT
    set S := T.toLeft with hS
    have hSc : (arrayGraph m L).IsClique (S : Set (AV m L)) := by
      intro p hp q hq hpq
      rw [mem_coe, hS, mem_toLeft] at hp hq
      exact (Bll p q).1 (hT.isClique hp hq (by simpa using hpq))
    have hcard : S.card + T.toRight.card = L + 2 := by
      rw [hS, card_toLeft_add_card_toRight, hT.card_eq]
    by_cases h : ∃ j, Sum.inr j ∈ T
    · obtain ⟨j, hj⟩ := h
      have h1 : T.toRight.card ≤ 1 := card_le_one.2 fun a ha b hb => by
        rw [mem_toRight] at ha hb
        by_contra hab
        exact Brr a b (hT.isClique ha hb (by simpa using hab))
      have hsupp : ∀ x ∈ S, x.1.1 = grp j ∨ x.1.2 = grp j := by
        intro x hx
        rw [hS, mem_toLeft] at hx
        exact (Blr x j).1 (hT.isClique hx hj (by simp))
      have hone : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 := by
        intro x hx y hy
        by_contra hne
        have haux := adj_aux hne (hSc hx hy fun e => hne (by rw [e]))
        have hdisj : Disj x.1 y.1 := haux.elim And.left And.left
        rcases hsupp x hx with a | a <;> rcases hsupp y hy with b | b
        exacts [hdisj.1 (a.trans b.symm), hdisj.2.1 (a.trans b.symm),
          hdisj.2.2.1 (a.trans b.symm), hdisj.2.2.2 (a.trans b.symm)]
      have h2 : S.card ≤ L := by
        have hinj : Set.InjOn (fun x : AV m L => x.2.1) S := by
          intro x hx y hy h
          by_contra hne
          exact (adj_same (hone x hx y hy)).1 (hSc hx hy hne) h
        have := card_le_univ (S.image fun x : AV m L => x.2.1)
        rw [card_image_of_injOn hinj] at this
        simpa using this
      omega
    · push Not at h
      have h1 : T.toRight = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj
        exact h j (mem_toRight.1 hj)
      have := array_clique_card hm hSc
      rw [h1, card_empty] at hcard
      omega
  obtain ⟨G, hBG, hG⟩ := Finite.exists_le_maximal
    (p := fun H : SimpleGraph (AV m L ⊕ Fin t) => H.CliqueFree (L + 2)) hfree
  have hGfree : G.CliqueFree (L + 2) := hG.1
  have nrr : ∀ i j, ¬G.Adj (Sum.inr i) (Sum.inr j) := by
    intro i j
    obtain ⟨S, hS, hmem⟩ := mk (grp i, grp j) fun _ => 0
    refine not_adj_of_common_clique hBG hGfree hS ?_ ?_ <;>
      intro s hs <;> obtain ⟨l, rfl⟩ := hmem s hs
    · exact ((Blr _ i).2 (Or.inl rfl)).symm
    · exact ((Blr _ j).2 (Or.inr rfl)).symm
  -- shifting a residue by one while avoiding another
  have shift : ∀ b a : ZMod m, ∃ b', Step b' b ∧ b' ≠ a := by
    intro b a
    by_cases h : b + 1 = a
    · refine ⟨b - 1, Or.inr (by ring), fun h' => two_ne_zero' hm ?_⟩
      linear_combination h - h'
    · exact ⟨b + 1, Or.inl rfl, h⟩
  have cons : ∀ (z p : Idx m) (i l : Fin L) (v : ZMod 3 × ZMod 3),
      (T1 z p ∨ T2 z p) → ∀ u : ZMod 3 × ZMod 3,
      (T1 z p → u.1 = if Before z p then v.1 - (if l = i then 1 else 0)
        else v.1 + (if i = l then 1 else 0)) →
      (T2 z p → u.2 = if Before z p then v.2 - (if l = i then 1 else 0)
        else v.2 + (if i = l then 1 else 0)) →
      (arrayGraph m L).Adj (z, l, u) (p, i, v) := by
    intro z p i l v hzp u h1 h2
    have hne : z ≠ p := by
      rintro rfl
      exact aux_irrefl hzp
    refine (adj_diff hne).2 ?_
    by_cases ho : Before z p
    · refine Or.inl ⟨ho, ?_⟩
      rcases hzp with h | h
      · refine Or.inl ⟨h, ?_⟩
        have := h1 h
        rw [ite_eq_left ho] at this
        change v.1 = u.1 + _
        rw [this]; ring
      · refine Or.inr ⟨h, ?_⟩
        have := h2 h
        rw [ite_eq_left ho] at this
        change v.2 = u.2 + _
        rw [this]; ring
    · have ho' : Before p z := by
        have : Fintype.equivFin (Idx m) z ≠ Fintype.equivFin (Idx m) p :=
          fun e => hne ((Fintype.equivFin (Idx m)).injective e)
        exact lt_of_le_of_ne (not_lt.1 ho) this.symm
      refine Or.inr ⟨ho', ?_⟩
      rcases hzp with h | h
      · refine Or.inl ⟨h.symm, ?_⟩
        have := h1 h
        rwa [ite_eq_right ho] at this
      · refine Or.inr ⟨h.symm, ?_⟩
        have := h2 h
        rwa [ite_eq_right ho] at this
  -- added vertex and array vertex
  have nlr : ∀ (x : AV m L) j, G.Adj (Sum.inl x) (Sum.inr j) →
      Close 3 (grp j) x.1.1 ∨ Close 3 (grp j) x.1.2 := by
    rintro ⟨⟨a, b⟩, i, v⟩ j hadj
    by_contra h
    rw [not_or] at h
    obtain ⟨b', hb', hba⟩ := shift b a
    set z : Idx m := (grp j, b') with hz
    have hT : T1 z (a, b) := by
      refine ⟨⟨fun e => h.1 ?_, fun e => h.2 ?_, hba, hb'.ne hm⟩, fun c => h.1 (c.mono (by omega)),
        hb'⟩
      · change grp j = a at e
        rw [e]; exact close_self _ _
      · change grp j = b at e
        rw [e]; exact close_self _ _
    obtain ⟨S, hS, hmem⟩ := mk z fun l =>
      (if Before z (a, b) then v.1 - (if l = i then 1 else 0)
        else v.1 + (if i = l then 1 else 0), 0)
    refine not_adj_of_common_clique hBG hGfree hS ?_ ?_ hadj <;>
      intro s hs <;> obtain ⟨l, rfl⟩ := hmem s hs
    · exact ((Bll _ _).2 (cons z (a, b) i l v (Or.inl hT) _ (fun _ => rfl)
        fun h2 => absurd h2 (hT.not_T2))).symm
    · exact ((Blr _ j).2 (Or.inl rfl)).symm
  -- two array vertices
  have nll : ∀ x y : AV m L, G.Adj (Sum.inl x) (Sum.inl y) →
      (Close 3 y.1.1 x.1.1 ∨ Close 3 y.1.1 x.1.2) ∨
        (Close 3 y.1.2 x.1.1 ∨ Close 3 y.1.2 x.1.2) := by
    rintro ⟨⟨a, b⟩, i, v⟩ ⟨⟨c, d⟩, i', v'⟩ hadj
    by_contra h
    simp only [not_or] at h
    obtain ⟨⟨hca, hcb⟩, hda, hdb⟩ := h
    obtain ⟨c', hc', hcd⟩ := shift c d
    obtain ⟨b', hb', hba⟩ := shift b a
    set z : Idx m := (c', b') with hz
    have far : ∀ x x' y : ZMod m, Step x' x → ¬Close 3 x y → ¬Close 2 x' y := by
      intro x x' y hs hn hc
      exact hn ((hs.symm.close.trans hc))
    have ne_of : ∀ x x' y : ZMod m, Step x' x → ¬Close 3 x y → x' ≠ y := by
      intro x x' y hs hn e
      exact far x x' y hs hn (e ▸ close_self _ _)
    have h1 : T1 z (a, b) := by
      refine ⟨⟨ne_of c c' a hc' hca, ne_of c c' b hc' hcb, hba, hb'.ne hm⟩,
        far c c' a hc' hca, hb'⟩
    have h2 : T2 z (c, d) := by
      refine ⟨⟨hc'.ne hm, hcd, ne_of b b' c hb' (fun e => hcb e.symm),
        ne_of b b' d hb' (fun e => hdb e.symm)⟩, hc', far b b' d hb' (fun e => hdb e.symm)⟩
    obtain ⟨S, hS, hmem⟩ := mk z fun l =>
      (if Before z (a, b) then v.1 - (if l = i then 1 else 0)
          else v.1 + (if i = l then 1 else 0),
        if Before z (c, d) then v'.2 - (if l = i' then 1 else 0)
          else v'.2 + (if i' = l then 1 else 0))
    refine not_adj_of_common_clique hBG hGfree hS ?_ ?_ hadj <;>
      intro s hs <;> obtain ⟨l, rfl⟩ := hmem s hs
    · exact ((Bll _ _).2 (cons z (a, b) i l v (Or.inl h1) _ (fun _ => rfl)
        fun h => absurd h (h1.not_T2))).symm
    · exact ((Bll _ _).2 (cons z (c, d) i' l v' (Or.inr h2) _
        (fun h => absurd h2 (h.not_T2)) fun _ => rfl)).symm
  -- counting
  have per_index : ∀ P : Finset (Idx m),
      (univ.filter fun x : AV m L => x.1 ∈ P).card = 9 * L * P.card := by
    intro P
    have : (univ.filter fun x : AV m L => x.1 ∈ P) = P ×ˢ univ := by
      ext x
      simp
    rw [this, card_product]
    simp
    ring
  have degr : ∀ j, G.degree (Sum.inr j) ≤ 126 * L * m := by
    intro j
    rw [degree_eq_card]
    set P : Finset (Idx m) := univ.filter (fun a => Close 3 a (grp j)) ×ˢ univ ∪
      univ ×ˢ univ.filter (fun a => Close 3 a (grp j)) with hP
    have : univ.filter (G.Adj (Sum.inr j)) ⊆
        (univ.filter fun x : AV m L => x.1 ∈ P).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      rintro (x | i) h
      · have h := nlr x j (mem_filter.1 h).2.symm
        refine mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [hP, mem_union, mem_product, mem_product]
        rcases h with h | h
        · exact Or.inl ⟨mem_filter.2 ⟨mem_univ _, h.symm⟩, mem_univ _⟩
        · exact Or.inr ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
      · exact absurd (mem_filter.1 h).2 (nrr j i)
    refine (card_le_card this).trans ?_
    rw [card_map, per_index]
    have hPc : P.card ≤ 14 * m := by
      refine (card_union_le _ _).trans ?_
      rw [card_product, card_product, card_univ, ZMod.card]
      have := card_close (grp j)
      nlinarith
    calc 9 * L * P.card ≤ 9 * L * (14 * m) := Nat.mul_le_mul_left _ hPc
      _ = 126 * L * m := by ring
  -- array neighbours and added neighbours of an array vertex
  have inlA : ∀ x : AV m L,
      (univ.filter fun y => G.Adj (Sum.inl x) (Sum.inl y)).card ≤ 252 * L * m := by
    intro x
    set Q := univ.filter (fun c => Close 3 c x.1.1 ∨ Close 3 c x.1.2) with hQ
    set P : Finset (Idx m) := Q ×ˢ univ ∪ univ ×ˢ Q with hP
    have : (univ.filter fun y => G.Adj (Sum.inl x) (Sum.inl y)) ⊆
        univ.filter fun y : AV m L => y.1 ∈ P := by
      intro y hy
      have h := nll x y (mem_filter.1 hy).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hP, mem_union, mem_product, mem_product]
      rcases h with h | h
      · exact Or.inl ⟨mem_filter.2 ⟨mem_univ _, h⟩, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩
    refine (card_le_card this).trans ?_
    rw [per_index]
    have hPc : P.card ≤ 28 * m := by
      refine (card_union_le _ _).trans ?_
      rw [card_product, card_product, card_univ, ZMod.card]
      have : Q.card ≤ 14 := card_close_two _ _
      nlinarith
    calc 9 * L * P.card ≤ 9 * L * (28 * m) := Nat.mul_le_mul_left _ hPc
      _ = 252 * L * m := by ring
  have inlB : ∀ x : AV m L,
      (univ.filter fun j => G.Adj (Sum.inl x) (Sum.inr j)).card ≤ 14 * (n / m + 1) := by
    intro x
    set Q := univ.filter (fun c => Close 3 c x.1.1 ∨ Close 3 c x.1.2) with hQ
    have : (univ.filter fun j => G.Adj (Sum.inl x) (Sum.inr j)) ⊆
        Q.biUnion fun c => univ.filter fun j : Fin t => j.val % m = c.val := by
      intro j hj
      have h := nlr x j (mem_filter.1 hj).2
      refine mem_biUnion.2 ⟨grp j, mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      exact (ZMod.val_natCast m j.val).symm
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    have h1 : ∀ c ∈ Q, (univ.filter fun j : Fin t => j.val % m = c.val).card ≤ n / m + 1 := by
      intro c _
      refine (card_filter_mod_le t m c.val).trans ?_
      exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_close_two _ _)
  have split : ∀ x : AV m L, G.degree (Sum.inl x)
      = (univ.filter fun y => G.Adj (Sum.inl x) (Sum.inl y)).card
        + (univ.filter fun j => G.Adj (Sum.inl x) (Sum.inr j)).card := by
    intro x
    rw [degree_eq_card, ← card_toLeft_add_card_toRight]
    congr 2 <;> ext <;> simp
  have degl : ∀ x, G.degree (Sum.inl x) ≤ D := by
    intro x
    rw [split]
    exact le_trans (Nat.add_le_add (inlA x) (inlB x)) hD
  have hdr : ∀ j, G.degree (Sum.inr j) ≤ D := fun j => by
    refine (degr j).trans (le_trans ?_ hD)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      (Nat.le_add_right _ _)
  have hedges : G.edgeFinset.card ≤ 252 * L * m * n := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    have hsr : ∑ j, G.degree (Sum.inr j) ≤ t * (126 * L * m) := by
      refine (sum_le_card_nsmul _ _ _ fun j _ => degr j).trans (le_of_eq ?_)
      simp
    have hsl : ∑ x, G.degree (Sum.inl x)
        ≤ 9 * L * m ^ 2 * (252 * L * m) + t * (126 * L * m) := by
      rw [sum_congr rfl fun x _ => split x, sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · refine (sum_le_card_nsmul _ _ _ fun x _ => inlA x).trans (le_of_eq ?_)
        rw [smul_eq_mul, card_univ, hcardA]
      · have key : ∑ x : AV m L, (univ.filter fun j => G.Adj (Sum.inl x) (Sum.inr j)).card
            = ∑ j : Fin t, (univ.filter fun x => G.Adj (Sum.inl x) (Sum.inr j)).card := by
          simp only [card_filter]
          exact sum_comm
        rw [key]
        refine (sum_le_card_nsmul _ _ (126 * L * m) fun j _ => ?_).trans
          (le_of_eq (by simp))
        refine le_trans ?_ (degr j)
        rw [degree_eq_card]
        refine card_le_card_of_injOn Sum.inl (fun x hx => ?_) Sum.inl_injective.injOn
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.symm⟩
    have htn : t + 9 * L * m ^ 2 = n := by omega
    have h1 := Nat.mul_le_mul_right (252 * L * m) hfit
    have h2 : 9 * L * m ^ 2 * (252 * L * m) + t * (126 * L * m) + t * (126 * L * m)
        ≤ 2 * (252 * L * m * n) := by
      rw [← htn]
      nlinarith [Nat.zero_le (L * m * t), Nat.zero_le (L * L * m ^ 3)]
    omega
  refine exists_fin_copy (V := AV m L ⊕ Fin t) (by
    rw [Fintype.card_sum, hcardA, Fintype.card_fin]; omega) G hG (fun v => ?_) hedges
  rcases v with x | j
  exacts [degl x, hdr j]

/-- The construction with the parameters of the note. -/
lemma exists_saturated_of_degree {L n D : ℕ} (hL : 1 ≤ L) (hD : 200 * Real.sqrt (L * n) ≤ D)
    (hDn : D + 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsKSaturated (L + 2) G ∧ (∀ v, G.degree v ≤ D) ∧
      (G.edgeFinset.card : ℝ) ≤ 30000 * ((L : ℝ) * (n : ℝ) ^ 2 / D) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hDn' : (D : ℝ) + 1 ≤ n := by exact_mod_cast hDn
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    linarith
  have hLn : (1 : ℝ) ≤ (L : ℝ) * n := one_le_mul_of_one_le_of_one_le hLr hn1
  have hsq : 1 ≤ Real.sqrt (L * n) := Real.one_le_sqrt.2 hLn
  have hD200 : (200 : ℝ) ≤ D := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hD2 : 40000 * ((L : ℝ) * n) ≤ (D : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hD 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    norm_num at h
    exact h
  set m := ⌈(56 : ℝ) * n / D⌉₊ with hm
  have hmlo : (56 : ℝ) * n / D ≤ m := Nat.le_ceil _
  have hmhi : (m : ℝ) ≤ 57 * n / D := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 56 * n / D by positivity)
    have h2 : (1 : ℝ) ≤ n / D := by
      rw [le_div_iff₀ hD0]; linarith
    have e : (57 : ℝ) * n / D = 56 * n / D + n / D := by ring
    rw [← hm] at h1
    linarith
  have hm56 : 56 < m := by
    have : (56 : ℝ) < 56 * n / D := by
      rw [lt_div_iff₀ hD0]; linarith
    exact_mod_cast this.trans_le hmlo
  have : NeZero m := ⟨by omega⟩
  have hmD : (m : ℝ) * D ≤ 57 * n := by rwa [le_div_iff₀ hD0] at hmhi
  have hfit : 9 * L * m ^ 2 ≤ n := by
    have h1 := pow_le_pow_left₀ (by positivity) hmD 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 9 * L by positivity)
    have h3 : (9 * (L : ℝ) * m ^ 2) * D ^ 2 ≤ (n : ℝ) * D ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ n by positivity)
      have h5 : (0 : ℝ) ≤ L * n ^ 2 := by positivity
      nlinarith
    have h6 := le_of_mul_le_mul_right h3 (by positivity)
    exact_mod_cast h6
  have hdeg : 252 * L * m + 14 * (n / m + 1) ≤ D := by
    have h1 : (252 : ℝ) * L * m ≤ D / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hmD (show (0 : ℝ) ≤ 252 * L by positivity)
      have h3 : (252 * (L : ℝ) * m) * D ≤ (D / 2) * D := by nlinarith
      exact le_of_mul_le_mul_right h3 hD0
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h4 : ((n / m : ℕ) : ℝ) ≤ D / 56 := by
      refine (Nat.cast_div_le).trans ?_
      rw [div_le_iff₀ hm0]
      rw [div_le_iff₀ hD0] at hmlo
      linarith
    have : (252 : ℝ) * L * m + 14 * (((n / m : ℕ) : ℝ) + 1) ≤ D := by linarith
    exact_mod_cast this
  obtain ⟨G, hG, hd, he⟩ := exists_array_saturated (m := m) (by omega) hfit hdeg
  refine ⟨G, hG, hd, ?_⟩
  have he' : (G.edgeFinset.card : ℝ) ≤ 252 * L * m * n := by exact_mod_cast he
  refine he'.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hmhi (show (0 : ℝ) ≤ 252 * L * n by positivity)
  have h2 : (0 : ℝ) ≤ L * n ^ 2 / D := by positivity
  have e : 252 * (L : ℝ) * n * (57 * n / D) = 14364 * (L * n ^ 2 / D) := by ring
  nlinarith

/-! ## The uniform theorem -/

/-- `M_k(n)`: the smallest maximum degree of a `K_k`-saturated graph on `n` vertices. -/
noncomputable def minMaxDegree (k n : ℕ) : ℕ :=
  sInf {D | ∃ G : SimpleGraph (Fin n), IsKSaturated k G ∧ ∀ v, G.degree v ≤ D}

/-- `√((k-2)n/3) ≤ M_k(n) ≤ 201√((k-2)n)` for all `3 ≤ k ≤ n`. -/
theorem minMaxDegree_bounds {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    Real.sqrt (((k : ℝ) - 2) * n / 3) ≤ minMaxDegree k n ∧
      (minMaxDegree k n : ℝ) ≤ 201 * Real.sqrt (((k : ℝ) - 2) * n) := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 2 := ⟨k - 2, by omega⟩
  have hL : 1 ≤ L := by omega
  have hcast : ((L + 2 : ℕ) : ℝ) - 2 = L := by push_cast; ring
  rw [hcast]
  have hLn : (1 : ℝ) ≤ (L : ℝ) * n := by
    exact_mod_cast Nat.mul_le_mul hL (show 1 ≤ n by omega)
  have hsq : 1 ≤ Real.sqrt (L * n) := Real.one_le_sqrt.2 hLn
  set S := {D | ∃ G : SimpleGraph (Fin n), IsKSaturated (L + 2) G ∧ ∀ v, G.degree v ≤ D}
    with hS
  -- the complete multipartite graph
  have hturan : n - 1 ∈ S := by
    refine ⟨turanGraph n (L + 1), turan_saturated (by omega) (by omega), fun v => ?_⟩
    have h : (turanGraph n (L + 1)).degree v < Fintype.card (Fin n) := by
      convert (turanGraph n (L + 1)).degree_lt_card_verts v
    rw [Fintype.card_fin] at h
    exact Nat.le_sub_one_of_lt (by convert h)
  have hmem : minMaxDegree (L + 2) n ∈ S := Nat.sInf_mem ⟨_, hturan⟩
  have hupper : ∀ D ∈ S, minMaxDegree (L + 2) n ≤ D := fun D hD => Nat.sInf_le hD
  constructor
  · obtain ⟨G, hG, hd⟩ := hmem
    have h := sq_lower hL hn hG hd
    have h' : (L : ℝ) * n ≤ 3 * (minMaxDegree (L + 2) n : ℝ) ^ 2 := by exact_mod_cast h
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, by linarith⟩
  · set D := ⌈200 * Real.sqrt (L * n)⌉₊ with hD
    have hDlo : 200 * Real.sqrt (L * n) ≤ D := Nat.le_ceil _
    have hDhi : (D : ℝ) < 200 * Real.sqrt (L * n) + 1 := Nat.ceil_lt_add_one (by positivity)
    by_cases h : D + 1 ≤ n
    · obtain ⟨G, hG, hd, -⟩ := exists_saturated_of_degree hL hDlo h
      have : (minMaxDegree (L + 2) n : ℝ) ≤ D := by exact_mod_cast hupper D ⟨G, hG, hd⟩
      linarith
    · have h1 := hupper _ hturan
      have h2 : minMaxDegree (L + 2) n + 1 ≤ D := by omega
      have : (minMaxDegree (L + 2) n : ℝ) + 1 ≤ D := by exact_mod_cast h2
      linarith

/-- For `3 ≤ k ≤ n` and integers `200√((k-2)n) ≤ D ≤ n-1`,
`(k-2)n²/(6D) ≤ F_k(n,D) ≤ 30000 (k-2)n²/D`. -/
theorem satNumber_bounds {k n D : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (hD : 200 * Real.sqrt (((k : ℝ) - 2) * n) ≤ D) (hDn : D ≤ n - 1) :
    ∃ e : ℕ, satNumber k n D = e ∧
      ((k : ℝ) - 2) * (n : ℝ) ^ 2 / (6 * D) ≤ e ∧
      (e : ℝ) ≤ 30000 * (((k : ℝ) - 2) * (n : ℝ) ^ 2 / D) := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 2 := ⟨k - 2, by omega⟩
  have hL : 1 ≤ L := by omega
  have hcast : ((L + 2 : ℕ) : ℝ) - 2 = L := by push_cast; ring
  rw [hcast] at hD ⊢
  obtain ⟨G, hG, hd, he⟩ := exists_saturated_of_degree hL hD (by omega)
  obtain ⟨M, hM, hMd, hsat, hle⟩ := satNumber_spec hG hd
  refine ⟨M.edgeFinset.card, hsat, ?_, le_trans (by exact_mod_cast hle) he⟩
  have h := edges_lower_uniform hL hn hM hMd
  have h' : (L : ℝ) * (n : ℝ) ^ 2 ≤ 6 * D * (M.edgeFinset.card : ℝ) := by exact_mod_cast h
  have hD0 : (0 : ℝ) < D := by
    have : 0 < Real.sqrt ((L : ℝ) * n) := by
      refine Real.sqrt_pos.2 ?_
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The literal forms of the conjecture and of the authors' question -/

section Further

open Filter Topology

/-- Conjecture 1 with `K_k(c)` taken over `k`-cores, the literal form of Definition 4. -/
theorem sInf_coreValuesCore_eq {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 2 / 3 ≤ c) (hc1 : c < 1) :
    sInf (coreValuesCore k c) = 2 * ((k : ℝ) - 2) := by
  rw [coreValuesCore_eq (by omega)]
  exact coreParam_eq hk hc hc1

/-- `F_k(n, ⌊cn⌋) / n → 2(k-2)`, the `2(k-2)n(1+o(1))` form of the authors' question. -/
theorem tendsto_satNumber_div {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 2 / 3 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => ((satNumber k n ⌊c * n⌋₊).toNat : ℝ) / n) atTop
      (𝓝 (2 * ((k : ℝ) - 2))) := by
  obtain ⟨C, N, h⟩ := satNumber_asymptotic hk hc hc1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨e, he, hb⟩ := h n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [he, ENat.toNat_natCast, Real.norm_eq_abs, div_sub' hn'.ne', abs_div, abs_of_pos hn',
    mul_comm (n : ℝ)]
  exact div_le_div_of_nonneg_right hb hn'.le

end Further

end AlonErdosHolzmanKrivelevich
