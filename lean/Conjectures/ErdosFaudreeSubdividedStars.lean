import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

/-!
# Matchings versus stars with one edge subdivided

Formalization of `results/erdos-faudree-subdivided-stars/PROOF.md`. `T_d` is the star with `d`
edges, one of them subdivided once, and `F → (tK₂, T_d)` says that every red-blue colouring of the
edges of `F` has a red matching with `t` edges or a blue copy of `T_d`.

* `size_ramsey_minimum_of_five_le`: for `d ≥ 5` and every `t`, the least number of edges of a
  finite host with `F → (tK₂, T_d)` is `(d+1)t`. No published theorem is assumed. `PROOF.md`
  takes its domination bound from a published theorem; `REVIEW.md` gives an elementary
  probabilistic argument for `d ≥ 5`, and here the bound needed for `d ≥ 5` is proved by a
  deterministic greedy potential argument (`domOK_of_five_le`).
* `size_ramsey_minimum`: the same for every `d ≥ 3`, assuming `ShanDominationBound`, the theorem
  of Shan, Sohn, Yuan and Henning. For `d = 3, 4` this hypothesis is used and is not proved here.
* `deletion`, `dominating_prescribed`: the deletion proposition of Sections 3 and 4 and the
  domination lemma of Section 2, both relative to the domination statement `DomOK d` (and `d ≥ 3`).
* `sizeRamsey_four_cycle`: `r̂(tK₂, C₄) = 4t`, with no assumption.
* `ratio_limit`: the limit of `r̂(tK₂, H)/(t e(H))` exists, and equals one exactly when
  `r̂(tK₂, H) = t e(H)` for all `t ≥ 1`.
* `ratio_one_examples`, `ratio_one_examples_of_shan`: connected bipartite graphs of order `n` with
  maximum degree `n - 2` and ratio one, for `n = 4` and `n ≥ 7` without assumption, and for all
  `n ≥ 4` assuming `ShanDominationBound`.
* `universal_vertex_of_small`, `five_cycle_arrows_path`, `path4_ratio_le`: the remarks on small
  orders. The exact value `r̂(tK₂, P₄) = ⌈5t/2⌉` of Erdős and Faudree is not formalized.
* `sizeRamsey_path3`, `sizeRamsey_le_of_components`, `connected_of_ratio_one`: the value
  `r̂(tK₂, P₃) = 2t` and the bound showing that ratio one forces connectivity.
-/

open Finset SimpleGraph

namespace ErdosFaudreeSubdividedStars

open scoped Classical

noncomputable section

universe u

variable {V : Type u} {W : Type*}

/-! ### Definitions -/

/-- `t` pairwise vertex-disjoint edges. -/
def HasMatching (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ f : (Fin t × Bool) ↪ V, ∀ i : Fin t, G.Adj (f (i, false)) (f (i, true))

/-- A star with `d` edges one of which has been subdivided, as a subgraph. -/
def HasSubdividedStar (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : (Fin d ⊕ Bool) ↪ V,
    (∀ i : Fin d, G.Adj (f (Sum.inr false)) (f (Sum.inl i))) ∧
    ∃ j : Fin d, G.Adj (f (Sum.inl j)) (f (Sum.inr true))

/-- `F → (tK₂, T_d)`. -/
def ArrowsMatchingStar (F : SimpleGraph V) (d t : ℕ) : Prop :=
  ∀ R : SimpleGraph V, R ≤ F → HasMatching R t ∨ HasSubdividedStar (F \ R) d

/-- `F → (tK₂, H)`. -/
def Arrows (H : SimpleGraph W) (t : ℕ) (F : SimpleGraph V) : Prop :=
  ∀ R : SimpleGraph V, R ≤ F → HasMatching R t ∨ H ⊑ F \ R

/-- The numbers of edges of the hosts that arrow `(tK₂, H)`. -/
def hostSizes (H : SimpleGraph W) (t : ℕ) : Set ℕ :=
  {m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)), Arrows H t F ∧ Nat.card F.edgeSet = m}

/-- The size Ramsey number `r̂(tK₂, H)`. -/
def sizeRamsey (H : SimpleGraph W) (t : ℕ) : ℕ := sInf (hostSizes H t)

/-- The star with `n + 1` edges, the edge to leaf `0` subdivided. -/
def subdividedStar (n : ℕ) : SimpleGraph (Fin (n + 1) ⊕ Bool) :=
  SimpleGraph.fromRel fun a b =>
    (a = Sum.inr false ∧ ∃ i, b = Sum.inl i) ∨ (a = Sum.inl 0 ∧ b = Sum.inr true)

/-- The domination theorem of Shan, Sohn, Yuan and Henning: a graph on `n` vertices of minimum
degree at least two with `n₂` vertices of degree two has a dominating set of size at most
`(3n + n₂)/8`. It is not proved here. -/
def ShanDominationBound : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, 2 ≤ G.degree v) →
    ∃ D : Finset (Fin n), (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj w v) ∧
      8 * D.card ≤ 3 * n + (univ.filter fun v => G.degree v = 2).card

/-! ### Deleting vertices -/

/-- The graph with all edges at vertices of `S` removed. -/
def del (F : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := F.Adj a b ∧ a ∉ S ∧ b ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => F.loopless.irrefl a h.1⟩

@[simp] lemma del_adj (F : SimpleGraph V) (S : Finset V) (a b : V) :
    (del F S).Adj a b ↔ F.Adj a b ∧ a ∉ S ∧ b ∉ S := Iff.rfl

lemma del_le (F : SimpleGraph V) (S : Finset V) : del F S ≤ F := fun _ _ h => h.1

lemma del_del_singleton (F : SimpleGraph V) (v : V) (S : Finset V) :
    del (del F {v}) S = del F (insert v S) := by
  ext a b
  simp only [del_adj, mem_singleton, mem_insert, not_or]
  tauto

/-- Edges counted as a finset or as a set, for any finiteness instance. -/
lemma card_edges (F : SimpleGraph V) [Fintype F.edgeSet] :
    F.edgeFinset.card = Nat.card F.edgeSet := by
  rw [Nat.card_eq_fintype_card, edgeFinset_card]

lemma card_edges_del_singleton [Fintype V] (F : SimpleGraph V) (v : V) :
    (del F {v}).edgeFinset.card + F.degree v = F.edgeFinset.card := by
  have h : del F {v} = F.deleteIncidenceSet v := by
    ext a b
    simp [deleteIncidenceSet_adj]
  have e : (del F {v}).edgeFinset = (F.deleteIncidenceSet v).edgeFinset := by
    ext z; simp [h]
  rw [e, card_edgeFinset_deleteIncidenceSet]
  have : F.degree v ≤ F.edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    refine card_le_card fun z hz => ?_
    rw [mem_incidenceFinset] at hz
    exact mem_edgeFinset.2 hz.1
  omega

/-! ### The greedy domination bound, for `d ≥ 5` -/

/-- What the deletion argument needs from domination theory. Each vertex `v` of `J` carries a number
`q v` with `2 ≤ q v ≤ d` which bounds its degree in `J` and equals it unless `v` is in `M`. Then the
vertices of `J` outside `M` are dominated by some `D ⊆ J` with `2 (d+1) |D| ≤ ∑ (2d - q v)`. -/
def DomOK (d : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (J M : Finset V) (q : V → ℕ),
    (∀ v ∈ J, 2 ≤ q v) → (∀ v ∈ J, q v ≤ d) →
    (∀ v ∈ J, (G.neighborFinset v ∩ J).card ≤ q v) →
    (∀ v ∈ J, v ∉ M → (G.neighborFinset v ∩ J).card = q v) →
    ∃ D ⊆ J, (∀ v ∈ J, v ∉ M → v ∈ D ∨ ∃ w ∈ D, G.Adj w v) ∧
      2 * (d + 1) * D.card ≤ ∑ v ∈ J, (2 * d - q v)

/-- Potential of a vertex with `j` undominated vertices in its closed neighbourhood. -/
def gW : ℕ → ℚ
  | 0 => 0
  | 1 => 1235 / 6000
  | 2 => 1541 / 6000
  | 3 => 1688 / 6000
  | 4 => 1760 / 6000
  | _ => 1788 / 6000

/-- Potential of an undominated vertex of degree `k`. -/
def aW : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 2303 / 6000
  | 3 => 1315 / 6000
  | 4 => 1203 / 6000
  | _ => 703 / 6000

lemma gW_nonneg (j : ℕ) : 0 ≤ gW j := by unfold gW; split <;> norm_num

lemma aW_nonneg (j : ℕ) : 0 ≤ aW j := by unfold aW; split <;> norm_num

lemma gW_large (j : ℕ) (h : 5 ≤ j) : gW j = 1788 / 6000 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; rfl

lemma aW_large (j : ℕ) (h : 5 ≤ j) : aW j = 703 / 6000 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; rfl

lemma gW_step (j : ℕ) : gW (j + 2) - gW (j + 1) ≤ gW (j + 1) - gW j := by
  rcases lt_or_ge j 5 with h | h
  · interval_cases j <;> norm_num [gW]
  · rw [gW_large j h, gW_large (j + 1) (by omega), gW_large (j + 2) (by omega)]

lemma gW_slope_anti : Antitone fun j => gW (j + 1) - gW j :=
  antitone_nat_of_succ_le gW_step

lemma gW_slope_nonneg (j : ℕ) : 0 ≤ gW (j + 1) - gW j := by
  rcases lt_or_ge j 5 with h | h
  · interval_cases j <;> norm_num [gW]
  · rw [gW_large j h, gW_large (j + 1) (by omega)]; norm_num

/-- Concavity in the form used by the greedy step. -/
lemma gW_concave (a m s : ℕ) (h : a + m ≤ s + 1) :
    (m : ℚ) * (gW (s + 1) - gW s) ≤ gW (a + m) - gW a := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 := ih (by omega)
      have h2 : gW (s + 1) - gW s ≤ gW (a + m + 1) - gW (a + m) :=
        gW_slope_anti (show a + m ≤ s by omega)
      rw [← Nat.add_assoc]
      push_cast
      linarith

lemma greedy_table (s k : ℕ) (hk : 2 ≤ k) :
    1 ≤ gW (s + 1) + (s + 1 : ℕ) * (aW k + (k : ℚ) * (gW (s + 1) - gW s)) := by
  have hslope := gW_slope_nonneg s
  rcases lt_or_ge s 5 with hs | hs
  · rcases lt_or_ge k 5 with hk5 | hk5
    · interval_cases k <;> interval_cases s <;> norm_num [gW, aW]
    · have : (5 : ℚ) ≤ k := by exact_mod_cast hk5
      have h5 : 1 ≤ gW (s + 1) + (s + 1 : ℕ) * (703 / 6000 + 5 * (gW (s + 1) - gW s)) := by
        interval_cases s <;> norm_num [gW]
      rw [aW_large k hk5]
      refine h5.trans ?_
      gcongr
  · rw [gW_large (s + 1) (by omega), gW_large s hs]
    have ha : (703 / 6000 : ℚ) ≤ aW k := by
      rcases lt_or_ge k 5 with h | h
      · interval_cases k <;> norm_num [aW]
      · rw [aW_large k h]
    have h6 : (6 : ℚ) ≤ ((s + 1 : ℕ) : ℚ) := by exact_mod_cast (show 6 ≤ s + 1 by omega)
    have := mul_le_mul h6 ha (by norm_num) (by positivity)
    simp only [sub_self, mul_zero, add_zero]
    linarith

lemma weight_table (d k : ℕ) (hd : 5 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d) :
    aW k + gW (k + 1) ≤ (2 * d - k : ℚ) / (2 * (d + 1)) := by
  have hd' : (5 : ℚ) ≤ d := by exact_mod_cast hd
  have hkd' : (k : ℚ) ≤ d := by exact_mod_cast hkd
  rw [le_div_iff₀ (by positivity)]
  rcases lt_or_ge k 5 with h | h
  · interval_cases k <;> norm_num [aW, gW] <;> linarith
  · rw [aW_large k h, gW_large (k + 1) (by omega)]
    linarith

lemma greedy [Fintype V] (G : SimpleGraph V) (J M : Finset V) (q : V → ℕ)
    (h2 : ∀ v ∈ J, 2 ≤ q v)
    (hq : ∀ v ∈ J, v ∉ M → (G.neighborFinset v ∩ J).card = q v) (R : Finset V)
    (hR : ∀ x ∈ R, x ∈ J ∧ x ∉ M) :
    ∃ D ⊆ J, (∀ v ∈ R, v ∈ D ∨ ∃ w ∈ D, G.Adj w v) ∧
      (D.card : ℚ) ≤ ∑ x ∈ R, aW (q x) +
        ∑ u ∈ J, gW (R ∩ insert u (G.neighborFinset u)).card := by
  induction R using Finset.strongInduction with
  | _ R ih =>
  rcases R.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [card_empty, sum_empty, zero_add, Nat.cast_zero]
    exact sum_nonneg fun _ _ => gW_nonneg _
  set N : V → Finset V := fun u => insert u (G.neighborFinset u) with hN
  obtain ⟨v, hvJ, hmax⟩ := J.exists_max_image (fun u => (R ∩ N u).card) ⟨x0, (hR x0 hx0).1⟩
  have hpos : 1 ≤ (R ∩ N v).card :=
    le_trans (card_pos.2 ⟨x0, mem_inter.2 ⟨hx0, mem_insert_self _ _⟩⟩) (hmax x0 (hR x0 hx0).1)
  obtain ⟨s, hs⟩ : ∃ s, (R ∩ N v).card = s + 1 := ⟨(R ∩ N v).card - 1, by omega⟩
  set T := R ∩ N v with hT
  set R' := R \ N v with hR'
  have hss : R' ⊂ R := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < T.card)
    rw [hT, mem_inter] at hy
    exact (mem_sdiff.1 (h hy.1)).2 hy.2
  obtain ⟨D, hDJ, hcov, hcard⟩ := ih R' hss fun x hx => hR x (hss.subset hx)
  refine ⟨insert v D, insert_subset hvJ hDJ, fun y hy => ?_, ?_⟩
  · by_cases h : y ∈ N v
    · rcases mem_insert.1 h with rfl | h
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr ⟨v, mem_insert_self _ _, (mem_neighborFinset _ _ _).1 h⟩
    · rcases hcov y (mem_sdiff.2 ⟨hy, h⟩) with h | ⟨w, hw, hwy⟩
      · exact Or.inl (mem_insert_of_mem h)
      · exact Or.inr ⟨w, mem_insert_of_mem hw, hwy⟩
  have hsplit : ∀ u, (R ∩ N u).card = (R' ∩ N u).card + (T ∩ N u).card := by
    intro u
    rw [← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [hR', hT, mem_union, mem_inter, mem_sdiff]
      tauto
    · refine disjoint_left.2 fun y h1 h2' => ?_
      rw [mem_inter, hR', mem_sdiff] at h1
      rw [mem_inter, hT, mem_inter] at h2'
      exact h1.1.2 h2'.1.2
  set δ := gW (s + 1) - gW s with hδ
  have hloss : ∀ u ∈ J, ((T ∩ N u).card : ℚ) * δ ≤
      gW (R ∩ N u).card - gW (R' ∩ N u).card := by
    intro u hu
    have := hmax u hu
    rw [hs] at this
    rw [hsplit u] at this ⊢
    exact gW_concave _ _ _ this
  have hv0 : (R' ∩ N v).card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact sdiff_disjoint
  have hTv : T ∩ N v = T := inter_eq_left.2 (hT ▸ inter_subset_right)
  have hcount : ∑ u ∈ J, (T ∩ N u).card = ∑ x ∈ T, (q x + 1) := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := J) (t := T) (fun u x => x ∈ N u)
    have e1 : ∀ u, T.bipartiteAbove (fun u x => x ∈ N u) u = T ∩ N u := by
      intro u; ext y; simp [bipartiteAbove]
    simp only [e1] at h
    rw [h]
    refine sum_congr rfl fun x hx => ?_
    have hxR : x ∈ R := (mem_inter.1 (hT ▸ hx)).1
    obtain ⟨hxJ, hxM⟩ := hR x hxR
    have e2 : J.bipartiteBelow (fun u x => x ∈ N u) x = insert x (G.neighborFinset x ∩ J) := by
      ext u
      simp only [bipartiteBelow, mem_filter, hN, mem_insert, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hu, rfl | h⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h.symm, hu⟩
      · rintro (rfl | ⟨h, hu⟩)
        · exact ⟨hxJ, Or.inl rfl⟩
        · exact ⟨hu, Or.inr h.symm⟩
    rw [e2, card_insert_of_notMem (by simp), hq x hxJ hxM]
  have hdrop : 1 ≤ ∑ x ∈ T, aW (q x) +
      ∑ u ∈ J, (gW (R ∩ N u).card - gW (R' ∩ N u).card) := by
    have hrest : ∑ u ∈ J.erase v, ((T ∩ N u).card : ℚ) * δ ≤
        ∑ u ∈ J.erase v, (gW (R ∩ N u).card - gW (R' ∩ N u).card) :=
      sum_le_sum fun u hu => hloss u (mem_of_mem_erase hu)
    have hatv : gW (R ∩ N v).card - gW (R' ∩ N v).card = gW (s + 1) := by
      rw [hv0, ← hT, hs]; simp [gW]
    have hsum : ∑ u ∈ J.erase v, ((T ∩ N u).card : ℚ) * δ =
        (∑ x ∈ T, (q x : ℚ)) * δ := by
      rw [← sum_mul]
      congr 1
      have h := sum_erase_add J (fun u => (T ∩ N u).card) hvJ
      rw [hTv, hcount, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
      exact_mod_cast Nat.add_right_cancel h
    have hmin : ∑ x ∈ T, (1 - gW (s + 1)) / (s + 1 : ℕ) ≤ ∑ x ∈ T, (aW (q x) + q x * δ) := by
      refine sum_le_sum fun x hx => ?_
      have hxR : x ∈ R := (mem_inter.1 (hT ▸ hx)).1
      have := greedy_table s (q x) (h2 x (hR x hxR).1)
      rw [div_le_iff₀ (by positivity), hδ]
      linarith
    rw [sum_const, hs, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity),
      sum_add_distrib, ← sum_mul] at hmin
    rw [← sum_erase_add J _ hvJ, hatv]
    linarith
  have hTR : ∑ x ∈ R', aW (q x) + ∑ x ∈ T, aW (q x) = ∑ x ∈ R, aW (q x) := by
    rw [add_comm, hT, hR', sum_inter_add_sum_sdiff]
  rw [sum_sub_distrib] at hdrop
  have hc : ((insert v D).card : ℚ) ≤ D.card + 1 := by exact_mod_cast card_insert_le v D
  change (D.card : ℚ) ≤ ∑ x ∈ R', aW (q x) + ∑ u ∈ J, gW (R' ∩ N u).card at hcard
  change ((insert v D).card : ℚ) ≤ ∑ x ∈ R, aW (q x) + ∑ u ∈ J, gW (R ∩ N u).card
  linarith

lemma domOK_of_five_le (d : ℕ) (hd : 5 ≤ d) : DomOK.{u} d := by
  intro V _ G J M q h2 hle hle' heq
  obtain ⟨D, hDJ, hcov, hcard⟩ := greedy G J M q h2 heq (J \ M) fun x hx => mem_sdiff.1 hx
  refine ⟨D, hDJ, fun v hv hM => hcov v (mem_sdiff.2 ⟨hv, hM⟩), ?_⟩
  have hb : (D.card : ℚ) ≤ ∑ v ∈ J, (2 * d - q v : ℚ) / (2 * (d + 1)) := by
    refine hcard.trans ?_
    have h1 : ∑ x ∈ J \ M, aW (q x) ≤ ∑ x ∈ J, aW (q x) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => aW_nonneg _
    have h3 : ∑ u ∈ J, gW ((J \ M) ∩ insert u (G.neighborFinset u)).card
        ≤ ∑ u ∈ J, gW (q u + 1) := by
      refine sum_le_sum fun u hu => ?_
      have : ((J \ M) ∩ insert u (G.neighborFinset u)).card ≤ q u + 1 := by
        have hsub : (J \ M) ∩ insert u (G.neighborFinset u)
            ⊆ insert u (G.neighborFinset u ∩ J) := by
          intro y hy
          rw [mem_inter, mem_sdiff, mem_insert] at hy
          rcases hy.2 with rfl | h
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.2 ⟨h, hy.1.1⟩)
        exact (card_le_card hsub).trans <| (card_insert_le _ _).trans <|
          Nat.add_le_add_right (hle' u hu) 1
      exact monotone_nat_of_le_succ (fun j => sub_nonneg.1 (gW_slope_nonneg j)) this
    refine (add_le_add h1 h3).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun v hv => weight_table d (q v) hd (h2 v hv) (hle v hv)
  rw [← sum_div, le_div_iff₀ (by positivity)] at hb
  have hcast : ((∑ v ∈ J, (2 * d - q v) : ℕ) : ℚ) = ∑ v ∈ J, (2 * d - q v : ℚ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [Nat.cast_sub (by have := hle v hv; omega)]
    push_cast; ring
  rw [← hcast] at hb
  have : D.card * (2 * (d + 1)) ≤ ∑ v ∈ J, (2 * d - q v) := by exact_mod_cast hb
  linarith

/-! ### The domination input from the theorem of Shan, Sohn, Yuan and Henning -/

lemma shan_fintype (h : ShanDominationBound) (β : Type*) [Fintype β] (G : SimpleGraph β)
    (hG : ∀ v, 2 ≤ G.degree v) :
    ∃ D : Finset β, (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj w v) ∧
      8 * D.card ≤ 3 * Fintype.card β + (univ.filter fun v => G.degree v = 2).card := by
  set e := (Fintype.equivFin β).symm
  set H := G.comap e with hH
  have hdeg : ∀ v, H.degree v = G.degree (e v) := fun v =>
    ((Iso.comap e G).degree_eq v).symm
  obtain ⟨D, hD, hc⟩ := h _ H fun v => (hdeg v).symm ▸ hG (e v)
  refine ⟨D.map e.toEmbedding, fun v => ?_, ?_⟩
  · rcases hD (e.symm v) with h | ⟨w, hw, hwv⟩
    · exact Or.inl (mem_map.2 ⟨_, h, e.apply_symm_apply v⟩)
    · refine Or.inr ⟨e w, mem_map_of_mem _ hw, ?_⟩
      simpa [hH] using hwv
  · rw [card_map]
    refine hc.trans (Nat.add_le_add_left ?_ _)
    refine card_le_card_of_injOn e (fun v hv => ?_) e.injective.injOn
    rw [mem_coe, mem_filter] at hv ⊢
    exact ⟨mem_univ _, by rw [← hdeg]; convert hv.2⟩

lemma domOK_of_shan (h : ShanDominationBound) (d : ℕ) (hd : 3 ≤ d) : DomOK.{u} d := by
  intro V _ G J M q h2 hle hle' heq
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (J × Fin 4), ∀ a b, H.Adj a b ↔
      a ≠ b ∧ ((a.2 = b.2 ∧ G.Adj a.1 b.1) ∨ (a.1 = b.1 ∧ (a.1 : V) ∈ M)) :=
    ⟨{ Adj := fun a b => a ≠ b ∧ ((a.2 = b.2 ∧ G.Adj a.1 b.1) ∨ (a.1 = b.1 ∧ (a.1 : V) ∈ M))
       symm := ⟨fun a b (hab : a ≠ b ∧ ((a.2 = b.2 ∧ G.Adj a.1 b.1) ∨
          (a.1 = b.1 ∧ (a.1 : V) ∈ M))) => by
        refine ⟨hab.1.symm, ?_⟩
        rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩⟩
       loopless := ⟨fun a ha => ha.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  have hA : ∀ (v : J) (i : Fin 4), ((univ.filter fun w : J => G.Adj v w).image
      fun w => (w, i)).card = (G.neighborFinset v ∩ J).card := by
    intro v i
    rw [card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1]
    refine card_bij (fun w _ => (w : V)) (fun w hw => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
    · exact mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 (mem_filter.1 hw).2, w.2⟩
    · rw [mem_inter, mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, mem_filter.2 ⟨mem_univ _, hw.1⟩, rfl⟩
  have hsubA : ∀ (v : J) (i : Fin 4), ((univ.filter fun w : J => G.Adj v w).image
      fun w => (w, i)) ⊆ H.neighborFinset (v, i) := by
    intro v i a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
    have hvw : G.Adj v w := (mem_filter.1 hw).2
    rw [mem_neighborFinset, hH]
    exact ⟨fun e => hvw.ne (congrArg Subtype.val (Prod.mk.inj e).1), Or.inl ⟨rfl, hvw⟩⟩
  have hmarked : ∀ (v : J) (i : Fin 4), (v : V) ∈ M →
      (G.neighborFinset v ∩ J).card + 3 ≤ H.degree (v, i) := by
    intro v i hv
    have hB : ((univ.erase i).image fun j => (v, j)).card = 3 := by
      rw [card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2]
      simp
    rw [← card_neighborFinset_eq_degree, ← hA v i, ← hB, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (hsubA v i) fun a ha => ?_)
      obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
      have hji : j ≠ i := (mem_erase.1 hj).1
      rw [mem_neighborFinset, hH]
      exact ⟨fun e => hji (Prod.mk.inj e).2.symm, Or.inr ⟨rfl, hv⟩⟩
    · refine disjoint_left.2 fun a ha hb => ?_
      obtain ⟨w, _, rfl⟩ := mem_image.1 ha
      obtain ⟨j, hj, e⟩ := mem_image.1 hb
      exact (mem_erase.1 hj).1 (Prod.mk.inj e).2
  have hunmarked : ∀ (v : J) (i : Fin 4), (v : V) ∉ M → H.degree (v, i) = q v := by
    intro v i hv
    rw [← card_neighborFinset_eq_degree, ← heq v v.2 hv, ← hA v i]
    congr 1
    refine Subset.antisymm (fun a ha => ?_) (hsubA v i)
    rw [mem_neighborFinset, hH] at ha
    rcases ha.2 with ⟨h1, h3⟩ | ⟨_, h3⟩
    · exact mem_image.2 ⟨a.1, mem_filter.2 ⟨mem_univ _, h3⟩, Prod.ext rfl h1⟩
    · exact absurd h3 hv
  have hmin : ∀ a, 2 ≤ H.degree a := by
    rintro ⟨v, i⟩
    by_cases hv : (v : V) ∈ M
    · have := hmarked v i hv; omega
    · rw [hunmarked v i hv]; exact h2 v v.2
  obtain ⟨D, hD, hc⟩ := shan_fintype h _ H hmin
  set n2 := J.filter fun v => q v = 2 with hn2
  have htwo : (univ.filter fun a => H.degree a = 2).card ≤ 4 * n2.card := by
    have : (univ.filter fun a => H.degree a = 2).card ≤ (n2 ×ˢ (univ : Finset (Fin 4))).card := by
      refine card_le_card_of_injOn (fun a => ((a.1 : V), a.2)) (fun a ha => ?_)
        fun a _ b _ hab => Prod.ext (Subtype.ext (Prod.mk.inj hab).1) (Prod.mk.inj hab).2
      obtain ⟨v, i⟩ := a
      rw [mem_coe, mem_filter] at ha
      have hv : (v : V) ∉ M := by
        intro hv
        have := hmarked v i hv
        have h0 := ha.2
        -- a marked vertex has degree at least three
        omega
      rw [hunmarked v i hv] at ha
      exact mem_product.2 ⟨mem_filter.2 ⟨v.2, ha.2⟩, mem_univ _⟩
    simpa [mul_comm] using this
  set Di : Fin 4 → Finset J := fun i => univ.filter fun v => (v, i) ∈ D with hDi
  have hsum : ∑ i, (Di i).card = D.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (s := D) fun _ _ => mem_univ _]
    refine sum_congr rfl fun i _ => ?_
    refine card_bij (fun v _ => (v, i)) (fun v hv => ?_) (fun _ _ _ _ h => (Prod.mk.inj h).1)
      fun a ha => ?_
    · exact mem_filter.2 ⟨(mem_filter.1 hv).2, rfl⟩
    · rw [mem_filter] at ha
      obtain ⟨v, j⟩ := a
      obtain ⟨ha, rfl⟩ := ha
      exact ⟨v, mem_filter.2 ⟨mem_univ _, ha⟩, rfl⟩
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun i => (Di i).card) univ_nonempty
  have h4 : 4 * (Di i).card ≤ D.card := by
    rw [← hsum]
    simpa using card_nsmul_le_sum univ (fun j => (Di j).card) _ fun j _ => hi j (mem_univ _)
  have h8 : 8 * (Di i).card ≤ 3 * J.card + n2.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
    omega
  refine ⟨(Di i).map (Function.Embedding.subtype _), fun v hv => ?_, fun v hv hM => ?_, ?_⟩
  · obtain ⟨w, _, rfl⟩ := mem_map.1 hv
    exact w.2
  · rcases hD (⟨v, hv⟩, i) with h | ⟨⟨w, j⟩, hw, hadj⟩
    · exact Or.inl (mem_map.2 ⟨⟨v, hv⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    · rcases ((hH _ _).1 hadj).2 with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · change j = i at h1
        subst h1
        exact Or.inr ⟨w, mem_map.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩, h3⟩
      · change w = ⟨v, hv⟩ at h1
        subst h1
        exact absurd h3 hM
  · rw [card_map]
    have hw : (d + 1) * (3 * J.card + n2.card) ≤ 4 * ∑ v ∈ J, (2 * d - q v) := by
      have e : 3 * J.card + n2.card = ∑ v ∈ J, (3 + if q v = 2 then 1 else 0) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm 3, hn2, card_filter]
      rw [e, mul_sum, mul_sum]
      refine sum_le_sum fun v hv => ?_
      have := hle v hv
      have := h2 v hv
      split_ifs <;> omega
    have := Nat.mul_le_mul_left (d + 1) h8
    nlinarith

/-! ### The dominating set with prescribed vertices -/

/-- Degree of `v` inside `Q`. -/
def deg (G : SimpleGraph V) [Fintype V] (Q : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ Q).card

lemma mem_nbr [Fintype V] {G : SimpleGraph V} {Q : Finset V} {v w : V} :
    w ∈ G.neighborFinset v ∩ Q ↔ G.Adj v w ∧ w ∈ Q := by
  rw [mem_inter, mem_neighborFinset]

lemma leaf_unique [Fintype V] {G : SimpleGraph V} {Q : Finset V} {v a b : V}
    (h : deg G Q v = 1) (ha : a ∈ Q) (hb : b ∈ Q) (hva : G.Adj v a) (hvb : G.Adj v b) :
    a = b :=
  card_le_one.1 h.le a (mem_nbr.2 ⟨hva, ha⟩) b (mem_nbr.2 ⟨hvb, hb⟩)

/-- Lemma of Section 2: in the graph induced on `Q`, without isolated vertices and of maximum
degree at most `d`, with one endpoint `P` prescribed in each single-edge component, there is a
dominating set `D` containing `P` and all nonleaves adjacent to leaves, with
`2 (d+1) |D| ≤ ∑ (2d - deg) = 2 (d |Q| - e(Q))`. Assumes `d ≥ 3` and `DomOK d`. -/
lemma dominating_prescribed [Fintype V] (d : ℕ) (hd : 3 ≤ d) (hdom : DomOK.{u} d)
    (G : SimpleGraph V) (Q P : Finset V) (hPQ : P ⊆ Q)
    (h1 : ∀ v ∈ Q, 1 ≤ deg G Q v) (hle : ∀ v ∈ Q, deg G Q v ≤ d)
    (hP1 : ∀ v ∈ P, deg G Q v = 1 ∧ ∀ w ∈ Q, G.Adj v w → deg G Q w = 1)
    (hP2 : ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → deg G Q x = 1 → deg G Q y = 1 → (x ∈ P ↔ y ∉ P)) :
    ∃ D ⊆ Q, P ⊆ D ∧
      (∀ v ∈ Q, deg G Q v ≠ 1 → (∃ w ∈ Q, G.Adj v w ∧ deg G Q w = 1) → v ∈ D) ∧
      (∀ v ∈ Q, v ∈ D ∨ ∃ w ∈ D, G.Adj w v) ∧
      2 * (d + 1) * D.card ≤ ∑ v ∈ Q, (2 * d - deg G Q v) := by
  set supp := Q.filter fun v => deg G Q v ≠ 1 ∧ ∃ w ∈ Q, G.Adj v w ∧ deg G Q w = 1
    with hsupp
  set T := P ∪ supp with hT
  set Lf := Q.filter fun v => deg G Q v = 1 with hLf
  set J := Q \ (T ∪ Lf) with hJ
  set M := J.filter fun v => ∃ w ∈ T, G.Adj v w with hM
  have hTQ : T ⊆ Q := union_subset hPQ (filter_subset _ _)
  have hex : ∀ t ∈ T, ∃ w, w ∈ Q ∧ G.Adj t w ∧ deg G Q w = 1 := by
    intro t ht
    rcases mem_union.1 ht with ht | ht
    · obtain ⟨w, hw⟩ := card_pos.1 (h1 t (hPQ ht))
      obtain ⟨htw, hwQ⟩ := mem_nbr.1 hw
      exact ⟨w, hwQ, htw, (hP1 t ht).2 w hwQ htw⟩
    · exact (mem_filter.1 ht).2.2
  have hex' : ∀ t, ∃ w, t ∈ T → w ∈ Q ∧ G.Adj t w ∧ deg G Q w = 1 := by
    intro t
    by_cases ht : t ∈ T
    · exact (hex t ht).imp fun _ h _ => h
    · exact ⟨t, fun h => absurd h ht⟩
  choose l hl using hex'
  have hlQ : ∀ t ∈ T, l t ∈ Q := fun t ht => (hl t ht).1
  have hladj : ∀ t ∈ T, G.Adj t (l t) := fun t ht => (hl t ht).2.1
  have hlleaf : ∀ t ∈ T, deg G Q (l t) = 1 := fun t ht => (hl t ht).2.2
  have hlinj : Set.InjOn l T := by
    intro a ha b hb hab
    refine leaf_unique (hlleaf a ha) (hTQ ha) (hTQ hb) (hladj a ha).symm ?_
    rw [hab]; exact (hladj b hb).symm
  have hdisj : Disjoint T (T.image l) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
    have haP : l t ∈ P := by
      rcases mem_union.1 ha with h | h
      · exact h
      · exact absurd (hlleaf t ht) (mem_filter.1 h).2.1
    have htdeg := (hP1 _ haP).2 t (hTQ ht) (hladj t ht).symm
    have htP : t ∈ P := by
      rcases mem_union.1 ht with h | h
      · exact h
      · exact absurd htdeg (mem_filter.1 h).2.1
    exact (hP2 t (hTQ ht) (l t) (hlQ t ht) (hladj t ht) htdeg (hlleaf t ht)).1 htP haP
  have hlLf : T.image l ⊆ Lf := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    exact mem_filter.2 ⟨hlQ t ht, hlleaf t ht⟩
  have hJQ : J ⊆ Q := sdiff_subset
  have hJmem : ∀ v ∈ J, v ∈ Q ∧ v ∉ T ∧ deg G Q v ≠ 1 := by
    intro v hv
    rw [hJ, mem_sdiff, mem_union, not_or] at hv
    exact ⟨hv.1, hv.2.1, fun h => hv.2.2 (mem_filter.2 ⟨hv.1, h⟩)⟩
  obtain ⟨D, hDJ, hcov, hcard⟩ := hdom V G J M (deg G Q)
    (fun v hv => by
      have := h1 v (hJQ hv)
      have := (hJmem v hv).2.2
      omega)
    (fun v hv => hle v (hJQ hv))
    (fun v _ => card_le_card (inter_subset_inter_left hJQ))
    (fun v hv hvM => by
      refine congrArg card (Subset.antisymm (inter_subset_inter_left hJQ) fun w hw => ?_)
      obtain ⟨hvw, hwQ⟩ := mem_nbr.1 hw
      refine mem_nbr.2 ⟨hvw, mem_sdiff.2 ⟨hwQ, fun h => ?_⟩⟩
      rcases mem_union.1 h with h | h
      · exact hvM (mem_filter.2 ⟨hv, w, h, hvw⟩)
      · refine (hJmem v hv).2.1 (mem_union_right _ (mem_filter.2 ⟨hJQ hv, (hJmem v hv).2.2,
          w, hwQ, hvw, (mem_filter.1 h).2⟩)))
  refine ⟨T ∪ D, union_subset hTQ (hDJ.trans hJQ), subset_union_left.trans subset_union_left,
    fun v hv hne hw => mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv, hne, hw⟩)),
    fun v hv => ?_, ?_⟩
  · by_cases hvT : v ∈ T
    · exact Or.inl (mem_union_left _ hvT)
    by_cases hvL : deg G Q v = 1
    · obtain ⟨w, hw⟩ := card_pos.1 (h1 v hv)
      obtain ⟨hvw, hwQ⟩ := mem_nbr.1 hw
      refine Or.inr ⟨w, mem_union_left _ ?_, hvw.symm⟩
      by_cases hwL : deg G Q w = 1
      · have hvP : v ∉ P := fun h => hvT (mem_union_left _ h)
        have := hP2 v hv w hwQ hvw hvL hwL
        exact mem_union_left _ (by_contra fun h => hvP (this.2 h))
      · exact mem_union_right _ (mem_filter.2 ⟨hwQ, hwL, v, hv, hvw.symm, hvL⟩)
    have hvJ : v ∈ J := by
      refine mem_sdiff.2 ⟨hv, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact hvT h
      · exact hvL (mem_filter.1 h).2
    by_cases hvM : v ∈ M
    · obtain ⟨_, w, hwT, hvw⟩ := mem_filter.1 hvM
      exact Or.inr ⟨w, mem_union_left _ hwT, hvw.symm⟩
    rcases hcov v hvJ hvM with h | ⟨w, hw, hwv⟩
    · exact Or.inl (mem_union_right _ h)
    · exact Or.inr ⟨w, mem_union_right _ hw, hwv⟩
  · set f := fun v => 2 * d - deg G Q v with hf
    have hpairs : 2 * (d + 1) * T.card ≤ ∑ t ∈ T, f t + ∑ a ∈ T.image l, f a := by
      rw [sum_image hlinj, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun t ht => ?_
      have h3 := hle t (hTQ ht)
      have h4 := hlleaf t ht
      simp only [hf]
      omega
    have htot : ∑ t ∈ T, f t + ∑ a ∈ T.image l, f a + ∑ v ∈ J, f v ≤ ∑ v ∈ Q, f v := by
      rw [← sum_union hdisj, ← sum_union]
      · refine sum_le_sum_of_subset (union_subset (union_subset hTQ ?_) hJQ)
        exact hlLf.trans (filter_subset _ _)
      · refine disjoint_left.2 fun a ha haJ => ?_
        rw [hJ, mem_sdiff] at haJ
        rcases mem_union.1 ha with h | h
        · exact haJ.2 (mem_union_left _ h)
        · exact haJ.2 (mem_union_right _ (hlLf h))
    have := Nat.mul_le_mul_left (2 * (d + 1)) (card_union_le T D)
    change 2 * (d + 1) * (T ∪ D).card ≤ ∑ v ∈ Q, f v
    change 2 * (d + 1) * D.card ≤ ∑ v ∈ J, f v at hcard
    linarith

/-! ### Centres with common neighbours -/

/-- Centres with common neighbours: a set `S` disposes of all vertices of `U` except a set `R` of
vertices sharing no neighbour with any other vertex of `U`, at cost `(d+1)|S| + d|R| ≤ d|U|`. -/
lemma centres [Fintype V] (F : SimpleGraph V) (d : ℕ) (hd : 2 ≤ d) (U : Finset V)
    (hU : ∀ u ∈ U, F.degree u ≤ d) :
    ∃ S R : Finset V, R ⊆ U ∧
      (∀ u ∈ R, ∀ u' ∈ U, ∀ b, F.Adj u b → F.Adj u' b → u' = u) ∧
      (∀ u ∈ U, u ∉ R → u ∈ S ∨ ∃ s ∈ S, F.Adj s u) ∧
      (d + 1) * S.card + d * R.card ≤ d * U.card := by
  set L : V → V → Prop := fun a b =>
    a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ ∃ c, F.Adj a c ∧ F.Adj b c with hL
  have Lsymm : ∀ a b, L a b → L b a := fun a b h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.imp fun _ hc => hc.symm⟩
  set ends : V × V → Finset V := fun e => {e.1, e.2} with hends
  set valid : Finset (V × V) → Prop := fun M =>
    (∀ e ∈ M, L e.1 e.2) ∧ (M : Set (V × V)).PairwiseDisjoint ends with hvalid
  obtain ⟨M, hM, hmax⟩ := (univ.filter valid).exists_max_image card
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [hvalid]⟩⟩
  obtain ⟨hML, hMd⟩ := (mem_filter.1 hM).2
  have hbig : ∀ M', valid M' → M'.card ≤ M.card := fun M' h =>
    hmax M' (mem_filter.2 ⟨mem_univ _, h⟩)
  set Vm := M.biUnion ends with hVm
  have hends_sub : ∀ e ∈ M, ends e ⊆ Vm := fun e he => subset_biUnion_of_mem ends he
  -- adding an edge of `L` disjoint from the rest keeps validity
  have hins : ∀ (N : Finset (V × V)) (a b : V), valid N → L a b →
      (∀ e ∈ N, a ∉ ends e ∧ b ∉ ends e) →
      valid (insert (a, b) N) ∧ (insert (a, b) N).card = N.card + 1 := by
    intro N a b hN hab hfree
    have hnm : (a, b) ∉ N := fun h => (hfree _ h).1 (mem_insert_self _ _)
    refine ⟨⟨fun e he => ?_, ?_⟩, card_insert_of_notMem hnm⟩
    · rcases mem_insert.1 he with rfl | he
      exacts [hab, hN.1 e he]
    · rw [coe_insert]
      refine hN.2.insert fun e he _ => ?_
      refine disjoint_left.2 fun x hx hxe => ?_
      rcases mem_insert.1 hx with rfl | hx
      · exact (hfree e he).1 hxe
      · rw [mem_singleton.1 hx] at hxe
        exact (hfree e he).2 hxe
  have hindep : ∀ a b, a ∉ Vm → b ∉ Vm → ¬ L a b := by
    intro a b ha hb hab
    obtain ⟨h, hc⟩ := hins M a b ⟨hML, hMd⟩ hab fun e he =>
      ⟨fun h => ha (hends_sub e he h), fun h => hb (hends_sub e he h)⟩
    have := hbig _ h
    omega
  have haug : ∀ e ∈ M, ∀ a b, a ∉ Vm → b ∉ Vm → a ≠ b → L e.1 a → L e.2 b → False := by
    intro e he a b ha hb hab h1 h2
    have he12 : e.1 ≠ e.2 := (hML e he).2.2.1
    have h1m : e.1 ∈ Vm := hends_sub e he (mem_insert_self _ _)
    have h2m : e.2 ∈ Vm := hends_sub e he (mem_insert_of_mem (mem_singleton_self _))
    have hE : valid (M.erase e) :=
      ⟨fun x hx => hML x (mem_of_mem_erase hx), hMd.subset (by simp)⟩
    have hother : ∀ x ∈ M.erase e, ∀ y, y ∈ ends e → y ∉ ends x := by
      intro x hx y hy hyx
      exact disjoint_left.1 (hMd (mem_of_mem_erase hx) he (ne_of_mem_erase hx)) hyx hy
    have hfree : ∀ x ∈ M.erase e, a ∉ ends x ∧ b ∉ ends x := fun x hx =>
      ⟨fun h => ha (hends_sub x (mem_of_mem_erase hx) h),
        fun h => hb (hends_sub x (mem_of_mem_erase hx) h)⟩
    obtain ⟨hv1, hc1⟩ := hins (M.erase e) e.2 b hE h2 fun x hx =>
      ⟨hother x hx _ (mem_insert_of_mem (mem_singleton_self _)), (hfree x hx).2⟩
    obtain ⟨hv2, hc2⟩ := hins _ e.1 a hv1 h1 fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · have n1 : e.1 ≠ b := fun h => hb (h ▸ h1m)
        have n2 : a ≠ e.2 := fun h => ha (h ▸ h2m)
        exact ⟨by simp [hends, he12, n1], by simp [hends, n2, hab]⟩
      · exact ⟨hother x hx _ (mem_insert_self _ _), (hfree x hx).1⟩
    have := hbig _ hv2
    have := card_erase_add_one he
    omega
  set P := U.filter (fun a => a ∉ Vm ∧ ∃ v ∈ Vm, L a v) with hP
  set Nb : V → Finset V := fun v => univ.filter fun w => w ∉ Vm ∧ L v w with hNb
  have hmemNb : ∀ v w, w ∈ Nb v ↔ w ∉ Vm ∧ L v w := fun v w => by simp [hNb]
  have hbound : ∀ e ∈ M, (Nb e.1 ∪ Nb e.2).card ≤ d - 1 := by
    intro e he
    have hside : ∀ x y : V, L x y → y ∈ Vm → Nb y = ∅ → (Nb x).card ≤ d - 1 := by
      intro x y hxy hyV hempty
      have : Nonempty V := ⟨x⟩
      have hw : ∀ w ∈ Nb x, ∃ c, F.Adj x c ∧ F.Adj w c := fun w hw =>
        ((hmemNb _ _).1 hw).2.2.2.2
      choose! c hcx hcw using hw
      have hmaps : ∀ w ∈ Nb x, c w ∈ F.neighborFinset x \ F.neighborFinset y := by
        intro w hw
        refine mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 (hcx w hw), fun h => ?_⟩
        rw [mem_neighborFinset] at h
        obtain ⟨hwm, hxw⟩ := (hmemNb _ _).1 hw
        have : w ∈ Nb y := by
          refine (hmemNb _ _).2 ⟨hwm, hxy.2.1, hxw.2.1, fun hyw => ?_, c w, h, hcw w hw⟩
          exact hwm (hyw ▸ hyV)
        simp [hempty] at this
      have hinj : Set.InjOn c (Nb x) := by
        intro a ha b hb hab
        by_contra hne
        obtain ⟨ham, hxa⟩ := (hmemNb _ _).1 ha
        obtain ⟨hbm, hxb⟩ := (hmemNb _ _).1 hb
        exact hindep a b ham hbm ⟨hxa.2.1, hxb.2.1, hne, c a, hcw a ha, hab ▸ hcw b hb⟩
      refine (card_le_card_of_injOn c hmaps hinj).trans ?_
      obtain ⟨c0, hxc, hyc⟩ := hxy.2.2.2
      have hlt : (F.neighborFinset x \ F.neighborFinset y).card < (F.neighborFinset x).card :=
        card_lt_card ⟨sdiff_subset, fun h =>
          (mem_sdiff.1 (h ((mem_neighborFinset _ _ _).2 hxc))).2
            ((mem_neighborFinset _ _ _).2 hyc)⟩
      have := hU x hxy.1
      rw [← card_neighborFinset_eq_degree] at this
      omega
    rcases (Nb e.1).eq_empty_or_nonempty with h1 | ⟨a, ha⟩
    · rw [h1, empty_union]
      exact hside _ _ (Lsymm _ _ (hML e he))
        (hends_sub e he (mem_insert_self _ _)) h1
    rcases (Nb e.2).eq_empty_or_nonempty with h2 | ⟨b, hb⟩
    · rw [h2, union_empty]
      exact hside _ _ (hML e he)
        (hends_sub e he (mem_insert_of_mem (mem_singleton_self _))) h2
    have key : ∀ x ∈ Nb e.1, ∀ y ∈ Nb e.2, x = y := by
      intro x hx y hy
      by_contra hne
      obtain ⟨hxm, hx⟩ := (hmemNb _ _).1 hx
      obtain ⟨hym, hy⟩ := (hmemNb _ _).1 hy
      exact haug e he x y hxm hym hne hx hy
    have : Nb e.1 ∪ Nb e.2 ⊆ {a} := by
      intro x hx
      rw [mem_singleton]
      rcases mem_union.1 hx with hx | hx
      · rw [key x hx b hb, key a ha b hb]
      · exact (key a ha x hx).symm
    exact (card_le_card this).trans (by simp; omega)
  have hPcard : P.card ≤ (d - 1) * M.card := by
    have hsub : P ⊆ M.biUnion fun e => Nb e.1 ∪ Nb e.2 := by
      intro a ha
      obtain ⟨_, ham, v, hv, hav⟩ := mem_filter.1 ha
      obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
      refine mem_biUnion.2 ⟨e, he, ?_⟩
      rcases mem_insert.1 hve with rfl | hve
      · exact mem_union_left _ ((hmemNb _ _).2 ⟨ham, Lsymm _ _ hav⟩)
      · rw [mem_singleton] at hve
        subst hve
        exact mem_union_right _ ((hmemNb _ _).2 ⟨ham, Lsymm _ _ hav⟩)
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [mul_comm]
    simpa using sum_le_card_nsmul M _ (d - 1) hbound
  have hwit : ∀ e : V × V, ∃ c, e ∈ M → F.Adj e.1 c ∧ F.Adj e.2 c := by
    intro e
    by_cases he : e ∈ M
    · exact (hML e he).2.2.2.imp fun _ h _ => h
    · exact ⟨e.1, fun h => absurd h he⟩
  choose c hc using hwit
  have hc1 : ∀ e ∈ M, F.Adj e.1 (c e) := fun e he => (hc e he).1
  have hc2 : ∀ e ∈ M, F.Adj e.2 (c e) := fun e he => (hc e he).2
  have hVmU : Vm ⊆ U := by
    intro a ha
    obtain ⟨e, he, hae⟩ := mem_biUnion.1 ha
    rcases mem_insert.1 hae with rfl | hae
    · exact (hML e he).1
    · rw [mem_singleton.1 hae]; exact (hML e he).2.1
  have hVmcard : Vm.card = 2 * M.card := by
    rw [hVm, card_biUnion hMd, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => card_pair (hML e he).2.2.1
  have hVP : Disjoint Vm P := disjoint_left.2 fun a ha hb => (mem_filter.1 hb).2.1 ha
  have hsubU : Vm ∪ P ⊆ U := union_subset hVmU (filter_subset _ _)
  refine ⟨M.image c ∪ P, U \ (Vm ∪ P), sdiff_subset, ?_, ?_, ?_⟩
  · intro u hu u' hu' b hub hu'b
    obtain ⟨huU, hu⟩ := mem_sdiff.1 hu
    rw [mem_union, not_or] at hu
    by_contra hne
    have hl : L u u' := ⟨huU, hu', Ne.symm hne, b, hub, hu'b⟩
    by_cases h : u' ∈ Vm
    · exact hu.2 (mem_filter.2 ⟨huU, hu.1, u', h, hl⟩)
    · exact hindep u u' hu.1 h hl
  · intro u hu hnR
    have : u ∈ Vm ∪ P := by_contra fun h => hnR (mem_sdiff.2 ⟨hu, h⟩)
    rcases mem_union.1 this with h | h
    · obtain ⟨e, he, hue⟩ := mem_biUnion.1 h
      refine Or.inr ⟨c e, mem_union_left _ (mem_image_of_mem _ he), ?_⟩
      rcases mem_insert.1 hue with rfl | hue
      · exact (hc1 e he).symm
      · rw [mem_singleton.1 hue]; exact (hc2 e he).symm
    · exact Or.inl (mem_union_right _ h)
  · have hR : (U \ (Vm ∪ P)).card + (2 * M.card + P.card) = U.card := by
      rw [← hVmcard, ← card_union_of_disjoint hVP]
      exact card_sdiff_add_card_eq_card hsubU
    have hS : (M.image c ∪ P).card ≤ M.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have h1 := Nat.mul_le_mul_left (d + 1) hS
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hPcard
    rw [← hR]
    nlinarith

/-! ### The deletion proposition -/

/-- Every component of `F - S` is a star `K_{1,d}` or has maximum degree less than `d`: a vertex of
degree at least `d` in `F - S` has degree exactly `d` and all its neighbours are leaves. -/
def Good [Fintype V] (F : SimpleGraph V) (d : ℕ) (S : Finset V) : Prop :=
  ∀ v, d ≤ (del F S).degree v →
    (del F S).degree v = d ∧ ∀ w, (del F S).Adj v w → (del F S).degree w = 1

set_option maxHeartbeats 1000000 in
-- one induction carrying all the invariants of Sections 3 and 4
lemma deletion_bounded [Fintype V] (F : SimpleGraph V) (d : ℕ) (hd : 3 ≤ d) (hdom : DomOK.{u} d)
    (hF : ∀ v, F.degree v ≤ d) :
    ∃ S : Finset V, (d + 1) * S.card ≤ F.edgeFinset.card ∧ Good F d S := by
  set A := univ.filter (fun v => F.degree v = d) with hA
  have hmemA : ∀ v, v ∈ A ↔ F.degree v = d := fun v => by simp [hA]
  set U := A.filter (fun u => ∀ v, F.Adj u v → v ∉ A) with hU
  set X := A \ U with hX
  have hUA : U ⊆ A := filter_subset _ _
  have hXA : X ⊆ A := sdiff_subset
  -- vertices of degree `d` with a common neighbour
  obtain ⟨S1, R1, hR1U, hR1, hsafe1, hcost1⟩ :=
    centres F d (by omega) U fun u _ => hF u
  -- the edges within the set of lower degree
  set FB : SimpleGraph V := del F A with hFB
  have stage2 : ∀ E : Finset (Sym2 V), ∃ S R : Finset V, R ⊆ R1 ∧ S1 ⊆ S ∧
      (d + 1) * S.card + d * R.card ≤ (d + 1) * S1.card + d * R1.card + E.card ∧
      (∀ u ∈ R1, u ∉ R → ∃ s ∈ S, F.Adj s u) ∧
      (∀ a b, s(a, b) ∈ E → ∀ u ∈ R, F.Adj u a ∨ F.Adj u b → a ∈ S ∨ b ∈ S) := by
    intro E
    induction E using Finset.induction with
    | empty =>
        exact ⟨S1, R1, subset_rfl, subset_rfl, by simp, fun u hu h => absurd hu h, by simp⟩
    | insert z E hz ih =>
        obtain ⟨S, R, hRR, hSS, hc, hs, he⟩ := ih
        induction z using Sym2.ind with
        | h a b =>
        rw [card_insert_of_notMem hz]
        have step : ∀ x, (x = a ∨ x = b) → ∀ u0 ∈ R, F.Adj u0 x →
            ∃ S' R' : Finset V, R' ⊆ R1 ∧ S1 ⊆ S' ∧
              (d + 1) * S'.card + d * R'.card ≤
                (d + 1) * S1.card + d * R1.card + (E.card + 1) ∧
              (∀ u ∈ R1, u ∉ R' → ∃ s ∈ S', F.Adj s u) ∧
              (∀ p q, s(p, q) ∈ insert s(a, b) E → ∀ u ∈ R', F.Adj u p ∨ F.Adj u q →
                p ∈ S' ∨ q ∈ S') := by
          intro x hx u0 hu0 hux
          refine ⟨insert x S, R.erase u0, (erase_subset _ _).trans hRR,
            hSS.trans (subset_insert _ _), ?_, ?_, ?_⟩
          · have h1 := Nat.mul_le_mul_left (d + 1) (card_insert_le x S)
            have h2 := card_erase_add_one hu0
            rw [← h2, Nat.mul_add] at hc
            rw [Nat.mul_add] at h1
            omega
          · intro u hu hne
            by_cases h : u ∈ R
            · have : u = u0 := by_contra fun h' => hne (mem_erase.2 ⟨h', h⟩)
              subst this
              exact ⟨x, mem_insert_self _ _, hux.symm⟩
            · obtain ⟨s, hs1, hs2⟩ := hs u hu h
              exact ⟨s, mem_insert_of_mem hs1, hs2⟩
          · intro p q hpq u hu hadj
            rcases mem_insert.1 hpq with h | h
            · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hx with rfl | rfl
                exacts [Or.inl (mem_insert_self _ _), Or.inr (mem_insert_self _ _)]
              · rcases hx with rfl | rfl
                exacts [Or.inr (mem_insert_self _ _), Or.inl (mem_insert_self _ _)]
            · exact (he p q h u (mem_of_mem_erase hu) hadj).imp
                (mem_insert_of_mem) (mem_insert_of_mem)
        by_cases ha : ∃ u ∈ R, F.Adj u a
        · obtain ⟨u0, hu0, h⟩ := ha
          exact step a (Or.inl rfl) u0 hu0 h
        by_cases hb : ∃ u ∈ R, F.Adj u b
        · obtain ⟨u0, hu0, h⟩ := hb
          exact step b (Or.inr rfl) u0 hu0 h
        refine ⟨S, R, hRR, hSS, by omega, hs, fun p q hpq u hu hadj => ?_⟩
        rcases mem_insert.1 hpq with h | h
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hadj.elim (fun h => ha ⟨u, hu, h⟩) fun h => hb ⟨u, hu, h⟩).elim
          · exact (hadj.elim (fun h => hb ⟨u, hu, h⟩) fun h => ha ⟨u, hu, h⟩).elim
        · exact he p q h u hu hadj
  obtain ⟨S2, R2, hR21, hS12, hcost2, hsafe2, hBedge⟩ := stage2 FB.edgeFinset
  -- the initial inequality (1)
  have hsumdeg : ∑ x ∈ X, (2 * d - deg F X x) + 2 * d * U.card + 2 * FB.edgeFinset.card
      = 2 * F.edgeFinset.card := by
    have hdegX : ∀ x ∈ X, deg F X x = deg F A x := by
      intro x hx
      refine congrArg card (Subset.antisymm (inter_subset_inter_left hXA) fun w hw => ?_)
      obtain ⟨hxw, hwA⟩ := mem_nbr.1 hw
      refine mem_nbr.2 ⟨hxw, mem_sdiff.2 ⟨hwA, fun hwU => ?_⟩⟩
      exact (mem_filter.1 hwU).2 x hxw.symm (hXA hx)
    have hdegU : ∀ u ∈ U, deg F A u = 0 := by
      intro u hu
      rw [deg, card_eq_zero]
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨huw, hwA⟩ := mem_nbr.1 hw
      exact (mem_filter.1 hu).2 w huw hwA
    have hsplit : ∀ v, F.degree v = deg F A v + deg F Aᶜ v := by
      intro v
      rw [← card_neighborFinset_eq_degree, deg, deg, ← sdiff_eq_inter_compl]
      exact (card_inter_add_card_sdiff _ _).symm
    have hdegB : ∀ v ∈ Aᶜ, FB.degree v = deg F Aᶜ v := by
      intro v hv
      rw [← card_neighborFinset_eq_degree, deg]
      congr 1
      ext w
      rw [mem_neighborFinset, mem_nbr, mem_compl]
      rw [mem_compl] at hv
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩
    have hdeg0 : ∀ v ∈ A, FB.degree v = 0 := by
      intro v hv
      rw [← card_neighborFinset_eq_degree, card_eq_zero]
      refine eq_empty_of_forall_notMem fun w hw => ?_
      exact ((mem_neighborFinset _ _ _).1 hw).2.1 hv
    have hB : ∑ v ∈ Aᶜ, deg F Aᶜ v = 2 * FB.edgeFinset.card := by
      rw [← sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl A (fun v => FB.degree v),
        sum_eq_zero hdeg0, zero_add, sum_congr rfl hdegB]
    have hcross : ∑ v ∈ Aᶜ, deg F A v = ∑ a ∈ A, deg F Aᶜ a := by
      have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Aᶜ) (t := A) (fun x y => F.Adj x y)
      have e1 : ∀ v, A.bipartiteAbove (fun x y => F.Adj x y) v = F.neighborFinset v ∩ A := by
        intro v; ext w; rw [mem_nbr]; simp [bipartiteAbove, and_comm]
      have e2 : ∀ w, Aᶜ.bipartiteBelow (fun x y => F.Adj x y) w = F.neighborFinset w ∩ Aᶜ := by
        intro w; ext v
        rw [mem_nbr, bipartiteBelow, mem_filter, F.adj_comm, and_comm]
      simp only [e1, e2] at h
      exact h
    have hA2 : ∑ a ∈ A, deg F A a + ∑ a ∈ A, deg F Aᶜ a = d * A.card := by
      have h : ∀ a ∈ A, deg F A a + deg F Aᶜ a = d := fun a ha => by
        rw [← hsplit, (hmemA a).1 ha]
      rw [← sum_add_distrib, sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
    have htot : 2 * F.edgeFinset.card = d * A.card + ∑ a ∈ A, deg F Aᶜ a
        + 2 * FB.edgeFinset.card := by
      rw [← sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl A (fun v => F.degree v)]
      have h1 : ∑ v ∈ A, F.degree v = d * A.card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun a ha => (hmemA a).1 ha
      rw [h1, sum_congr rfl fun v _ => hsplit v, sum_add_distrib, hcross, hB]
      ring
    have hXsum : ∑ x ∈ X, (2 * d - deg F X x) + ∑ a ∈ A, deg F A a = 2 * d * X.card := by
      have h1 : ∑ a ∈ A, deg F A a = ∑ x ∈ X, deg F X x := by
        rw [sum_congr rfl hdegX, ← sum_sdiff hUA, sum_eq_zero hdegU, add_zero]
      have h2 : ∀ x ∈ X, 2 * d - deg F X x + deg F X x = 2 * d := by
        intro x hx
        refine Nat.sub_add_cancel ?_
        have h3 : deg F X x ≤ F.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact card_le_card inter_subset_left
        have := hF x
        omega
      rw [h1, ← sum_add_distrib, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
    have hXU : X.card + U.card = A.card := card_sdiff_add_card_eq_card hUA
    rw [htot]
    have : 2 * d * X.card + 2 * d * U.card = 2 * d * A.card := by rw [← Nat.mul_add, hXU]
    have : 2 * d * A.card = d * A.card + d * A.card := by ring
    omega
  -- the state of the remaining procedure
  set Contact : Finset V → V → Prop := fun R x => ∃ u ∈ R, ∃ b, F.Adj u b ∧ F.Adj b x
    with hContact
  set State : Finset V → Finset V → Finset V → Prop := fun S R Q =>
    R ⊆ R2 ∧ Q ⊆ X ∧ S2 ⊆ S ∧
    2 * (d + 1) * S.card + 2 * d * R.card + ∑ v ∈ Q, (2 * d - deg F Q v)
      ≤ 2 * F.edgeFinset.card ∧
    (∀ v ∈ Q, 1 ≤ deg F Q v) ∧
    (∀ u ∈ U, u ∉ R → u ∈ S ∨ ∃ s ∈ S, F.Adj s u) ∧
    (∀ x ∈ X, x ∉ Q → x ∈ S ∨ ∃ s ∈ S, F.Adj s x) ∧
    (∀ x ∈ X, Contact R x → x ∈ Q) with hState
  have hinit : State S2 R2 X := by
    refine ⟨subset_rfl, subset_rfl, subset_rfl, ?_, ?_, ?_, fun x hx h => absurd hx h,
      fun x hx _ => hx⟩
    · have h := Nat.mul_le_mul_left 2 (hcost2.trans (Nat.add_le_add_right hcost1 _))
      have : 2 * (d + 1) * S2.card + 2 * d * R2.card
          = 2 * ((d + 1) * S2.card + d * R2.card) := by ring
      have : 2 * (d * U.card + FB.edgeFinset.card)
          = 2 * d * U.card + 2 * FB.edgeFinset.card := by ring
      omega
    · intro x hx
      obtain ⟨hxA, hxU⟩ := mem_sdiff.1 hx
      have : ∃ w, F.Adj x w ∧ w ∈ A := by
        by_contra h
        push Not at h
        exact hxU (mem_filter.2 ⟨hxA, h⟩)
      obtain ⟨w, hxw, hwA⟩ := this
      refine card_pos.2 ⟨w, mem_nbr.2 ⟨hxw, mem_sdiff.2 ⟨hwA, fun hwU => ?_⟩⟩⟩
      exact (mem_filter.1 hwU).2 x hxw.symm hxA
    · intro u hu hnR
      by_cases h : u ∈ R1
      · exact Or.inr (hsafe2 u h hnR)
      · exact (hsafe1 u hu h).imp (fun h => hS12 h) fun ⟨s, hs, h⟩ => ⟨s, hS12 hs, h⟩
  -- witnesses
  have hRU : ∀ R, R ⊆ R2 → R ⊆ U := fun R h => h.trans (hR21.trans hR1U)
  have huniq : ∀ R, R ⊆ R2 → ∀ u ∈ R, ∀ u' ∈ U, ∀ b, F.Adj u b → F.Adj u' b → u' = u :=
    fun R h u hu => hR1 u (hR21 (h hu))
  have hwitB : ∀ R, R ⊆ R2 → ∀ u ∈ R, ∀ b, F.Adj u b → b ∉ A := fun R h u hu b hub =>
    (mem_filter.1 (hRU R h hu)).2 b hub
  -- choosing a witness for every active vertex contacting `x`
  have hcount : ∀ R Q, R ⊆ R2 → Q ⊆ X → ∀ x ∈ Q,
      (R.filter fun u => ∃ b, F.Adj u b ∧ F.Adj b x).card + deg F Q x ≤ d := by
    intro R Q hR hQ x _
    have : Nonempty V := ⟨x⟩
    set H := R.filter fun u => ∃ b, F.Adj u b ∧ F.Adj b x with hH
    have hw : ∀ u ∈ H, ∃ b, F.Adj u b ∧ F.Adj b x := fun u hu => (mem_filter.1 hu).2
    choose! w hw1 hw2 using hw
    have hinj : Set.InjOn w H := by
      intro a ha b hb hab
      refine (huniq R hR a (mem_filter.1 ha).1 b (hRU R hR (mem_filter.1 hb).1) (w a)
        (hw1 a ha) ?_).symm
      rw [hab]; exact hw1 b hb
    have hsub : H.image w ∪ (F.neighborFinset x ∩ Q) ⊆ F.neighborFinset x := by
      refine union_subset (fun y hy => ?_) inter_subset_left
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      exact (mem_neighborFinset _ _ _).2 (hw2 u hu).symm
    have hd' : Disjoint (H.image w) (F.neighborFinset x ∩ Q) := by
      refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      exact hwitB R hR u (mem_filter.1 hu).1 _ (hw1 u hu) (hXA (hQ (mem_nbr.1 hy').2))
    have := card_le_card hsub
    rw [card_union_of_disjoint hd', card_image_of_injOn hinj,
      card_neighborFinset_eq_degree] at this
    exact this.trans (hF x)
  have reduce : ∀ Q S R, State S R Q → ∃ S R Q, State S R Q ∧
      (∀ x ∈ Q, Contact R x → ∃ y ∈ Q, F.Adj x y ∧ deg F Q y = 1) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, F.Adj x y → deg F Q x = 1 → deg F Q y = 1 → Contact R x →
        ¬ Contact R y) := by
    intro Q
    induction Q using Finset.strongInduction with
    | _ Q ih =>
    intro S R hst
    obtain ⟨hR, hQ, hS, hcost, hpos, hsafeU, hsafeX, hcont⟩ := hst
    by_cases stepA : ∃ x ∈ Q, Contact R x ∧ ∀ y ∈ Q, F.Adj x y → deg F Q y ≠ 1
    · obtain ⟨x, hxQ, ⟨u0, hu0, hc0⟩, hnoleaf⟩ := stepA
      have : Nonempty V := ⟨x⟩
      set H := R.filter fun u => ∃ b, F.Adj u b ∧ F.Adj b x with hH
      have hw : ∀ u ∈ H, ∃ b, F.Adj u b ∧ F.Adj b x := fun u hu => (mem_filter.1 hu).2
      choose! w hw1 hw2 using hw
      have hHR : H ⊆ R := filter_subset _ _
      have hdel : ∀ v, deg F (Q.erase x) v + (if F.Adj v x then 1 else 0) = deg F Q v := by
        intro v
        unfold deg
        rw [inter_erase]
        split_ifs with h
        · exact card_erase_add_one (mem_nbr.2 ⟨h, hxQ⟩)
        · rw [erase_eq_of_notMem fun h' => h (mem_nbr.1 h').1, Nat.add_zero]
      have hW : ∑ v ∈ Q.erase x, (2 * d - deg F (Q.erase x) v) + (2 * d - deg F Q x)
          = ∑ v ∈ Q, (2 * d - deg F Q v) + deg F Q x := by
        have h1 : ∑ v ∈ Q.erase x, (2 * d - deg F (Q.erase x) v)
            = ∑ v ∈ Q.erase x, ((2 * d - deg F Q v) + if F.Adj v x then 1 else 0) := by
          refine sum_congr rfl fun v _ => ?_
          have h := hdel v
          have h2 : deg F Q v ≤ d := by
            refine le_trans ?_ (hF v)
            rw [← card_neighborFinset_eq_degree]
            exact card_le_card inter_subset_left
          omega
        have h2 : ∑ v ∈ Q.erase x, (if F.Adj v x then 1 else 0) = deg F Q x := by
          rw [← card_filter]
          congr 1
          ext v
          rw [mem_filter, mem_erase, mem_nbr, F.adj_comm x v]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne, h.2⟩, h.1⟩⟩
        rw [h1, sum_add_distrib, h2, ← sum_erase_add Q (fun v => 2 * d - deg F Q v) hxQ]
        ring
      refine ih (Q.erase x) (erase_ssubset hxQ) (S ∪ H.image w) (R \ H) ?_
      refine ⟨sdiff_subset.trans hR, (erase_subset _ _).trans hQ,
        hS.trans subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
      · have hk := hcount R Q hR hQ x hxQ
        rw [← hH] at hk
        have hS' : (S ∪ H.image w).card ≤ S.card + H.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        have hR' : (R \ H).card + H.card = R.card := card_sdiff_add_card_eq_card hHR
        have h1 := Nat.mul_le_mul_left (2 * (d + 1)) hS'
        rw [← hR'] at hcost
        have e1 : 2 * (d + 1) * (S.card + H.card)
            = 2 * (d + 1) * S.card + (2 * d * H.card + 2 * H.card) := by ring
        have e2 : 2 * d * ((R \ H).card + H.card)
            = 2 * d * (R \ H).card + 2 * d * H.card := by ring
        omega
      · intro v hv
        obtain ⟨hvx, hvQ⟩ := mem_erase.1 hv
        have h1 := hpos v hvQ
        have h2 := hdel v
        by_contra h0
        split_ifs at h2 with h
        · exact hnoleaf v hvQ h.symm (by omega)
        · omega
      · intro u hu hnR
        by_cases h : u ∈ R
        · have huH : u ∈ H := by_contra fun h' => hnR (mem_sdiff.2 ⟨h, h'⟩)
          exact Or.inr ⟨w u, mem_union_right _ (mem_image_of_mem _ huH), (hw1 u huH).symm⟩
        · exact (hsafeU u hu h).imp (mem_union_left _)
            fun ⟨s, hs, h⟩ => ⟨s, mem_union_left _ hs, h⟩
      · intro y hy hyQ
        by_cases h : y = x
        · subst h
          have hu0H : u0 ∈ H := mem_filter.2 ⟨hu0, hc0⟩
          exact Or.inr ⟨w u0, mem_union_right _ (mem_image_of_mem _ hu0H), hw2 u0 hu0H⟩
        · exact (hsafeX y hy fun h' => hyQ (mem_erase.2 ⟨h, h'⟩)).imp (mem_union_left _)
            fun ⟨s, hs, h⟩ => ⟨s, mem_union_left _ hs, h⟩
      · rintro y hy ⟨u, hu, b, h1, h2⟩
        obtain ⟨huR, huH⟩ := mem_sdiff.1 hu
        refine mem_erase.2 ⟨?_, hcont y hy ⟨u, huR, b, h1, h2⟩⟩
        rintro rfl
        exact huH (mem_filter.2 ⟨huR, b, h1, h2⟩)
    by_cases stepB : ∃ x ∈ Q, ∃ y ∈ Q, F.Adj x y ∧ deg F Q x = 1 ∧ deg F Q y = 1 ∧
        Contact R x ∧ Contact R y
    · obtain ⟨x, hxQ, y, hyQ, hxy, hx1, hy1, hcx, hcy⟩ := stepB
      have : Nonempty V := ⟨x⟩
      set Cx := R.filter fun u => ∃ b, F.Adj u b ∧ F.Adj b x with hCx
      set Cy := R.filter fun u => ∃ b, F.Adj u b ∧ F.Adj b y with hCy
      set H := Cx ∪ Cy with hH
      have hHR : H ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
      have hxH : Cx.card + 1 ≤ d := hx1 ▸ hcount R Q hR hQ x hxQ
      have hyH : Cy.card + 1 ≤ d := hy1 ▸ hcount R Q hR hQ y hyQ
      have hCxne : Cx.Nonempty := by
        obtain ⟨u, hu, h⟩ := hcx
        exact ⟨u, mem_filter.2 ⟨hu, h⟩⟩
      have hCyne : Cy.Nonempty := by
        obtain ⟨u, hu, h⟩ := hcy
        exact ⟨u, mem_filter.2 ⟨hu, h⟩⟩
      set Q' := (Q.erase x).erase y with hQ'
      have hmemQ' : ∀ v, v ∈ Q' ↔ v ≠ y ∧ v ≠ x ∧ v ∈ Q := fun v => by
        rw [hQ', mem_erase, mem_erase]
      have hdeg' : ∀ v ∈ Q', deg F Q' v = deg F Q v := by
        intro v hv
        obtain ⟨hvy, hvx, hvQ⟩ := (hmemQ' v).1 hv
        refine congrArg card (Subset.antisymm (inter_subset_inter_left
          ((erase_subset _ _).trans (erase_subset _ _))) fun z hz => ?_)
        obtain ⟨hvz, hzQ⟩ := mem_nbr.1 hz
        refine mem_nbr.2 ⟨hvz, (hmemQ' z).2 ⟨?_, ?_, hzQ⟩⟩
        · rintro rfl
          exact hvx (leaf_unique hy1 hvQ hxQ hvz.symm hxy.symm)
        · rintro rfl
          exact hvy (leaf_unique hx1 hvQ hyQ hvz.symm hxy)
      have hW : ∑ v ∈ Q', (2 * d - deg F Q' v) + (2 * d - 1) + (2 * d - 1)
          = ∑ v ∈ Q, (2 * d - deg F Q v) := by
        rw [sum_congr rfl fun v hv => by rw [hdeg' v hv]]
        have hyx : y ∈ Q.erase x := mem_erase.2 ⟨hxy.ne', hyQ⟩
        rw [← sum_erase_add Q (fun v => 2 * d - deg F Q v) hxQ,
          ← sum_erase_add (Q.erase x) (fun v => 2 * d - deg F Q v) hyx, ← hQ', hx1, hy1]
      -- the selection, for either case
      have finish : ∀ Sn : Finset V, S ⊆ Sn →
          2 * (d + 1) * Sn.card + 2 * d * (R \ H).card + ∑ v ∈ Q', (2 * d - deg F Q' v)
            ≤ 2 * F.edgeFinset.card →
          (∀ u ∈ H, u ∈ Sn ∨ ∃ s ∈ Sn, F.Adj s u) →
          (x ∈ Sn ∨ ∃ s ∈ Sn, F.Adj s x) → (y ∈ Sn ∨ ∃ s ∈ Sn, F.Adj s y) →
          State Sn (R \ H) Q' := by
        intro Sn hSn hc hHs hxs hys
        have mono : ∀ z, (z ∈ S ∨ ∃ s ∈ S, F.Adj s z) → z ∈ Sn ∨ ∃ s ∈ Sn, F.Adj s z :=
          fun z h => h.imp (fun h => hSn h) fun ⟨s, hs, h⟩ => ⟨s, hSn hs, h⟩
        refine ⟨sdiff_subset.trans hR, ((erase_subset _ _).trans (erase_subset _ _)).trans hQ,
          hS.trans hSn, hc, ?_, ?_, ?_, ?_⟩
        · intro v hv
          rw [hdeg' v hv]
          exact hpos v ((hmemQ' v).1 hv).2.2
        · intro u hu hnR
          by_cases h : u ∈ R
          · exact hHs u (by_contra fun h' => hnR (mem_sdiff.2 ⟨h, h'⟩))
          · exact mono u (hsafeU u hu h)
        · intro z hz hzQ
          by_cases h1 : z = x
          · exact h1 ▸ hxs
          by_cases h2 : z = y
          · exact h2 ▸ hys
          exact mono z (hsafeX z hz fun h => hzQ ((hmemQ' z).2 ⟨h2, h1, h⟩))
        · rintro z hz ⟨u, hu, b, h1, h2⟩
          obtain ⟨huR, huH⟩ := mem_sdiff.1 hu
          refine (hmemQ' z).2 ⟨?_, ?_, hcont z hz ⟨u, huR, b, h1, h2⟩⟩
          · rintro rfl
            exact huH (mem_union_right _ (mem_filter.2 ⟨huR, b, h1, h2⟩))
          · rintro rfl
            exact huH (mem_union_left _ (mem_filter.2 ⟨huR, b, h1, h2⟩))
      have hss : Q' ⊂ Q := (erase_subset _ _).trans_ssubset (erase_ssubset hxQ)
      have hR' : (R \ H).card + H.card = R.card := card_sdiff_add_card_eq_card hHR
      have e2 : 2 * d * ((R \ H).card + H.card)
          = 2 * d * (R \ H).card + 2 * d * H.card := by ring
      rw [← hR', ← hW] at hcost
      rcases lt_or_ge H.card 2 with hH1 | hH2
      · obtain ⟨u, huC⟩ := hCxne
        have huH : u ∈ H := mem_union_left _ huC
        have hH1' : H.card = 1 := by
          have := card_pos.2 ⟨u, huH⟩
          omega
        refine ih Q' hss (insert u (insert x S)) (R \ H) (finish _
          ((subset_insert _ _).trans (subset_insert _ _)) ?_ ?_ ?_ ?_)
        · have h1 := Nat.mul_le_mul_left (2 * (d + 1))
            ((card_insert_le u (insert x S)).trans (Nat.add_le_add_right (card_insert_le x S) 1))
          have e1 : 2 * (d + 1) * (S.card + 1 + 1) = 2 * (d + 1) * S.card + (4 * d + 4) := by
            ring
          rw [hH1'] at hcost
          have hk : 2 * d - 1 + 1 = 2 * d := by omega
          nlinarith
        · intro v hv
          obtain ⟨z, hz⟩ := card_eq_one.1 hH1'
          have h1 : v = z := mem_singleton.1 (hz ▸ hv)
          have h2 : u = z := mem_singleton.1 (hz ▸ huH)
          exact Or.inl (h1.trans h2.symm ▸ mem_insert_self _ _)
        · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
        · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_self _ _), hxy⟩
      · -- two different active vertices can be assigned to `x` and `y`
        have hpair : ∃ u1 ∈ Cx, ∃ u2 ∈ Cy, u1 ≠ u2 := by
          by_contra h
          push Not at h
          obtain ⟨a, ha⟩ := hCxne
          obtain ⟨b, hb⟩ := hCyne
          have : H ⊆ {a} := by
            intro z hz
            rw [mem_singleton]
            rcases mem_union.1 hz with hz | hz
            · rw [h z hz b hb, h a ha b hb]
            · exact (h a ha z hz).symm
          have := card_le_card this
          rw [card_singleton] at this
          omega
        obtain ⟨u1, hu1, u2, hu2, hne⟩ := hpair
        have hw : ∀ u ∈ H, ∃ b, F.Adj u b ∧ (u = u1 → F.Adj b x) ∧ (u = u2 → F.Adj b y) ∧
            (F.Adj b x ∨ F.Adj b y) := by
          intro u hu
          by_cases h1 : u = u1
          · obtain ⟨b, hb1, hb2⟩ := (mem_filter.1 hu1).2
            exact ⟨b, h1 ▸ hb1, fun _ => hb2, fun h2 => absurd (h1.symm.trans h2) hne,
              Or.inl hb2⟩
          by_cases h2 : u = u2
          · obtain ⟨b, hb1, hb2⟩ := (mem_filter.1 hu2).2
            exact ⟨b, h2 ▸ hb1, fun h => absurd h h1, fun _ => hb2, Or.inr hb2⟩
          rcases mem_union.1 hu with h | h
          · obtain ⟨b, hb1, hb2⟩ := (mem_filter.1 h).2
            exact ⟨b, hb1, fun h => absurd h h1, fun h => absurd h h2, Or.inl hb2⟩
          · obtain ⟨b, hb1, hb2⟩ := (mem_filter.1 h).2
            exact ⟨b, hb1, fun h => absurd h h1, fun h => absurd h h2, Or.inr hb2⟩
        choose! w hw1 hwx hwy _ using hw
        have hu1H : u1 ∈ H := mem_union_left _ hu1
        have hu2H : u2 ∈ H := mem_union_right _ hu2
        refine ih Q' hss (S ∪ H.image w) (R \ H) (finish _ subset_union_left ?_ ?_ ?_ ?_)
        · have hS' : (S ∪ H.image w).card ≤ S.card + H.card :=
            (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
          have h1 := Nat.mul_le_mul_left (2 * (d + 1)) hS'
          have e1 : 2 * (d + 1) * (S.card + H.card)
              = 2 * (d + 1) * S.card + (2 * d * H.card + 2 * H.card) := by ring
          have hHle : H.card ≤ Cx.card + Cy.card := card_union_le _ _
          omega
        · intro u hu
          exact Or.inr ⟨w u, mem_union_right _ (mem_image_of_mem _ hu), (hw1 u hu).symm⟩
        · exact Or.inr ⟨w u1, mem_union_right _ (mem_image_of_mem _ hu1H), hwx u1 hu1H rfl⟩
        · exact Or.inr ⟨w u2, mem_union_right _ (mem_image_of_mem _ hu2H), hwy u2 hu2H rfl⟩
    refine ⟨S, R, Q, ⟨hR, hQ, hS, hcost, hpos, hsafeU, hsafeX, hcont⟩, fun x hx hc => ?_,
      fun x hx y hy hxy h1 h2 hc hc' => stepB ⟨x, hx, y, hy, hxy, h1, h2, hc, hc'⟩⟩
    by_contra h
    exact stepA ⟨x, hx, hc, fun y hy hxy h1 => h ⟨y, hy, hxy, h1⟩⟩
  obtain ⟨S, R, Q, ⟨hR, hQ, hS, hcost, hpos, hsafeU, hsafeX, hcont⟩, hleaf, hboth⟩ :=
    reduce X S2 R2 hinit
  -- final selection
  set f : V → ℕ := fun v => (Fintype.equivFin V v).val with hf
  have hfinj : Function.Injective f := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  set P := Q.filter fun v => deg F Q v = 1 ∧ ∃ w ∈ Q, F.Adj v w ∧ deg F Q w = 1 ∧
    (Contact R v ∨ (¬ Contact R w ∧ f v < f w)) with hP
  have hdegle : ∀ v, deg F Q v ≤ d := by
    intro v
    refine le_trans ?_ (hF v)
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  obtain ⟨D, hDQ, hPD, hsupp, hcov, hDcard⟩ := dominating_prescribed d hd hdom F Q P
    (filter_subset _ _) hpos (fun v _ => hdegle v)
    (fun v hv => by
      obtain ⟨_, h1, w, hw, hvw, hw1, _⟩ := mem_filter.1 hv
      refine ⟨h1, fun z hz hvz => ?_⟩
      rwa [leaf_unique h1 hz hw hvz hvw])
    (fun x hx y hy hxy hx1 hy1 => by
      have mem : ∀ a ∈ Q, ∀ b ∈ Q, F.Adj a b → deg F Q a = 1 → deg F Q b = 1 →
          (a ∈ P ↔ Contact R a ∨ (¬ Contact R b ∧ f a < f b)) := by
        intro a ha b hb hab ha1 hb1
        refine ⟨fun h => ?_, fun h => mem_filter.2 ⟨ha, ha1, b, hb, hab, hb1, h⟩⟩
        obtain ⟨_, _, w, hw, haw, _, h'⟩ := mem_filter.1 h
        rwa [leaf_unique ha1 hw hb haw hab] at h'
      rw [mem x hx y hy hxy hx1 hy1, mem y hy x hx hxy.symm hy1 hx1]
      have hne : f x ≠ f y := fun h => hxy.ne (hfinj h)
      have h1 := hboth x hx y hy hxy hx1 hy1
      by_cases hcx : Contact R x
      · simp [hcx, h1 hcx]
      by_cases hcy : Contact R y
      · simp [hcx, hcy]
      simp only [hcx, hcy, not_false_eq_true, true_and, false_or, not_lt]
      omega)
  have hcontD : ∀ x ∈ Q, Contact R x → x ∈ D := by
    intro x hx hc
    obtain ⟨y, hy, hxy, hy1⟩ := hleaf x hx hc
    by_cases hx1 : deg F Q x = 1
    · exact hPD (mem_filter.2 ⟨hx, hx1, y, hy, hxy, hy1, Or.inl hc⟩)
    · exact hsupp x hx hx1 ⟨y, hy, hxy, hy1⟩
  refine ⟨S ∪ D, ?_, fun v hv => ?_⟩
  · have h1 := Nat.mul_le_mul_left (2 * (d + 1)) (card_union_le S D)
    have h2 : 2 * ((d + 1) * (S ∪ D).card) ≤ 2 * F.edgeFinset.card := by
      have e1 : 2 * (d + 1) * (S.card + D.card)
          = 2 * (d + 1) * S.card + 2 * (d + 1) * D.card := by ring
      have e2 : 2 * ((d + 1) * (S ∪ D).card) = 2 * (d + 1) * (S ∪ D).card := by ring
      omega
    omega
  have hle : (del F (S ∪ D)).degree v ≤ F.degree v := degree_le_of_le (del_le _ _)
  have hvd : (del F (S ∪ D)).degree v = d := le_antisymm (hle.trans (hF v)) hv
  have hFd : F.degree v = d := le_antisymm (hF v) (hv.trans hle)
  have hnb : (del F (S ∪ D)).neighborFinset v = F.neighborFinset v := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · rw [mem_neighborFinset] at hw ⊢
      exact hw.1
    · rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hvd, hFd]
  have hd0 : 0 < (del F (S ∪ D)).degree v := by omega
  obtain ⟨w0, hw0⟩ := (degree_pos_iff_exists_adj _ _).1 hd0
  have hvS : v ∉ S ∪ D := hw0.2.1
  have hunsafe : ¬ (v ∈ S ∪ D ∨ ∃ s ∈ S ∪ D, F.Adj s v) := by
    rintro (h | ⟨s, hs, hsv⟩)
    · exact hvS h
    have : s ∈ (del F (S ∪ D)).neighborFinset v := by
      rw [hnb, mem_neighborFinset]; exact hsv.symm
    exact ((mem_neighborFinset _ _ _).1 this).2.2 hs
  have lift : ∀ z, (z ∈ S ∨ ∃ s ∈ S, F.Adj s z) → z ∈ S ∪ D ∨ ∃ s ∈ S ∪ D, F.Adj s z :=
    fun z h => h.imp (mem_union_left _) fun ⟨s, hs, h⟩ => ⟨s, mem_union_left _ hs, h⟩
  have hvA : v ∈ A := (hmemA v).2 hFd
  have hvR : v ∈ R := by
    by_cases hvU : v ∈ U
    · exact by_contra fun h => hunsafe (lift v (hsafeU v hvU h))
    have hvX : v ∈ X := mem_sdiff.2 ⟨hvA, hvU⟩
    have hvQ : v ∈ Q := by_contra fun h => hunsafe (lift v (hsafeX v hvX h))
    refine (hunsafe ?_).elim
    exact (hcov v hvQ).imp (mem_union_right _) fun ⟨s, hs, h⟩ => ⟨s, mem_union_right _ hs, h⟩
  refine ⟨hvd, fun b hb => ?_⟩
  have hbS : b ∉ S ∪ D := hb.2.2
  have hvb : F.Adj v b := hb.1
  have honly : ∀ z, (del F (S ∪ D)).Adj b z → z = v := by
    intro z hz
    by_contra hzv
    have hbz : F.Adj b z := hz.1
    have hzS : z ∉ S ∪ D := hz.2.2
    have hbA : b ∉ A := hwitB R hR v hvR b hvb
    by_cases hzA : z ∈ A
    · by_cases hzU : z ∈ U
      · exact hzv (huniq R hR v hvR z hzU b hvb hbz.symm)
      have hzX : z ∈ X := mem_sdiff.2 ⟨hzA, hzU⟩
      have hc : Contact R z := ⟨v, hvR, b, hvb, hbz⟩
      exact hzS (mem_union_right _ (hcontD z (hcont z hzX hc) hc))
    · have hE : s(b, z) ∈ FB.edgeFinset := by
        rw [mem_edgeFinset]
        exact ⟨hbz, hbA, hzA⟩
      rcases hBedge b z hE v (hR hvR) (Or.inl hvb) with h | h
      · exact hbS (mem_union_left _ (hS h))
      · exact hzS (mem_union_left _ (hS h))
  rw [← card_neighborFinset_eq_degree, card_eq_one]
  refine ⟨v, eq_singleton_iff_unique_mem.2 ⟨?_, fun z hz => ?_⟩⟩
  · rw [mem_neighborFinset]; exact hb.symm
  · exact honly z ((mem_neighborFinset _ _ _).1 hz)

/-- **Deletion proposition.** There is a set `S` of vertices with `(d+1)|S| ≤ e(F)` such that
every component of `F - S` is a star `K_{1,d}` or has maximum degree less than `d`, given `d ≥ 3`
and the domination statement `DomOK d`. -/
theorem deletion [Fintype V] (F : SimpleGraph V) (d : ℕ) (hd : 3 ≤ d) (hdom : DomOK.{u} d) :
    ∃ S : Finset V, (d + 1) * S.card ≤ F.edgeFinset.card ∧ Good F d S := by
  induction h : F.edgeFinset.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hbig : ∃ v, d + 1 ≤ F.degree v
    · obtain ⟨v, hv⟩ := hbig
      have hc := card_edges_del_singleton F v
      obtain ⟨S, hS, hg⟩ := ih (del F {v}).edgeFinset.card (by omega) (del F {v}) rfl
      refine ⟨insert v S, ?_, ?_⟩
      · have := Nat.mul_le_mul_left (d + 1) (card_insert_le v S)
        rw [Nat.mul_add] at this
        omega
      · unfold Good at hg ⊢
        rw [del_del_singleton] at hg
        exact hg
    · push Not at hbig
      subst h
      exact deletion_bounded F d hd hdom fun v => by have := hbig v; omega

lemma not_star_of_good [Fintype V] {F : SimpleGraph V} {d : ℕ} {S : Finset V}
    (h : Good F d S) : ¬ HasSubdividedStar (del F S) d := by
  rintro ⟨f, hstar, j, hj⟩
  have hd : d ≤ (del F S).degree (f (Sum.inr false)) := by
    rw [← card_neighborFinset_eq_degree]
    have : (univ.image fun i => f (Sum.inl i)).card = d := by
      rw [card_image_of_injective _ fun a b hab => Sum.inl.inj (f.injective hab)]
      simp
    refine this.symm.le.trans (card_le_card fun w hw => ?_)
    obtain ⟨i, _, rfl⟩ := mem_image.1 hw
    exact (mem_neighborFinset _ _ _).2 (hstar i)
  have h1 := (h _ hd).2 _ (hstar j)
  rw [← card_neighborFinset_eq_degree] at h1
  have := card_le_one.1 h1.le (f (Sum.inr false))
    ((mem_neighborFinset _ _ _).2 (hstar j).symm) (f (Sum.inr true))
    ((mem_neighborFinset _ _ _).2 hj)
  simpa using f.injective this

/-! ### Copies of the trees -/

lemma subdividedStar_isContained (n : ℕ) (G : SimpleGraph V) :
    subdividedStar n ⊑ G ↔ HasSubdividedStar G (n + 1) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨f, f.injective⟩, fun i => f.toHom.map_adj ?_, 0, f.toHom.map_adj ?_⟩
    · exact ⟨by simp, Or.inl (Or.inl ⟨rfl, i, rfl⟩)⟩
    · exact ⟨by simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨f, hstar, j, hj⟩
    set σ : Fin (n + 1) ⊕ Bool ≃ Fin (n + 1) ⊕ Bool :=
      Equiv.sumCongr (Equiv.swap 0 j) (Equiv.refl _) with hσ
    have key : ∀ a b, (a = Sum.inr false ∧ ∃ i, b = Sum.inl i) ∨
        (a = Sum.inl 0 ∧ b = Sum.inr true) → G.Adj (f (σ a)) (f (σ b)) := by
      rintro a b (⟨rfl, i, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hstar (Equiv.swap 0 j i)
      · change G.Adj (f (Sum.inl (Equiv.swap 0 j 0))) (f (Sum.inr true))
        rw [Equiv.swap_apply_left]
        exact hj
    refine ⟨⟨⟨fun a => f (σ a), fun {a b} h => ?_⟩, f.injective.comp σ.injective⟩⟩
    rcases h.2 with h | h
    · exact key a b h
    · exact (key b a h).symm

lemma arrows_subdividedStar (F : SimpleGraph V) (n t : ℕ) :
    Arrows (subdividedStar n) t F ↔ ArrowsMatchingStar F (n + 1) t := by
  simp only [Arrows, ArrowsMatchingStar, subdividedStar_isContained]

lemma subdividedStar_neighbor (n : ℕ) :
    (∀ i, (subdividedStar n).neighborFinset (Sum.inl i)
      = if i = 0 then {Sum.inr false, Sum.inr true} else {Sum.inr false}) ∧
    (subdividedStar n).neighborFinset (Sum.inr false) = univ.image Sum.inl ∧
    (subdividedStar n).neighborFinset (Sum.inr true) = {Sum.inl 0} := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · ext x
    rw [mem_neighborFinset]
    rcases x with j | b
    · split_ifs <;> simp [subdividedStar]
    · cases b <;> split_ifs with h <;> simp [subdividedStar, h]
  · ext x
    rw [mem_neighborFinset]
    rcases x with j | b
    · simp [subdividedStar]
    · cases b <;> simp [subdividedStar]
  · ext x
    rw [mem_neighborFinset]
    rcases x with j | b
    · simp [subdividedStar, eq_comm]
    · cases b <;> simp [subdividedStar]

lemma subdividedStar_degrees (n : ℕ) :
    (∀ i, (subdividedStar n).degree (Sum.inl i) = if i = 0 then 2 else 1) ∧
    (subdividedStar n).degree (Sum.inr false) = n + 1 ∧
    (subdividedStar n).degree (Sum.inr true) = 1 := by
  obtain ⟨h1, h2, h3⟩ := subdividedStar_neighbor n
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree, h1]
    split_ifs
    · rw [card_pair (by simp)]
    · rw [card_singleton]
  · rw [← card_neighborFinset_eq_degree, h2, card_image_of_injective _ Sum.inl_injective,
      card_univ, Fintype.card_fin]
  · rw [← card_neighborFinset_eq_degree, h3, card_singleton]

lemma subdividedStar_edges (n : ℕ) : Nat.card (subdividedStar n).edgeSet = n + 2 := by
  obtain ⟨h1, h2, h3⟩ := subdividedStar_degrees n
  have h := sum_degrees_eq_twice_card_edges (subdividedStar n)
  rw [Fintype.sum_sum_type, Fintype.sum_bool, h2, h3, sum_congr rfl fun i _ => h1 i] at h
  have : ∑ i : Fin (n + 1), (if i = 0 then 2 else 1) = n + 2 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, add_comm]
  rw [this] at h
  rw [← card_edges]
  omega

/-! ### The reduction from deletion to the size Ramsey number -/

lemma lower_bound [Fintype V] {H : SimpleGraph W} (q t : ℕ)
    (F : SimpleGraph V)
    (hdel : ∃ S : Finset V, q * S.card ≤ Nat.card F.edgeSet ∧ ¬ H ⊑ del F S)
    (hF : Arrows H t F) : q * t ≤ Nat.card F.edgeSet := by
  obtain ⟨S, hS, hno⟩ := hdel
  by_contra hlt
  have hSt : S.card < t := Nat.lt_of_mul_lt_mul_left (hS.trans_lt (Nat.lt_of_not_le hlt))
  have hblue : F \ (F \ del F S) = del F S := sdiff_sdiff_eq_self (del_le F S)
  rcases hF (F \ del F S) sdiff_le with ⟨f, hf⟩ | h
  · have : ∀ i : Fin t, ∃ b, f (i, b) ∈ S := by
      intro i
      obtain ⟨h1, h2⟩ := hf i
      by_contra h
      push Not at h
      exact h2 ⟨h1, h false, h true⟩
    choose b hb using this
    have := card_le_card_of_injOn (s := (univ : Finset (Fin t))) (t := S)
      (fun i => f (i, b i)) (fun i _ => hb i)
      fun i _ j _ h => (Prod.mk.inj (f.injective h)).1
    rw [card_univ, Fintype.card_fin] at this
    omega
  · rw [hblue] at h
    exact hno h

/-- `t` disjoint copies of `H`. -/
def copies (H : SimpleGraph W) (t : ℕ) : SimpleGraph (Fin t × W) where
  Adj a b := a.1 = b.1 ∧ H.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => H.loopless.irrefl a.2 h.2⟩

lemma arrows_copies (H : SimpleGraph W) (t : ℕ) : Arrows H t (copies H t) := by
  intro R hR
  by_cases h : ∀ i : Fin t, ∃ a b : W, R.Adj (i, a) (i, b)
  · choose a b hab using h
    refine Or.inl ⟨⟨fun p => (p.1, if p.2 then b p.1 else a p.1), ?_⟩, fun i => hab i⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    have hne : a i ≠ b i := fun e => (hR (hab i)).2.ne e
    cases x <;> cases y <;> simp at h2
    · rfl
    · exact absurd h2 hne
    · exact absurd h2.symm hne
    · rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨⟨⟨fun w => (i, w), fun hw => ⟨⟨rfl, hw⟩, hi _ _⟩⟩,
      fun a b h => (Prod.mk.inj h).2⟩⟩

lemma card_edges_copies [Fintype W] (H : SimpleGraph W) (t : ℕ) :
    Nat.card (copies H t).edgeSet = Nat.card H.edgeSet * t := by
  have hdeg : ∀ (i : Fin t) (w : W), (copies H t).degree (i, w) = H.degree w := by
    intro i w
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have : (copies H t).neighborFinset (i, w) = (H.neighborFinset w).image fun b => (i, b) := by
      ext ⟨j, b⟩
      simp only [mem_neighborFinset, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨b, h2, h1, rfl⟩
      · rintro ⟨c, h, rfl, rfl⟩
        exact ⟨rfl, h⟩
    rw [this, card_image_of_injective _ fun a b h => (Prod.mk.inj h).2]
  have h := sum_degrees_eq_twice_card_edges (copies H t)
  rw [Fintype.sum_prod_type] at h
  simp only [hdeg] at h
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_degrees_eq_twice_card_edges] at h
  rw [← card_edges, ← card_edges]
  nlinarith

lemma Arrows.comap {V' : Type*} {H : SimpleGraph W} {t : ℕ} {F : SimpleGraph V}
    (h : Arrows H t F) (e : V' ≃ V) : Arrows H t (F.comap e) := by
  intro R hR
  have hR' : R.comap e.symm ≤ F := fun a b hab => by
    simpa using hR hab
  rcases h _ hR' with ⟨f, hf⟩ | ⟨⟨g⟩⟩
  · exact Or.inl ⟨f.trans e.symm.toEmbedding, fun i => hf i⟩
  · refine Or.inr ⟨⟨⟨fun a => e.symm (g a), fun {a b} hab => ?_⟩,
      e.symm.injective.comp g.injective⟩⟩
    have := g.toHom.map_adj hab
    refine ⟨by simpa using this.1, this.2⟩

lemma mem_hostSizes [Fintype V] {H : SimpleGraph W} {t : ℕ} {F : SimpleGraph V}
    (h : Arrows H t F) : Nat.card F.edgeSet ∈ hostSizes H t := by
  set e := (Fintype.equivFin V).symm
  exact ⟨_, F.comap e, h.comap e, Nat.card_congr (Iso.comap e F).mapEdgeSet⟩

/-- If in every finite host `F` some set of at most `e(F)/e(H)` vertices is such that no copy of
`H` remains after removing the edges at these vertices,
then `r̂(tK₂, H) = t e(H)`, the minimum being attained. -/
theorem isLeast_of_deletion [Fintype W] {H : SimpleGraph W}
    (hdel : ∀ (n : ℕ) (F : SimpleGraph (Fin n)), ∃ S : Finset (Fin n),
      Nat.card H.edgeSet * S.card ≤ Nat.card F.edgeSet ∧ ¬ H ⊑ del F S) (t : ℕ) :
    IsLeast (hostSizes H t) (Nat.card H.edgeSet * t) := by
  refine ⟨card_edges_copies H t ▸ mem_hostSizes (arrows_copies H t), ?_⟩
  rintro m ⟨n, F, hF, rfl⟩
  exact lower_bound _ t F (hdel n F) hF

/-! ### The theorem -/

lemma deletion_fin (d : ℕ) (hd : 3 ≤ d) (hdom : DomOK.{0} d) (n : ℕ) (F : SimpleGraph (Fin n)) :
    ∃ S : Finset (Fin n), (d + 1) * S.card ≤ Nat.card F.edgeSet ∧
      ¬ HasSubdividedStar (del F S) d := by
  obtain ⟨S, hS, hg⟩ := deletion F d hd hdom
  exact ⟨S, by rwa [← card_edges], not_star_of_good hg⟩

lemma isLeast_star (d t : ℕ) (hd : 3 ≤ d) (hdom : DomOK.{0} d) :
    IsLeast (hostSizes (subdividedStar (d - 1)) t) ((d + 1) * t) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := isLeast_of_deletion (H := subdividedStar n)
    (fun m F => by
      simp only [subdividedStar_edges, subdividedStar_isContained]
      exact deletion_fin (n + 1) hd hdom m F) t
  rwa [subdividedStar_edges] at this

lemma minimum_of_domOK (d t : ℕ) (hd : 3 ≤ d) (hdom : DomOK.{0} d) :
    (∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      ArrowsMatchingStar F d t ∧ Nat.card F.edgeSet = (d + 1) * t) ∧
    ∀ (V : Type u) (F : SimpleGraph V), Finite V → ArrowsMatchingStar F d t →
      (d + 1) * t ≤ Nat.card F.edgeSet := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h := isLeast_star (n + 1) t hd hdom
  rw [Nat.add_sub_cancel] at h
  refine ⟨?_, fun V F _ hF => ?_⟩
  · obtain ⟨m, F, hF, hc⟩ := h.1
    exact ⟨m, F, (arrows_subdividedStar F n t).1 hF, hc⟩
  · have := Fintype.ofFinite V
    obtain ⟨m, F', hF', hc⟩ := mem_hostSizes ((arrows_subdividedStar F n t).2 hF)
    exact hc ▸ h.2 ⟨m, F', hF', rfl⟩

/-- For `d ≥ 5` the minimum number of edges of a host forcing a red `tK₂` or a blue `T_d` is
`(d+1)t`. No published theorem is assumed. -/
theorem size_ramsey_minimum_of_five_le (d t : ℕ) (hd : 5 ≤ d) :
    (∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      ArrowsMatchingStar F d t ∧ Nat.card F.edgeSet = (d + 1) * t) ∧
    ∀ (V : Type u) (F : SimpleGraph V), Finite V → ArrowsMatchingStar F d t →
      (d + 1) * t ≤ Nat.card F.edgeSet :=
  minimum_of_domOK d t (by omega) (domOK_of_five_le d hd)

/-- The same for every `d ≥ 3`, assuming the domination theorem of Shan, Sohn, Yuan and
Henning. -/
theorem size_ramsey_minimum (hShan : ShanDominationBound) (d t : ℕ) (hd : 3 ≤ d) :
    (∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      ArrowsMatchingStar F d t ∧ Nat.card F.edgeSet = (d + 1) * t) ∧
    ∀ (V : Type u) (F : SimpleGraph V), Finite V → ArrowsMatchingStar F d t →
      (d + 1) * t ≤ Nat.card F.edgeSet :=
  minimum_of_domOK d t hd (domOK_of_shan hShan d hd)

theorem sizeRamsey_of_five_le (d t : ℕ) (hd : 5 ≤ d) :
    sizeRamsey (subdividedStar (d - 1)) t = (d + 1) * t :=
  (isLeast_star d t (by omega) (domOK_of_five_le d hd)).csInf_eq

theorem sizeRamsey_of_shan (hShan : ShanDominationBound) (d t : ℕ) (hd : 3 ≤ d) :
    sizeRamsey (subdividedStar (d - 1)) t = (d + 1) * t :=
  (isLeast_star d t hd (domOK_of_shan hShan d hd)).csInf_eq

/-! ### Four-cycles -/

lemma cycle4_isContained (G : SimpleGraph V) :
    cycleGraph 4 ⊑ G ↔ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨f⟩
    have h : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
      fun i j h => f.toHom.map_adj h
    exact ⟨f 0, f 1, f 2, f 3, fun e => absurd (f.injective e) (by decide),
      fun e => absurd (f.injective e) (by decide), h 0 1 (by decide), h 1 2 (by decide),
      h 2 3 (by decide), h 3 0 (by decide)⟩
  · rintro ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩
    refine ⟨⟨⟨![a, b, c, d], fun {i j} h => ?_⟩, fun i j h => ?_⟩⟩
    · fin_cases i <;> fin_cases j <;>
        first
          | exact absurd h (by decide)
          | simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]
    · have n1 := h1.ne
      have n2 := h2.ne
      have n3 := h3.ne
      have n4 := h4.ne
      change ![a, b, c, d] i = ![a, b, c, d] j at h
      fin_cases i <;> fin_cases j <;> simp at h <;>
        first
          | rfl
          | exact absurd h (by assumption)
          | exact absurd h.symm (by assumption)

lemma card_edges_delete_one [Fintype V] (G : SimpleGraph V) {a b : V} (h : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have e : (G.deleteEdges {s(a, b)}).edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext z
    simp [and_comm]
  rw [e, card_erase_add_one (mem_edgeFinset.2 h)]

/-- At most `e(F)/4` vertices meet every four-cycle. -/
theorem four_cycle_deletion [Fintype V] (F : SimpleGraph V) :
    ∃ S : Finset V, 4 * S.card ≤ F.edgeFinset.card ∧ ¬ cycleGraph 4 ⊑ del F S := by
  induction h : F.edgeFinset.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  subst h
  -- delete a set `S0` of vertices and then some edges `E` on no remaining four-cycle
  have step : ∀ (S0 : Finset V) (F' : SimpleGraph V), F' ≤ F →
      F'.edgeFinset.card + 4 * S0.card ≤ F.edgeFinset.card →
      F'.edgeFinset.card < F.edgeFinset.card →
      (∀ a b c d : V, a ≠ c → b ≠ d → (del F S0).Adj a b → (del F S0).Adj b c →
        (del F S0).Adj c d → (del F S0).Adj d a → F'.Adj a b) →
      ∃ S : Finset V, 4 * S.card ≤ F.edgeFinset.card ∧ ¬ cycleGraph 4 ⊑ del F S := by
    intro S0 F' _ hc hlt hkeep
    obtain ⟨S, hS, hno⟩ := ih _ hlt F' rfl
    refine ⟨S0 ∪ S, ?_, fun hcyc => hno ?_⟩
    · have := card_union_le S0 S
      omega
    rw [cycle4_isContained] at hcyc ⊢
    obtain ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩ := hcyc
    have down : ∀ x y, (del F (S0 ∪ S)).Adj x y → (del F S0).Adj x y := fun x y h =>
      ⟨h.1, fun h' => h.2.1 (mem_union_left _ h'), fun h' => h.2.2 (mem_union_left _ h')⟩
    have k1 := hkeep a b c d hac hbd (down _ _ h1) (down _ _ h2) (down _ _ h3) (down _ _ h4)
    have k2 := hkeep b c d a hbd hac.symm (down _ _ h2) (down _ _ h3) (down _ _ h4)
      (down _ _ h1)
    have k3 := hkeep c d a b hac.symm hbd.symm (down _ _ h3) (down _ _ h4) (down _ _ h1)
      (down _ _ h2)
    have k4 := hkeep d a b c hbd.symm hac (down _ _ h4) (down _ _ h1) (down _ _ h2)
      (down _ _ h3)
    have up : ∀ x y, F'.Adj x y → (del F (S0 ∪ S)).Adj x y → (del F' S).Adj x y :=
      fun x y h h' => ⟨h, fun m => h'.2.1 (mem_union_right _ m),
        fun m => h'.2.2 (mem_union_right _ m)⟩
    exact ⟨a, b, c, d, hac, hbd, up _ _ k1 h1, up _ _ k2 h2, up _ _ k3 h3, up _ _ k4 h4⟩
  by_cases hE : ∀ a b, ¬ F.Adj a b
  · refine ⟨∅, by simp, fun h => ?_⟩
    obtain ⟨a, b, -, -, -, -, h, -⟩ := (cycle4_isContained _).1 h
    exact hE a b h.1
  push Not at hE
  obtain ⟨a0, b0, h0⟩ := hE
  by_cases hoff : ∃ a b, F.Adj a b ∧ ¬ ∃ c d, a ≠ c ∧ b ≠ d ∧ F.Adj b c ∧ F.Adj c d ∧ F.Adj d a
  · obtain ⟨a, b, hab, hno⟩ := hoff
    have hc := card_edges_delete_one F hab
    refine step ∅ (F.deleteEdges {s(a, b)}) (deleteEdges_le _)
        (by simp only [card_edges, card_empty] at *; omega)
      (by simp only [card_edges] at *; omega)
      fun x y z w hxz hyw h1 h2 h3 h4 => ?_
    refine deleteEdges_adj.2 ⟨h1.1, fun h => ?_⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno ⟨z, w, hxz, hyw, h2.1, h3.1, h4.1⟩
    · exact hno ⟨w, z, hyw, hxz, h4.1.symm, h3.1.symm, h2.1.symm⟩
  push Not at hoff
  have honcyc : ∀ a b, F.Adj a b → ∃ c d, a ≠ c ∧ b ≠ d ∧ F.Adj b c ∧ F.Adj c d ∧ F.Adj d a :=
    hoff
  by_cases hbig : ∃ v, 4 ≤ F.degree v
  · obtain ⟨v, hv⟩ := hbig
    have hc := card_edges_del_singleton F v
    exact step {v} (del F {v}) (del_le _ _)
        (by simp only [card_edges] at *; rw [card_singleton]; omega)
        (by simp only [card_edges] at *; omega)
      fun _ _ _ _ _ _ h _ _ _ => h
  push Not at hbig
  have hmem : ∀ x y, F.Adj x y → y ∈ F.neighborFinset x := fun x y h =>
    (mem_neighborFinset _ _ _).2 h
  have htwo : ∀ a b, F.Adj a b → 2 ≤ F.degree a := by
    intro a b hab
    obtain ⟨c, d, -, hbd, -, -, hda⟩ := honcyc a b hab
    rw [← card_neighborFinset_eq_degree]
    exact one_lt_card.2 ⟨b, hmem _ _ hab, d, hmem _ _ hda.symm, hbd⟩
  have honly : ∀ x y z, F.degree x = 2 → F.Adj x y → F.Adj x z → y ≠ z →
      ∀ w, F.Adj x w → w = y ∨ w = z := by
    intro x y z hx hy hz hyz w hw
    have : F.neighborFinset x = {y, z} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        rcases mem_insert.1 ht with rfl | ht
        · exact hmem _ _ hy
        · rw [mem_singleton.1 ht]; exact hmem _ _ hz
      · rw [card_neighborFinset_eq_degree, hx, card_pair hyz]
    have := hmem _ _ hw
    simp_all
  by_cases hmix : ∃ v u, F.Adj v u ∧ F.degree v = 3 ∧ F.degree u = 2
  · obtain ⟨v, u, hvu, hv, hu⟩ := hmix
    obtain ⟨w, hw⟩ : ∃ w, w ∈ (F.neighborFinset u).erase v := by
      refine card_pos.1 ?_
      rw [card_erase_of_mem (hmem _ _ hvu.symm), card_neighborFinset_eq_degree, hu]
      omega
    obtain ⟨hwv, huw⟩ := mem_erase.1 hw
    rw [mem_neighborFinset] at huw
    have huw' : (del F {v}).Adj u w := by
      refine ⟨huw, ?_, ?_⟩ <;> rw [mem_singleton]
      exacts [hvu.ne', hwv]
    have hc := card_edges_del_singleton F v
    have hc' := card_edges_delete_one _ huw'
    refine step {v} ((del F {v}).deleteEdges {s(u, w)}) ((deleteEdges_le _).trans (del_le _ _))
      (by simp only [card_edges] at *; rw [card_singleton]; omega)
      (by simp only [card_edges] at *; omega)
      fun x y z t hxz hyt h1 h2 h3 h4 => ?_
    refine deleteEdges_adj.2 ⟨h1, fun h => ?_⟩
    -- after deleting `v`, the vertex `u` has only one neighbour
    have key : ∀ p r, (del F {v}).Adj u p → (del F {v}).Adj u r → p = r := by
      intro p r hp hr
      have hpv : p ≠ v := by simpa using hp.2.2
      have hrv : r ≠ v := by simpa using hr.2.2
      have h1 := honly u v w hu hvu.symm huw hwv.symm p hp.1
      have h2 := honly u v w hu hvu.symm huw hwv.symm r hr.1
      rw [h1.resolve_left hpv, h2.resolve_left hrv]
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hyt (key _ _ h1 h4.symm)
    · exact hxz (key _ _ h1.symm h2)
  push Not at hmix
  by_cases hdeg2 : ∃ a b, F.Adj a b ∧ F.degree a = 2
  · obtain ⟨a, b, hab, ha⟩ := hdeg2
    obtain ⟨c, d, hac, hbd, hbc, hcd, hda⟩ := honcyc a b hab
    have next : ∀ x y, F.Adj x y → F.degree x = 2 → F.degree y = 2 := by
      intro x y hxy hx
      have h1 := htwo y x hxy.symm
      have h2 := hbig y
      have h3 := hmix y x hxy.symm
      omega
    have hb := next a b hab ha
    have hc := next b c hbc hb
    have hd := next c d hcd hc
    -- the four-cycle `abcd` is a whole component
    have c1 := card_edges_del_singleton F a
    have c2 := card_edges_del_singleton (del F {a}) b
    have c3 := card_edges_del_singleton (del (del F {a}) {b}) c
    have d2 : 0 < (del F {a}).degree b := by
      rw [degree_pos_iff_exists_adj]
      exact ⟨c, hbc, by simpa using hab.ne', by simpa using hac.symm⟩
    have d3 : 0 < (del (del F {a}) {b}).degree c := by
      rw [degree_pos_iff_exists_adj]
      refine ⟨d, ⟨hcd, ?_, ?_⟩, ?_, ?_⟩ <;> rw [mem_singleton]
      exacts [hac.symm, hda.ne, hbc.ne', hbd.symm]
    refine step {a} (del (del (del F {a}) {b}) {c})
      ((del_le _ _).trans ((del_le _ _).trans (del_le _ _)))
      (by simp only [card_edges] at *; rw [card_singleton]; omega)
      (by simp only [card_edges] at *; omega)
      fun x y z t hxz hyt h1 h2 h3 h4 => ?_
    have outside : ∀ x y z t : V, x ≠ z → y ≠ t → (del F {a}).Adj x y → (del F {a}).Adj y z →
        (del F {a}).Adj z t → (del F {a}).Adj t x → x ≠ b ∧ x ≠ c ∧ x ≠ d := by
      intro x y z t hxz hyt h1 h2 h3 h4
      have na : ∀ p q, (del F {a}).Adj p q → p ≠ a ∧ q ≠ a := fun p q h =>
        ⟨by simpa using h.2.1, by simpa using h.2.2⟩
      have nxy := na _ _ h1
      have nzt := na _ _ h3
      have nbrb : ∀ p, F.Adj b p → p ≠ a → p = c := fun p hp hpa =>
        (honly b a c hb hab.symm hbc hac p hp).resolve_left hpa
      have nbrd : ∀ p, F.Adj d p → p ≠ a → p = c := fun p hp hpa =>
        (honly d a c hd hda hcd.symm hac p hp).resolve_left hpa
      have xb : x ≠ b := by
        rintro rfl
        exact hyt ((nbrb y h1.1 nxy.2).trans (nbrb t h4.1.symm nzt.2).symm)
      have xd : x ≠ d := by
        rintro rfl
        exact hyt ((nbrd y h1.1 nxy.2).trans (nbrd t h4.1.symm nzt.2).symm)
      refine ⟨xb, ?_, xd⟩
      intro hxc
      have nc : ∀ p, F.Adj c p → p = b ∨ p = d := honly c b d hc hbc.symm hcd hbd
      have hy := nc y (hxc ▸ h1.1)
      have ht := nc t (hxc ▸ h4.1.symm)
      have low : ∀ p, p = b ∨ p = d → F.Adj p z → z = c := by
        rintro p (rfl | rfl) hp
        exacts [nbrb z hp nzt.1, nbrd z hp nzt.1]
      exact hxz (hxc.trans (low y hy h2.1).symm)
    have ox := outside x y z t hxz hyt h1 h2 h3 h4
    have oy := outside y z t x hyt hxz.symm h2 h3 h4 h1
    refine ⟨⟨h1, ?_, ?_⟩, ?_, ?_⟩ <;> rw [mem_singleton]
    exacts [ox.1, oy.1, ox.2.1, oy.2.1]
  push Not at hdeg2
  -- every non-isolated vertex now has degree three
  have three : ∀ a b, F.Adj a b → F.degree a = 3 := by
    intro a b hab
    have := htwo a b hab
    have := hbig a
    have := hdeg2 a b hab
    omega
  obtain ⟨c0, d0, hac, hbd, h2, h3, h4⟩ := honcyc a0 b0 h0
  -- the case of a chord
  have chord : ∀ a b c d : V, a ≠ c → b ≠ d → F.Adj a b → F.Adj b c → F.Adj c d →
      F.Adj d a → F.Adj a c →
      ∃ S : Finset V, 4 * S.card ≤ F.edgeFinset.card ∧ ¬ cycleGraph 4 ⊑ del F S := by
    intro a b c d hac hbd hab hbc hcd hda hch
    have hch' : (del F {b}).Adj a c := by
      refine ⟨hch, ?_, ?_⟩ <;> rw [mem_singleton]
      exacts [hab.ne, hbc.ne']
    have c1 := card_edges_del_singleton F b
    have hb := three b c hbc
    have c2 := card_edges_delete_one _ hch'
    refine step {b} ((del F {b}).deleteEdges {s(a, c)}) ((deleteEdges_le _).trans (del_le _ _))
      (by simp only [card_edges] at *; rw [card_singleton]; omega)
      (by simp only [card_edges] at *; omega)
      fun x y z t hxz hyt h1 h2 h3 h4 => ?_
    refine deleteEdges_adj.2 ⟨h1, fun h => ?_⟩
    have nbr : ∀ p q : V, F.Adj p b → F.Adj p q → F.Adj p d → q ≠ b → q ≠ d →
        F.degree p = 3 → ∀ r, (del F {b}).Adj p r → r = q ∨ r = d := by
      intro p q hpb hpq hpd hqb hqd hp r hr
      have hrb : r ≠ b := by simpa using hr.2.2
      have h3 : F.neighborFinset p = {b, q, d} := by
        symm
        refine eq_of_subset_of_card_le ?_ ?_
        · intro s hs
          simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          exacts [hmem _ _ hpb, hmem _ _ hpq, hmem _ _ hpd]
        · rw [card_neighborFinset_eq_degree, hp,
            card_eq_three.2 ⟨b, q, d, hqb.symm, hbd, hqd, rfl⟩]
      have := hmem _ _ hr.1
      rw [h3] at this
      simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left hrb
    have na := nbr a c hab hch hda.symm hbc.ne' hcd.ne (three a b hab)
    have nc := nbr c a hbc.symm hch.symm hcd hab.ne hda.ne' (three c d hcd)
    have nocyc : ∀ z t : V, a ≠ z → c ≠ t → (del F {b}).Adj c z → (del F {b}).Adj z t →
        (del F {b}).Adj t a → False := by
      intro z t haz hct h2 h3 h4
      have hz := (nc z h2).resolve_left haz.symm
      have ht := (na t h4.symm).resolve_left hct.symm
      exact h3.ne (hz.trans ht.symm)
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nocyc z t hxz hyt h2 h3 h4
    · exact nocyc t z hyt hxz h4.symm h3.symm h2.symm
  by_cases hch1 : F.Adj a0 c0
  · exact chord a0 b0 c0 d0 hac hbd h0 h2 h3 h4 hch1
  by_cases hch2 : F.Adj b0 d0
  · exact chord b0 c0 d0 a0 hbd hac.symm h2 h3 h4 h0 hch2
  -- no chord: delete two opposite vertices and the two pendant edges
  have pend : ∀ p : V, F.Adj p a0 → F.Adj p c0 → F.degree p = 3 →
      ∃ w, F.Adj p w ∧ w ≠ a0 ∧ w ≠ c0 ∧
        ∀ r, (del F {a0, c0}).Adj p r → r = w := by
    intro p hpa hpc hp
    have hsub : {a0, c0} ⊆ F.neighborFinset p := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact hmem _ _ hpa
      · rw [mem_singleton.1 hs]; exact hmem _ _ hpc
    have h1 : (F.neighborFinset p \ {a0, c0}).card = 1 := by
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hp, card_pair hac]
    obtain ⟨w, hw⟩ := card_eq_one.1 h1
    have hwm : w ∈ F.neighborFinset p \ {a0, c0} := by simp [hw]
    rw [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or] at hwm
    refine ⟨w, hwm.1, hwm.2.1, hwm.2.2, fun r hr => ?_⟩
    have : r ∈ F.neighborFinset p \ {a0, c0} := mem_sdiff.2 ⟨hmem _ _ hr.1, hr.2.2⟩
    rwa [hw, mem_singleton] at this
  obtain ⟨wb, hbw, hwa, hwc, honb⟩ := pend b0 h0.symm h2 (three b0 c0 h2)
  obtain ⟨wd, hdw, hwa', hwc', hond⟩ := pend d0 h4 h3.symm (three d0 a0 h4)
  have c1 := card_edges_del_singleton F a0
  have c2 := card_edges_del_singleton (del F {a0}) c0
  have ha3 := three a0 b0 h0
  have hc3 := three c0 d0 h3
  have hdc : (del F {a0}).degree c0 = F.degree c0 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext r
    rw [mem_neighborFinset, mem_neighborFinset]
    refine ⟨fun h => h.1, fun h => ⟨h, by simpa using hac.symm, ?_⟩⟩
    rw [mem_singleton]
    rintro rfl
    exact hch1 h.symm
  have e2 : del (del F {a0}) {c0} = del F {a0, c0} := del_del_singleton _ _ _
  have e2' : (del (del F {a0}) {c0}).edgeFinset.card = (del F {a0, c0}).edgeFinset.card := by
    congr 1
    ext z
    simp [e2]
  have nb : b0 ∉ ({a0, c0} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h0.ne', h2.ne⟩
  have nd : d0 ∉ ({a0, c0} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h4.ne, h3.ne'⟩
  have e3 : (del F {a0, c0}).Adj b0 wb := ⟨hbw, nb, by simp [hwa, hwc]⟩
  have c3 := card_edges_delete_one _ e3
  have e4 : ((del F {a0, c0}).deleteEdges {s(b0, wb)}).Adj d0 wd := by
    refine deleteEdges_adj.2 ⟨⟨hdw, nd, by simp [hwa', hwc']⟩, fun h => ?_⟩
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨h, h'⟩
    · exact hbd h.symm
    · rw [← h] at hbw
      exact hch2 hbw
  have c4 := card_edges_delete_one _ e4
  refine step {a0, c0} (((del F {a0, c0}).deleteEdges {s(b0, wb)}).deleteEdges {s(d0, wd)})
    ((deleteEdges_le _).trans ((deleteEdges_le _).trans (del_le _ _)))
    (by simp only [card_edges] at *; rw [card_pair hac]; omega)
    (by simp only [card_edges] at *; omega)
    fun x y z t hxz hyt h1 h2' h3' h4' => ?_
  have leaf : ∀ x y z t : V, x ≠ z → y ≠ t → (del F {a0, c0}).Adj x y →
      (del F {a0, c0}).Adj y z → (del F {a0, c0}).Adj z t → (del F {a0, c0}).Adj t x →
      x ≠ b0 ∧ x ≠ d0 := by
    intro x y z t _ hyt k1 _ _ k4
    constructor
    · rintro rfl
      exact hyt ((honb y k1).trans (honb t k4.symm).symm)
    · rintro rfl
      exact hyt ((hond y k1).trans (hond t k4.symm).symm)
  have lx := leaf x y z t hxz hyt h1 h2' h3' h4'
  have ly := leaf y z t x hyt hxz.symm h2' h3' h4' h1
  refine deleteEdges_adj.2 ⟨deleteEdges_adj.2 ⟨h1, fun h => ?_⟩, fun h => ?_⟩
  · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨-, h⟩
    exacts [lx.1 h, ly.1 h]
  · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨-, h⟩
    exacts [lx.2 h, ly.2 h]

theorem sizeRamsey_four_cycle (t : ℕ) : sizeRamsey (cycleGraph 4) t = 4 * t := by
  have h4 : Nat.card (cycleGraph 4).edgeSet = 4 := by
    have h := sum_degrees_eq_twice_card_edges (cycleGraph 4)
    rw [sum_congr rfl fun v _ => cycleGraph_degree_three_le (n := 1) (v := v), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] at h
    simp only [card_edges] at h
    omega
  have h := isLeast_of_deletion (H := cycleGraph 4)
    (fun n F => by
      rw [h4, ← card_edges F]
      exact four_cycle_deletion F) t
  rw [h4] at h
  exact h.csInf_eq

/-! ### Deletion for `d ≥ 5`, and for `d ≥ 3` from the domination theorem -/

/-- The deletion proposition for `d ≥ 5`. -/
theorem deletion_of_five_le [Fintype V] (F : SimpleGraph V) (d : ℕ) (hd : 5 ≤ d) :
    ∃ S : Finset V, (d + 1) * S.card ≤ F.edgeFinset.card ∧ Good F d S :=
  deletion F d (by omega) (domOK_of_five_le d hd)

/-- The deletion proposition for `d ≥ 3`, assuming the domination theorem. -/
theorem deletion_of_shan (hShan : ShanDominationBound) [Fintype V] (F : SimpleGraph V) (d : ℕ)
    (hd : 3 ≤ d) :
    ∃ S : Finset V, (d + 1) * S.card ≤ F.edgeFinset.card ∧ Good F d S :=
  deletion F d hd (domOK_of_shan hShan d hd)

/-! ### The limit of `r̂(tK₂, H) / (t e(H))` -/

lemma sizeRamsey_mem [Fintype W] (H : SimpleGraph W) (t : ℕ) : sizeRamsey H t ∈ hostSizes H t :=
  Nat.sInf_mem ⟨_, mem_hostSizes (arrows_copies H t)⟩

lemma sizeRamsey_le [Fintype V] {H : SimpleGraph W} {t : ℕ} {F : SimpleGraph V}
    (h : Arrows H t F) : sizeRamsey H t ≤ Nat.card F.edgeSet :=
  Nat.sInf_le (mem_hostSizes h)

lemma sizeRamsey_le_mul [Fintype W] (H : SimpleGraph W) (t : ℕ) :
    sizeRamsey H t ≤ t * Nat.card H.edgeSet := by
  rw [mul_comm, ← card_edges_copies H t]
  exact sizeRamsey_le (arrows_copies H t)

lemma sizeRamsey_one [Fintype W] (H : SimpleGraph W) : sizeRamsey H 1 = Nat.card H.edgeSet := by
  refine le_antisymm (by simpa using sizeRamsey_le_mul H 1) ?_
  obtain ⟨n, F, hF, hc⟩ := sizeRamsey_mem H 1
  rcases hF ⊥ bot_le with ⟨f, hf⟩ | h
  · exact (hf 0).elim
  · rw [sdiff_bot] at h
    obtain ⟨g⟩ := h
    rw [← hc]
    exact Nat.card_le_card_of_injective _ (Hom.mapEdgeSet.injective g.toHom g.injective)

lemma card_edges_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (F₁ : SimpleGraph V₁)
    (F₂ : SimpleGraph V₂) :
    Nat.card (F₁ ⊕g F₂).edgeSet = Nat.card F₁.edgeSet + Nat.card F₂.edgeSet := by
  have h1 : ∀ a, (F₁ ⊕g F₂).degree (Sum.inl a) = F₁.degree a := by
    intro a
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have : (F₁ ⊕g F₂).neighborFinset (Sum.inl a) = (F₁.neighborFinset a).image Sum.inl := by
      ext (b | b) <;> simp
    rw [this, card_image_of_injective _ Sum.inl_injective]
  have h2 : ∀ a, (F₁ ⊕g F₂).degree (Sum.inr a) = F₂.degree a := by
    intro a
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have : (F₁ ⊕g F₂).neighborFinset (Sum.inr a) = (F₂.neighborFinset a).image Sum.inr := by
      ext (b | b) <;> simp
    rw [this, card_image_of_injective _ Sum.inr_injective]
  have key : 2 * (F₁ ⊕g F₂).edgeFinset.card
      = 2 * F₁.edgeFinset.card + 2 * F₂.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges,
      ← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    exact congr_arg₂ (· + ·) (sum_congr rfl fun a _ => by convert h1 a)
      (sum_congr rfl fun a _ => by convert h2 a)
  simp only [card_edges] at key
  omega

lemma Arrows.sum {V₁ V₂ : Type*} {H : SimpleGraph W} {s t : ℕ} {F₁ : SimpleGraph V₁}
    {F₂ : SimpleGraph V₂} (h₁ : Arrows H s F₁) (h₂ : Arrows H t F₂) :
    Arrows H (s + t) (F₁ ⊕g F₂) := by
  intro R hR
  rcases h₁ (R.comap Sum.inl) (fun a b h => by simpa using hR h) with ⟨f, hf⟩ | ⟨⟨g⟩⟩
  swap
  · exact Or.inr ⟨⟨⟨fun a => Sum.inl (g a), fun {a b} h =>
      ⟨by simpa using (g.toHom.map_adj h).1, (g.toHom.map_adj h).2⟩⟩,
      Sum.inl_injective.comp g.injective⟩⟩
  rcases h₂ (R.comap Sum.inr) (fun a b h => by simpa using hR h) with ⟨f', hf'⟩ | ⟨⟨g⟩⟩
  swap
  · exact Or.inr ⟨⟨⟨fun a => Sum.inr (g a), fun {a b} h =>
      ⟨by simpa using (g.toHom.map_adj h).1, (g.toHom.map_adj h).2⟩⟩,
      Sum.inr_injective.comp g.injective⟩⟩
  refine Or.inl ?_
  let e : Fin (s + t) × Bool ≃ (Fin s × Bool) ⊕ (Fin t × Bool) :=
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.sumProdDistrib _ _ _)
  refine ⟨e.toEmbedding.trans (f.sumMap f'), fun i => ?_⟩
  change R.Adj (Sum.map f f' (e (i, false))) (Sum.map f f' (e (i, true)))
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with j | j
  · have : ∀ b, e (finSumFinEquiv (Sum.inl j), b) = Sum.inl (j, b) := fun b => by
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.symm_apply_apply]
      rfl
    rw [this, this]
    exact hf j
  · have : ∀ b, e (finSumFinEquiv (Sum.inr j), b) = Sum.inr (j, b) := fun b => by
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.symm_apply_apply]
      rfl
    rw [this, this]
    exact hf' j

lemma sizeRamsey_add [Fintype W] (H : SimpleGraph W) (s t : ℕ) :
    sizeRamsey H (s + t) ≤ sizeRamsey H s + sizeRamsey H t := by
  obtain ⟨n, F, hF, hc⟩ := sizeRamsey_mem H s
  obtain ⟨m, F', hF', hc'⟩ := sizeRamsey_mem H t
  rw [← hc, ← hc', ← card_edges_sum F F']
  exact sizeRamsey_le (hF.sum hF')

/-- The limit `r̂_∞(H) = lim r̂(tK₂, H)/(t e(H))` exists, it is at most every term, and it equals
one exactly when `r̂(tK₂, H) = t e(H)` for all `t ≥ 1`. -/
theorem ratio_limit [Fintype W] (H : SimpleGraph W) (hH : ∃ a b, H.Adj a b) :
    ∃ ρ : ℝ, Filter.Tendsto
        (fun t : ℕ => (sizeRamsey H t : ℝ) / (t * Nat.card H.edgeSet)) Filter.atTop (nhds ρ) ∧
      (∀ t : ℕ, 1 ≤ t → ρ ≤ (sizeRamsey H t : ℝ) / (t * Nat.card H.edgeSet)) ∧
      (ρ = 1 ↔ ∀ t : ℕ, 1 ≤ t → sizeRamsey H t = t * Nat.card H.edgeSet) := by
  have he : 0 < Nat.card H.edgeSet := by
    obtain ⟨a, b, hab⟩ := hH
    have : Nonempty H.edgeSet := ⟨⟨s(a, b), hab⟩⟩
    exact Nat.card_pos
  have he' : (0 : ℝ) < Nat.card H.edgeSet := by exact_mod_cast he
  set u : ℕ → ℝ := fun t => (sizeRamsey H t : ℝ) with hu
  have hsub : Subadditive u := fun s t => by
    simp only [hu]
    exact_mod_cast sizeRamsey_add H s t
  have hbdd : BddBelow (Set.range fun n => u n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim := (hsub.tendsto_lim hbdd).div_const (Nat.card H.edgeSet : ℝ)
  simp only [div_div] at hlim
  have hle : ∀ t : ℕ, 1 ≤ t → hsub.lim / Nat.card H.edgeSet
      ≤ (sizeRamsey H t : ℝ) / (t * Nat.card H.edgeSet) := by
    intro t ht
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hsub.lim_le_div hbdd (by omega)) he'.le
  refine ⟨_, hlim, hle, fun h t ht => ?_, fun h => ?_⟩
  · have h1 := hle t ht
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    rw [h, le_div_iff₀ (by positivity), one_mul] at h1
    have h2 : t * Nat.card H.edgeSet ≤ sizeRamsey H t := by exact_mod_cast h1
    exact le_antisymm (sizeRamsey_le_mul H t) h2
  · refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    simp only [hu]
    rw [h t ht, Nat.cast_mul, div_self (by positivity)]

/-! ### Connected bipartite graphs of order `n`, maximum degree `n - 2` and ratio one -/

/-- A connected bipartite graph of order `n` with maximum degree `n - 2` such that
`r̂(tK₂, G) = t e(G)` for all `t`, so that `r̂_∞(G) = 1`. -/
def RatioOneExample (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.Colorable 2 ∧ G.maxDegree = n - 2 ∧
    (∀ t, sizeRamsey G t = t * Nat.card G.edgeSet) ∧
    Filter.Tendsto (fun t : ℕ => (sizeRamsey G t : ℝ) / (t * Nat.card G.edgeSet))
      Filter.atTop (nhds 1)

lemma ratioOne_of [Fintype W] (G : SimpleGraph W) (n : ℕ) (hn : Fintype.card W = n)
    (hc : G.Connected) (h2 : G.Colorable 2) (hΔ : G.maxDegree = n - 2) (he : ∃ a b, G.Adj a b)
    (h : ∀ t, sizeRamsey G t = t * Nat.card G.edgeSet) : RatioOneExample n := by
  set e := (Fintype.equivFinOfCardEq hn).symm
  set G' := G.comap e with hG'
  have iso : G' ≃g G := Iso.comap e G
  have hsize : ∀ t, sizeRamsey G' t = sizeRamsey G t := by
    intro t
    have : hostSizes G' t = hostSizes G t := by
      have key : ∀ (m : ℕ) (F : SimpleGraph (Fin m)), Arrows G' t F ↔ Arrows G t F := by
        intro m F
        refine forall₂_congr fun R _ => or_congr_right ⟨fun h => ?_, fun h => ?_⟩
        · exact IsContained.trans ⟨iso.symm.toCopy⟩ h
        · exact IsContained.trans ⟨iso.toCopy⟩ h
      simp only [hostSizes, key]
    rw [sizeRamsey, sizeRamsey, this]
  have hcard : Nat.card G'.edgeSet = Nat.card G.edgeSet := Nat.card_congr iso.mapEdgeSet
  have hsz : ∀ t, sizeRamsey G' t = t * Nat.card G'.edgeSet := fun t => by
    rw [hsize, hcard, h]
  have he' : ∃ a b, G'.Adj a b := by
    obtain ⟨a, b, hab⟩ := he
    exact ⟨e.symm a, e.symm b, by simpa [hG'] using hab⟩
  obtain ⟨ρ, hρ, _, hiff⟩ := ratio_limit G' he'
  have h1 : ρ = 1 := hiff.2 fun t _ => hsz t
  refine ⟨G', (Iso.connected_iff iso).2 hc, h2.of_hom iso.toHom, ?_, hsz, h1 ▸ hρ⟩
  rw [← hΔ]
  exact iso.maxDegree_eq

lemma ratioOne_tree (n : ℕ) (hn : 4 ≤ n)
    (h : ∀ t, sizeRamsey (subdividedStar (n - 3)) t = (n - 1) * t) : RatioOneExample n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨d1, d2, d3⟩ := subdividedStar_degrees k
  have hadj : ∀ i, (subdividedStar k).Adj (Sum.inr false) (Sum.inl i) := fun i =>
    ⟨by simp, Or.inl (Or.inl ⟨rfl, i, rfl⟩)⟩
  have hadj' : (subdividedStar k).Adj (Sum.inl 0) (Sum.inr true) :=
    ⟨by simp, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  refine ratioOne_of (subdividedStar k) _ (by simp) ?_ ?_ ?_ ⟨_, _, hadj 0⟩ fun t => ?_
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inr false, ?_⟩
    rintro (i | b)
    · exact (hadj i).reachable
    · cases b
      · exact Reachable.refl _
      · exact (hadj 0).reachable.trans hadj'.reachable
  · refine ⟨Coloring.mk (Sum.elim (fun _ => 1) fun _ => 0) ?_⟩
    rintro a b ⟨-, (⟨rfl, i, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, i, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp
  · refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ ?_) ?_
    · rintro (i | b)
      · rw [d1]; split_ifs <;> omega
      · cases b
        · rw [d2]; omega
        · rw [d3]; omega
    · exact le_trans (by rw [d2]; omega) (degree_le_maxDegree _ (Sum.inr false))
  · rw [h, subdividedStar_edges, mul_comm]
    congr 2

lemma ratioOne_four : RatioOneExample 4 := by
  have h4 : Nat.card (cycleGraph 4).edgeSet = 4 := by
    have h := sum_degrees_eq_twice_card_edges (cycleGraph 4)
    rw [sum_congr rfl fun v _ => cycleGraph_degree_three_le (n := 1) (v := v), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] at h
    simp only [card_edges] at h
    omega
  refine ratioOne_of (cycleGraph 4) 4 (by simp) connected_cycleGraph_add_one ?_ ?_
    ⟨0, 1, cycleGraph_adj.2 (by decide)⟩ fun t => by rw [sizeRamsey_four_cycle, h4, mul_comm]
  · have col : ∀ a b : Fin 4, a - b = 1 ∨ b - a = 1 → (![0, 1, 0, 1] a : Fin 2) ≠ ![0, 1, 0, 1] b :=
      by decide
    exact ⟨Coloring.mk ![0, 1, 0, 1] fun h => col _ _ (cycleGraph_adj.1 h)⟩
  · have key : (cycleGraph 4).maxDegree = 2 := by decide
    convert key

/-- Orders `4` and at least `7`, with no published theorem assumed. -/
theorem ratio_one_examples (n : ℕ) (hn : n = 4 ∨ 7 ≤ n) : RatioOneExample n := by
  rcases hn with rfl | hn
  · exact ratioOne_four
  refine ratioOne_tree n (by omega) fun t => ?_
  have := sizeRamsey_of_five_le (n - 2) t (by omega)
  rwa [show n - 2 - 1 = n - 3 by omega, show n - 2 + 1 = n - 1 by omega] at this

/-- Every order `n ≥ 4`, assuming the domination theorem. -/
theorem ratio_one_examples_of_shan (hShan : ShanDominationBound) (n : ℕ) (hn : 4 ≤ n) :
    RatioOneExample n := by
  rcases eq_or_lt_of_le hn with rfl | hn
  · exact ratioOne_four
  refine ratioOne_tree n (by omega) fun t => ?_
  have := sizeRamsey_of_shan hShan (n - 2) t (by omega)
  rwa [show n - 2 - 1 = n - 3 by omega, show n - 2 + 1 = n - 1 by omega] at this

/-! ### Small orders, and why the trees start at five vertices -/

/-- A connected graph on two or three vertices has a universal vertex. -/
theorem universal_vertex_of_small (n : ℕ) (hn : n = 2 ∨ n = 3) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ∃ v, ∀ u, u ≠ v → G.Adj v u := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hpos : ∀ v, 0 < G.degree v := fun v => hG.preconnected.degree_pos_of_nontrivial v
  by_contra h
  push Not at h
  have hlt : ∀ v, G.degree v < n - 1 := by
    intro v
    obtain ⟨u, hu, hnu⟩ := h v
    have : G.neighborFinset v ⊂ univ.erase v := by
      refine ⟨fun w hw => mem_erase.2 ⟨((mem_neighborFinset _ _ _).1 hw).ne', mem_univ _⟩,
        fun hs => hnu ?_⟩
      exact (mem_neighborFinset _ _ _).1 (hs (mem_erase.2 ⟨hu, mem_univ _⟩))
    simpa using card_lt_card this
  rcases hn with rfl | rfl
  · have := hpos 0
    have := hlt 0
    omega
  · have h1 : ∀ v, G.degree v = 1 := fun v => by
      have := hpos v
      have := hlt v
      omega
    have h2 := sum_degrees_eq_twice_card_edges G
    rw [sum_congr rfl fun v _ => h1 v] at h2
    simp at h2
    omega

/-- `C₅ → (2K₂, P₄)`. -/
theorem five_cycle_arrows_path : Arrows (pathGraph 4) 2 (cycleGraph 5) := by
  intro R _
  have tab : ∀ b : Fin 5 → Bool, (∀ i, ¬ (b i = true ∧ b (i + 2) = true)) →
      ∃ v, ∀ i, b i = true → i = v ∨ i + 1 = v := by decide
  set b : Fin 5 → Bool := fun i => decide (R.Adj i (i + 1)) with hb
  by_cases h : ∃ i, b i = true ∧ b (i + 2) = true
  · obtain ⟨i, h1, h2⟩ := h
    simp only [hb, decide_eq_true_eq] at h1 h2
    have inj : ∀ i : Fin 5, Function.Injective fun p : Fin 2 × Bool =>
        i + (if p.1 = 0 then 0 else 2) + (if p.2 then 1 else 0) := by decide
    refine Or.inl ⟨⟨_, inj i⟩, fun j => ?_⟩
    fin_cases j
    · simpa using h1
    · simpa using h2
  · obtain ⟨v, hv⟩ := tab b fun i hi => h ⟨i, hi⟩
    have inj : ∀ v : Fin 5, Function.Injective fun j : Fin 4 => v + 1 + j.castSucc := by decide
    have adj : ∀ v : Fin 5, ∀ j k : Fin 4, j.val + 1 = k.val →
        (cycleGraph 5).Adj (v + 1 + j.castSucc) (v + 1 + k.castSucc) ∧
        v + 1 + k.castSucc = v + 1 + j.castSucc + 1 ∧
        ¬ (v + 1 + j.castSucc = v ∨ v + 1 + j.castSucc + 1 = v) := by decide
    have blue : ∀ j k : Fin 4, j.val + 1 = k.val →
        (cycleGraph 5 \ R).Adj (v + 1 + j.castSucc) (v + 1 + k.castSucc) := by
      intro j k hjk
      obtain ⟨h1, h2, h3⟩ := adj v j k hjk
      refine ⟨h1, fun hr => h3 (hv _ ?_)⟩
      rw [hb, decide_eq_true_eq, ← h2]
      exact hr
    refine Or.inr ⟨⟨⟨fun j => v + 1 + j.castSucc, fun {j k} hjk => ?_⟩, inj v⟩⟩
    rcases pathGraph_adj.1 hjk with h | h
    · exact blue j k h
    · exact (blue k j h).symm

/-- `r̂(2K₂, P₄) ≤ 5`, so the limit ratio of `P₄` is at most `5/6`. -/
theorem path4_ratio_le :
    sizeRamsey (pathGraph 4) 2 ≤ 5 ∧
      ∀ ρ : ℝ, Filter.Tendsto
        (fun t : ℕ => (sizeRamsey (pathGraph 4) t : ℝ) / (t * Nat.card (pathGraph 4).edgeSet))
        Filter.atTop (nhds ρ) → ρ ≤ 5 / 6 := by
  have h5 : Nat.card (cycleGraph 5).edgeSet = 5 := by
    have h := sum_degrees_eq_twice_card_edges (cycleGraph 5)
    rw [sum_congr rfl fun v _ => cycleGraph_degree_three_le (n := 2) (v := v), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] at h
    simp only [card_edges] at h
    omega
  have h3 : Nat.card (pathGraph 4).edgeSet = 3 := by
    have h := sum_degrees_eq_twice_card_edges (pathGraph 4)
    have : ∑ v, (pathGraph 4).degree v = 6 := by
      simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, pathGraph_adj]
      decide
    simp only [card_edges] at h
    omega
  have h2 : sizeRamsey (pathGraph 4) 2 ≤ 5 := h5 ▸ sizeRamsey_le five_cycle_arrows_path
  refine ⟨h2, fun ρ hρ => ?_⟩
  obtain ⟨ρ', hρ', hle, _⟩ := ratio_limit (pathGraph 4) ⟨0, 1, pathGraph_adj.2 (Or.inl rfl)⟩
  rw [tendsto_nhds_unique hρ hρ']
  refine (hle 2 (by norm_num)).trans ?_
  have : (sizeRamsey (pathGraph 4) 2 : ℝ) ≤ 5 := by exact_mod_cast h2
  rw [h3]
  push_cast
  linarith

/-! # Further statements of the review page -/

section Further

/-- At most `e(F)/2` vertices meet every path with three vertices. -/
theorem path3_deletion [Fintype V] (F : SimpleGraph V) :
    ∃ S : Finset V, 2 * S.card ≤ F.edgeFinset.card ∧ ¬ pathGraph 3 ⊑ del F S := by
  induction h : F.edgeFinset.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hbig : ∃ v, 2 ≤ F.degree v
    · obtain ⟨v, hv⟩ := hbig
      have hc := card_edges_del_singleton F v
      obtain ⟨S, hS, hg⟩ := ih (del F {v}).edgeFinset.card (by omega) (del F {v}) rfl
      refine ⟨insert v S, ?_, ?_⟩
      · have := card_insert_le v S
        omega
      · rwa [del_del_singleton] at hg
    · refine ⟨∅, by simp, fun ⟨f⟩ => hbig ⟨f 1, ?_⟩⟩
      have h0 : F.Adj (f 1) (f 0) :=
        (f.toHom.map_adj (show (pathGraph 3).Adj 1 0 from pathGraph_adj.2 (Or.inr rfl))).1
      have h2 : F.Adj (f 1) (f 2) :=
        (f.toHom.map_adj (show (pathGraph 3).Adj 1 2 from pathGraph_adj.2 (Or.inl rfl))).1
      rw [← card_neighborFinset_eq_degree]
      refine one_lt_card.2 ⟨f 0, (mem_neighborFinset _ _ _).2 h0, f 2,
        (mem_neighborFinset _ _ _).2 h2, fun e => ?_⟩
      exact absurd (f.injective e) (by decide)

/-- `r̂(tK₂, P₃) = 2t`. -/
theorem sizeRamsey_path3 (t : ℕ) : sizeRamsey (pathGraph 3) t = 2 * t := by
  have h2 : Nat.card (pathGraph 3).edgeSet = 2 := by
    have h := sum_degrees_eq_twice_card_edges (pathGraph 3)
    have : ∑ v, (pathGraph 3).degree v = 4 := by
      simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, pathGraph_adj]
      decide
    simp only [card_edges] at h
    omega
  have h := isLeast_of_deletion (H := pathGraph 3)
    (fun n F => by
      rw [h2, ← card_edges F]
      exact path3_deletion F) t
  rw [h2] at h
  exact h.csInf_eq

/-- Identifying one edge from each component: if `H` has `k` components and no isolated vertex,
then `r̂(tK₂, H) ≤ (t + k - 1)(e(H) - k + 1)`. -/
theorem sizeRamsey_le_of_components [Fintype W] (H : SimpleGraph W)
    (hiso : ∀ v, ∃ w, H.Adj v w) (c₀ : H.ConnectedComponent) (t : ℕ) :
    sizeRamsey H t ≤ (t + Fintype.card H.ConnectedComponent - 1) *
      (Nat.card H.edgeSet - Fintype.card H.ConnectedComponent + 1) := by
  set k := Fintype.card H.ConnectedComponent with hk
  have hrep : ∀ c : H.ConnectedComponent, ∃ p : W × W,
      H.connectedComponentMk p.1 = c ∧ H.Adj p.1 p.2 := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v =>
      obtain ⟨w, hw⟩ := hiso v
      exact ⟨(v, w), rfl, hw⟩
  choose p hp hadj using hrep
  set a : H.ConnectedComponent → W := fun c => (p c).1 with ha
  set b : H.ConnectedComponent → W := fun c => (p c).2 with hb
  have hac : ∀ c, H.connectedComponentMk (a c) = c := hp
  have hbc : ∀ c, H.connectedComponentMk (b c) = c := fun c =>
    (ConnectedComponent.connectedComponentMk_eq_of_adj (hadj c)).symm.trans (hp c)
  set f : W → W := fun v =>
    if v = a (H.connectedComponentMk v) then a c₀
    else if v = b (H.connectedComponentMk v) then b c₀ else v with hf
  have hfa : ∀ c, f (a c) = a c₀ := fun c => by simp [hf, hac]
  have hfb : ∀ c, f (b c) = b c₀ := fun c => by
    have : b c ≠ a c := (hadj c).ne'
    simp [hf, hbc, this]
  have finj : ∀ v w, H.connectedComponentMk v = H.connectedComponentMk w → f v = f w → v = w := by
    intro v w hc h
    set c := H.connectedComponentMk v with hcv
    have hab : a c₀ ≠ b c₀ := (hadj c₀).ne
    -- a vertex of the component `c` that is not chosen cannot be a chosen vertex of `c₀`
    have key : ∀ x, H.connectedComponentMk x = c → x ≠ a c → x ≠ b c →
        x ≠ a c₀ ∧ x ≠ b c₀ := by
      intro x hx h1 h2
      constructor
      · intro e
        have : c = c₀ := by rw [← hx, e, hac]
        exact h1 (this ▸ e)
      · intro e
        have : c = c₀ := by rw [← hx, e, hbc]
        exact h2 (this ▸ e)
    have val : ∀ x, H.connectedComponentMk x = c →
        (x = a c ∧ f x = a c₀) ∨ (x = b c ∧ f x = b c₀) ∨
          (f x = x ∧ x ≠ a c₀ ∧ x ≠ b c₀) := by
      intro x hx
      by_cases h1 : x = a c
      · exact Or.inl ⟨h1, h1 ▸ hfa c⟩
      by_cases h2 : x = b c
      · exact Or.inr (Or.inl ⟨h2, h2 ▸ hfb c⟩)
      refine Or.inr (Or.inr ⟨?_, key x hx h1 h2⟩)
      simp [hf, hx, h1, h2]
    rcases val v rfl with ⟨e1, f1⟩ | ⟨e1, f1⟩ | ⟨f1, n1, n1'⟩ <;>
      rcases val w hc.symm with ⟨e2, f2⟩ | ⟨e2, f2⟩ | ⟨f2, n2, n2'⟩ <;>
      rw [f1, f2] at h
    · rw [e1, e2]
    · exact absurd h hab
    · exact absurd h.symm n2
    · exact absurd h.symm hab
    · rw [e1, e2]
    · exact absurd h.symm n2'
    · exact absurd h n1
    · exact absurd h n1'
    · exact h
  set G := H.map f with hG
  have hGadj : ∀ v w, H.Adj v w → G.Adj (f v) (f w) := by
    intro v w h
    refine (map_adj' _ _ _ _).2 ⟨fun e => h.ne ?_, v, w, h, rfl, rfl⟩
    exact finj v w (ConnectedComponent.connectedComponentMk_eq_of_adj h) e
  have harr : Arrows H t (copies G (t + k - 1)) := by
    intro R hR
    set red := univ.filter fun i : Fin (t + k - 1) => ∃ x y, R.Adj (i, x) (i, y) with hred
    by_cases hr : t ≤ red.card
    · obtain ⟨g⟩ : Nonempty (Fin t ↪ red) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hr)
      have : ∀ i : Fin t, ∃ x y, R.Adj ((g i : Fin (t + k - 1)), x) ((g i : Fin (t + k - 1)), y) :=
        fun i => (mem_filter.1 (g i).2).2
      choose x y hxy using this
      refine Or.inl ⟨⟨fun q => ((g q.1 : Fin (t + k - 1)), if q.2 then y q.1 else x q.1), ?_⟩,
        fun i => hxy i⟩
      rintro ⟨i, s⟩ ⟨j, s'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : i = j := g.injective (Subtype.ext h1)
      have hne : x i ≠ y i := fun e => (hR (hxy i)).2.ne e
      cases s <;> cases s' <;> simp at h2
      · rfl
      · exact absurd h2 hne
      · exact absurd h2.symm hne
      · rfl
    · have hc : k ≤ redᶜ.card := by
        rw [card_compl, Fintype.card_fin]
        omega
      obtain ⟨g⟩ : Nonempty (H.ConnectedComponent ↪ (redᶜ : Finset (Fin (t + k - 1)))) :=
        Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hc)
      have blue : ∀ c x y, ¬ R.Adj ((g c : Fin (t + k - 1)), x) ((g c : Fin (t + k - 1)), y) := by
        intro c x y h
        exact mem_compl.1 (g c).2 (mem_filter.2 ⟨mem_univ _, x, y, h⟩)
      refine Or.inr ⟨⟨⟨fun v => ((g (H.connectedComponentMk v) : Fin (t + k - 1)), f v),
        fun {v w} h => ?_⟩, fun v w h => ?_⟩⟩
      · have e := ConnectedComponent.connectedComponentMk_eq_of_adj h
        refine ⟨⟨by rw [e], hGadj v w h⟩, ?_⟩
        rw [e]
        exact blue _ _ _
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact finj v w (g.injective (Subtype.ext h1)) h2
  have hedges : Nat.card G.edgeSet ≤ Nat.card H.edgeSet - k + 1 := by
    rw [← card_edges, ← card_edges]
    set E0 := (univ : Finset H.ConnectedComponent).image fun c => s(a c, b c) with hE0
    have hE0card : E0.card = k := by
      rw [card_image_of_injective, card_univ]
      intro c c' h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [← hac c, h1, hac]
      · rw [← hac c, h1, hbc]
    have hE0sub : E0 ⊆ H.edgeFinset := by
      intro z hz
      obtain ⟨c, _, rfl⟩ := mem_image.1 hz
      exact mem_edgeFinset.2 (hadj c)
    have hsub : G.edgeFinset ⊆ insert s(a c₀, b c₀) ((H.edgeFinset \ E0).image (Sym2.map f)) := by
      intro z hz
      induction z using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet, hG, map_adj'] at hz
        obtain ⟨_, v, w, h, rfl, rfl⟩ := hz
        rw [mem_insert]
        by_cases he : s(v, w) ∈ E0
        · obtain ⟨c, _, e⟩ := mem_image.1 he
          refine Or.inl ?_
          have := congrArg (Sym2.map f) e
          simpa [hfa, hfb] using this.symm
        · exact Or.inr (mem_image.2 ⟨s(v, w), mem_sdiff.2 ⟨mem_edgeFinset.2 h, he⟩, rfl⟩)
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
    refine card_image_le.trans ?_
    rw [card_sdiff_of_subset hE0sub, hE0card]
  refine (sizeRamsey_le harr).trans ?_
  rw [card_edges_copies, mul_comm]
  exact Nat.mul_le_mul_left _ hedges

/-- A target without isolated vertices whose numbers `r̂(tK₂, H)` all equal `t e(H)` is
connected. -/
theorem connected_of_ratio_one [Fintype W] [Nonempty W] (H : SimpleGraph W)
    (hiso : ∀ v, ∃ w, H.Adj v w) (h : ∀ t, 1 ≤ t → sizeRamsey H t = t * Nat.card H.edgeSet) :
    H.Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty W›
  set c₀ := H.connectedComponentMk v₀
  set k := Fintype.card H.ConnectedComponent with hk
  set e := Nat.card H.edgeSet with he
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.2 ⟨c₀⟩
  have he1 : 1 ≤ e := by
    obtain ⟨w, hw⟩ := hiso v₀
    have : Nonempty H.edgeSet := ⟨⟨s(v₀, w), hw⟩⟩
    exact Nat.card_pos
  suffices hk2 : k ≤ 1 by
    have : Subsingleton H.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.1 hk2
    exact ⟨fun x y => ConnectedComponent.exact (Subsingleton.elim _ _)⟩
  by_contra hk2
  have hb := sizeRamsey_le_of_components H hiso c₀ (k * e)
  rw [h _ (Nat.mul_pos hk1 he1), ← hk, ← he] at hb
  obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases le_or_gt k e with hle | hlt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [show k * e + k - 1 = k * e + j + 1 by omega, show e - k + 1 = m + 1 by omega, hm, hj] at hb
    have h1 : (j + 2) * (j + 2 + m) + j + 1 = (j + 2) * (j + 2 + m) + (j + 1) := by omega
    have h2 : (m + 1) + 1 ≤ j + 2 + m := by omega
    nlinarith [Nat.mul_le_mul_left ((j + 2) * (j + 2 + m) + j + 1) h2]
  · rw [show e - k + 1 = 1 by omega, mul_one] at hb
    have h1 : k * e * e ≤ k * e + j + 1 := by
      have : k * e + k - 1 = k * e + j + 1 := by omega
      omega
    have h2 : 2 ≤ e := by
      by_contra h2
      -- one edge and no isolated vertex leave a single component
      have h1e : e = 1 := by omega
      refine hk2 (Fintype.card_le_one_iff.2 fun c c' => ?_)
      induction c using ConnectedComponent.ind with
      | _ x =>
        induction c' using ConnectedComponent.ind with
        | _ y =>
          obtain ⟨x', hx⟩ := hiso x
          obtain ⟨y', hy⟩ := hiso y
          have hs : Subsingleton H.edgeSet := (Nat.card_eq_one_iff_unique.1 (he ▸ h1e)).1
          have := congrArg Subtype.val
            (Subsingleton.elim (⟨s(x, x'), hx⟩ : H.edgeSet) ⟨s(y, y'), hy⟩)
          rcases Sym2.eq_iff.1 this with ⟨h3, _⟩ | ⟨h3, _⟩
          · rw [h3]
          · rw [h3]
            exact (ConnectedComponent.connectedComponentMk_eq_of_adj hy).symm
    nlinarith [Nat.mul_le_mul_left (k * e) h2]

end Further

end

end ErdosFaudreeSubdividedStars
