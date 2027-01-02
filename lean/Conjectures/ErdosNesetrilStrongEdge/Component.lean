import Conjectures.ErdosNesetrilStrongEdge.Graph
import Mathlib.Data.ZMod.Defs

/-!
# The component theorem, assuming Peng and Wu's reciprocal clique inequality

`PROOF.md`, sections "The resulting bounds", "Input and notation" and the finishing argument.

The size results use one published input, recorded as the explicit hypothesis
`PengWuTheorem4`: Peng and Wu, *The Erdős–Nešetřil conjecture for large Ore-degree*
(version of 13 December 2026), Section 2.1, Theorem 4, in the form stated in `PROOF.md`. For every
finite simple graph `G` and every positive integer `D` bounding all adjacent degree sums
`d(u) + d(v)`, with `C = 5D²/8` and `d_H` the open degree in `H = L(G)²`:

* every denominator `C - 1 - d_H(e)` is positive;
* every nonempty clique `Q` of `H` satisfies `∑_{e ∈ Q} 1/(C - 1 - d_H(e)) ≤ 1`;
* equality forces `Q` to be the edge set of a component formed from a five-cycle with five
  independent parts of size `D/4` and complete links between consecutive parts
  (`IsBalancedC5Blowup`).

Everything else here is proved.
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- `Q` is the edge set of a component of `G` that is a balanced blow-up of the five-cycle:
vertex set `S`, parts `π⁻¹(i) ∩ S` (`i ∈ ℤ/5`) of size `D/4`, and each vertex of `S` adjacent
exactly to the vertices of `S` in the two neighbouring parts. -/
def IsBalancedC5Blowup [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (Q : Finset (Sym2 V)) : Prop :=
  4 ∣ D ∧ ∃ (S : Finset V) (π : V → ZMod 5),
    (∀ i : ZMod 5, (S.filter (fun x => π x = i)).card = D / 4) ∧
    (∀ x ∈ S, ∀ y, G.Adj x y ↔ (y ∈ S ∧ (π y = π x + 1 ∨ π y = π x - 1))) ∧
    Q = edgesIn G S

/-- The reciprocal weight sum `∑_{e ∈ Q} 1/(c - 1 - d_H(e))`. -/
def cliqueSum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ)
    (Q : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ Q, 1 / (c - 1 - (confDeg G e : ℝ))

/-- **Assumed published theorem** (Peng and Wu, 13 December 2026, Section 2.1, Theorem 4, as
stated in `PROOF.md`): for every positive integer bound `D` on adjacent degree sums, with
`C = 5D²/8`, all denominators `C - 1 - d_H(e)` are positive, every nonempty clique of
`H = L(G)²` has reciprocal sum at most one, and equality only occurs for the edge set of a
balanced blow-up of `C₅` with parts of size `D/4`. -/
def PengWuTheorem4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    0 < D → (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ D) →
      (∀ e ∈ G.edgeFinset, (confDeg G e : ℝ) + 1 < 5 * (D : ℝ) ^ 2 / 8) ∧
      ∀ Q ⊆ G.edgeFinset, Q.Nonempty → (conflictGraph G).IsClique (Q : Set (Sym2 V)) →
        cliqueSum G (5 * (D : ℝ) ^ 2 / 8) Q ≤ 1 ∧
          (cliqueSum G (5 * (D : ℝ) ^ 2 / 8) Q = 1 → IsBalancedC5Blowup G D Q)

/-- `T` is an induced subgraph of `J` that is minimal with chromatic number greater than `k`. -/
def IsMinimalObstruction (J : SimpleGraph V) (k : ℕ) (T : Finset V) : Prop :=
  k < chiOn J T ∧ ∀ T' ⊂ T, chiOn J T' ≤ k

variable [Fintype V]

/-- An equality clique has at most `C/2` edges. -/
lemma two_mul_card_le_of_eq {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ}
    {Q : Finset (Sym2 V)} (hQE : Q ⊆ G.edgeFinset) (hQ : Q.Nonempty)
    (hcl : (conflictGraph G).IsClique (Q : Set (Sym2 V)))
    (hpos : ∀ e ∈ G.edgeFinset, (confDeg G e : ℝ) + 1 < c) (heq : cliqueSum G c Q = 1) :
    2 * (Q.card : ℝ) ≤ c := by
  have hdeg : ∀ e ∈ Q, (Q.card : ℝ) - 1 ≤ confDeg G e := by
    intro e he
    have hsub : Q.erase e ⊆ G.edgeFinset.filter ((conflictGraph G).Adj e) := by
      intro f hf
      obtain ⟨hfe, hfQ⟩ := mem_erase.mp hf
      exact mem_filter.mpr ⟨hQE hfQ, hcl he hfQ (Ne.symm hfe)⟩
    have := card_le_card hsub
    rw [card_erase_of_mem he] at this
    have h1 : 1 ≤ Q.card := card_pos.mpr hQ
    unfold confDeg degIn
    have : ((Q.card - 1 : ℕ) : ℝ) ≤
        ((G.edgeFinset.filter ((conflictGraph G).Adj e)).card : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub h1] at this
    simpa using this
  obtain ⟨e0, he0⟩ := hQ
  have hgap : 0 < c - Q.card := by
    have := hpos e0 (hQE he0); have := hdeg e0 he0; linarith
  have : (Q.card : ℝ) / (c - Q.card) ≤ 1 := by
    rw [← heq]
    unfold cliqueSum
    calc (Q.card : ℝ) / (c - Q.card) = ∑ _e ∈ Q, 1 / (c - Q.card) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
          apply sum_le_sum
          intro e he
          have h1 := hpos e (hQE he)
          have h2 := hdeg e he
          apply one_div_le_one_div_of_le (by linarith)
          linarith
  rw [div_le_one hgap] at this
  linarith

/-- A balanced blow-up inside a graph of maximum degree at most `Δ` with at most `C/2` edges
fits the budget `B(Δ)`. -/
lemma card_le_B_of_blowup {G : SimpleGraph V} [DecidableRel G.Adj] {D Δ : ℕ}
    {Q : Finset (Sym2 V)} (hdeg : ∀ v, G.degree v ≤ Δ) (hQ : Q.Nonempty)
    (hbl : IsBalancedC5Blowup G D Q) (hc : 2 * (Q.card : ℝ) ≤ 5 * (D : ℝ) ^ 2 / 8) :
    Q.card ≤ B Δ := by
  obtain ⟨⟨t, rfl⟩, S, π, hparts, hadj, rfl⟩ := hbl
  obtain ⟨e, he⟩ := hQ
  obtain ⟨he1, he2⟩ := mem_filter.mp he
  have hx : (Quot.out e).1 ∈ S := he2 _ (Sym2.out_fst_mem e)
  set x := (Quot.out e).1
  -- the degree of `x` is `2t`
  have hnb : univ.filter (G.Adj x) =
      S.filter (fun y => π y = π x + 1) ∪ S.filter (fun y => π y = π x - 1) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, hadj x hx y]
    tauto
  have hdisj : Disjoint (S.filter (fun y => π y = π x + 1)) (S.filter (fun y => π y = π x - 1)) := by
    rw [disjoint_filter]
    intro y _ h1 h2
    have h3 : (π x + 1) - (π x - 1) = 0 := sub_eq_zero.mpr (h1.symm.trans h2)
    ring_nf at h3
    exact absurd h3 (by decide)
  have hdx : G.degree x = 2 * t := by
    rw [degree_eq_card_filter, hnb, card_union_of_disjoint hdisj, hparts, hparts]
    omega
  have h2t : 2 * t ≤ Δ := hdx ▸ hdeg x
  have hQc : (edgesIn G S).card ≤ 5 * t ^ 2 := by
    have : (2 * ((edgesIn G S).card : ℝ)) ≤ 10 * (t : ℝ) ^ 2 := by
      have := hc; push_cast at this; linarith
    have : ((edgesIn G S).card : ℝ) ≤ 5 * (t : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  unfold B
  have ht : t ≤ Δ / 2 := by omega
  have h1 : (2 * t) ^ 2 ≤ Δ ^ 2 := Nat.pow_le_pow_left h2t 2
  have h2 : t ^ 2 ≤ (Δ / 2) ^ 2 := Nat.pow_le_pow_left ht 2
  nlinarith

/-- **Splitting off the equality components.** Under `PengWuTheorem4`, if every equality
clique has at most `k` edges, the edges of `G` split into a part colourable with `k` colours
and a part satisfying the strict inequality at `C = 5D²/8`, with no conflicts between them. -/
theorem pengWu_split (hPW : PengWuTheorem4) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D k : ℕ) (hD : 0 < D)
    (hsum : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ D)
    (hfit : ∀ Q ⊆ G.edgeFinset, Q.Nonempty → (conflictGraph G).IsClique (Q : Set (Sym2 V)) →
      cliqueSum G (5 * (D : ℝ) ^ 2 / 8) Q = 1 → Q.card ≤ k) :
    ∃ E1 E2 : Finset (Sym2 V), E1 ∪ E2 = G.edgeFinset ∧
      chiOn (conflictGraph G) E1 ≤ k ∧
      StrictAt (conflictGraph G) E2 (5 * (D : ℝ) ^ 2 / 8) ∧
      ∀ x ∈ E1, ∀ y ∈ E2, ¬ (conflictGraph G).Adj x y := by
  obtain ⟨hpos, hcl⟩ := hPW V G D hD hsum
  set c : ℝ := 5 * (D : ℝ) ^ 2 / 8 with hc
  set E := G.edgeFinset
  set F := conflictGraph G
  let P : Sym2 V → Prop := fun e => ∃ Q ⊆ E, e ∈ Q ∧ F.IsClique (Q : Set (Sym2 V)) ∧
    cliqueSum G c Q = 1
  -- the closed neighbourhood of an edge of an equality clique lies in that clique
  have hclosure : ∀ Q ⊆ E, F.IsClique (Q : Set (Sym2 V)) → cliqueSum G c Q = 1 →
      ∀ e ∈ Q, ∀ f ∈ E, F.Adj e f → f ∈ Q := by
    intro Q hQE hQcl hQeq e he f hf hef
    obtain ⟨_, S, π, _, hadj, rfl⟩ := (hcl Q hQE ⟨e, he⟩ hQcl).2 hQeq
    obtain ⟨_, _, _, x, hx, y, hy, hxy⟩ := hef
    have hxS := (mem_filter.mp he).2 x hx
    have hyS : y ∈ S := by
      rcases hxy with rfl | h
      · exact hxS
      · exact ((hadj x hxS y).mp h).1
    refine mem_filter.mpr ⟨hf, fun w hw => ?_⟩
    by_cases hyw : y = w
    · exact hyw ▸ hyS
    · exact ((hadj y hyS w).mp (adj_of_mem_edge (mem_edgeFinset.mp hf) hy hw hyw)).1
  refine ⟨E.filter P, E.filter (fun e => ¬ P e), filter_union_filter_not_eq _ _, ?_, ?_, ?_⟩
  · -- equality components: greedy colouring inside cliques of size `≤ k`
    apply chiOn_le_of_deg_lt
    intro e he
    obtain ⟨heE, Q, hQE, heQ, hQcl, hQeq⟩ := mem_filter.mp he
    have hk := hfit Q hQE ⟨e, heQ⟩ hQcl hQeq
    have hsub : (E.filter P).filter (F.Adj e) ⊆ Q.erase e := by
      intro f hf
      obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
      exact mem_erase.mpr ⟨F.ne_of_adj hf2 |>.symm,
        hclosure Q hQE hQcl hQeq e heQ f (mem_filter.mp hf1).1 hf2⟩
    have := card_le_card hsub
    rw [card_erase_of_mem heQ] at this
    have : 1 ≤ Q.card := card_pos.mpr ⟨e, heQ⟩
    unfold degIn
    omega
  · -- the rest satisfies the strict inequality
    refine ⟨fun x hx => ?_, fun Q hQ hQne hQcl => ?_⟩
    · have h1 := hpos x (mem_filter.mp hx).1
      have h2 : (degIn F (E.filter (fun e => ¬ P e)) x : ℝ) ≤ confDeg G x := by
        exact_mod_cast degIn_mono (filter_subset _ _) x
      linarith
    · have hQE : Q ⊆ E := hQ.trans (filter_subset _ _)
      have hle : ∑ x ∈ Q, 1 / (c - 1 - (degIn F (E.filter (fun e => ¬ P e)) x : ℝ)) ≤
          cliqueSum G c Q := by
        apply sum_le_sum
        intro x hx
        have h1 := hpos x (hQE hx)
        have h2 : (degIn F (E.filter (fun e => ¬ P e)) x : ℝ) ≤ confDeg G x := by
          exact_mod_cast degIn_mono (filter_subset _ _) x
        apply one_div_le_one_div_of_le (by linarith)
        linarith
      have hne : cliqueSum G c Q ≠ 1 := by
        intro heq
        obtain ⟨e, he⟩ := hQne
        exact (mem_filter.mp (hQ he)).2 ⟨Q, hQE, he, hQcl, heq⟩
      exact lt_of_le_of_lt hle (lt_of_le_of_ne (hcl Q hQE hQne hQcl).1 hne)
  · -- no conflicts between the two parts
    intro x hx y hy hxy
    obtain ⟨_, Q, hQE, hxQ, hQcl, hQeq⟩ := mem_filter.mp hx
    obtain ⟨hyE, hyP⟩ := mem_filter.mp hy
    exact hyP ⟨Q, hQE, hclosure Q hQE hQcl hQeq x hxQ y hyE hxy, hQcl, hQeq⟩

/-- **Component theorem, general palette.** Assume `PengWuTheorem4`. Let `D > 0` bound all
adjacent degree sums of `G`, let `k` be a palette size with `R = ⌊2k + 2 - 5D²/8⌋ ≥ 0`, and
suppose every equality clique has at most `k` edges. If every minimal induced obstruction of
the conflict graph (minimal with chromatic number `> k`) has at most `2k + R` edges, then `G`
has a strong edge colouring with `k` colours. -/
theorem hasStrongEdgeColoring_of_obstructions (hPW : PengWuTheorem4) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D k : ℕ) (hD : 0 < D)
    (hsum : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ D)
    (hR : 0 ≤ ⌊(2 * k + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋)
    (hfit : ∀ Q ⊆ G.edgeFinset, Q.Nonempty → (conflictGraph G).IsClique (Q : Set (Sym2 V)) →
      cliqueSum G (5 * (D : ℝ) ^ 2 / 8) Q = 1 → Q.card ≤ k)
    (hobs : ∀ T ⊆ G.edgeFinset, IsMinimalObstruction (conflictGraph G) k T →
      (T.card : ℤ) ≤ 2 * k + ⌊(2 * k + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋) :
    HasStrongEdgeColoring G k := by
  obtain ⟨E1, E2, hU, h1, h2, hno⟩ := pengWu_split hPW G D k hD hsum hfit
  rw [hasStrongEdgeColoring_iff, ← hU]
  refine chiOn_union_le_of_noAdj h1 ?_ hno
  have hE2 : E2 ⊆ G.edgeFinset := hU ▸ subset_union_right
  by_contra hbig
  push Not at hbig
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
    (E2.powerset.filter (fun T => k < chiOn (conflictGraph G) T)) Finset.card
    ⟨E2, mem_filter.mpr ⟨mem_powerset_self _, hbig⟩⟩
  obtain ⟨hTE, hTk⟩ := mem_filter.mp hT
  have hTE := mem_powerset.mp hTE
  have hobsT : IsMinimalObstruction (conflictGraph G) k T := by
    refine ⟨hTk, fun T' hT' => ?_⟩
    by_contra h
    push Not at h
    have := hmin T' (mem_filter.mpr ⟨mem_powerset.mpr (hT'.subset.trans hTE), h⟩)
    exact absurd (card_lt_card hT') (not_lt.mpr this)
  have hcard := hobs T (hTE.trans hE2) hobsT
  have := chiOn_le_of_strict_peeling k T _ (h2.mono hTE) hR hcard
  omega

/-- **Component theorem with the target palette `B(Δ)`.** Assume `PengWuTheorem4`. Let `G` have
maximum degree at most `Δ`, let `D > 0` bound its adjacent degree sums, put `K = B(Δ)`,
`C = 5D²/8` and `R = ⌊2K + 2 - C⌋ ≥ 0`. If every minimal induced obstruction of the conflict
graph has at most `2K + R` edges, then `G` has a strong edge colouring with `K` colours. -/
theorem hasStrongEdgeColoring_B_of_obstructions (hPW : PengWuTheorem4) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hD : 0 < D)
    (hsum : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ D)
    (hR : 0 ≤ ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋)
    (hobs : ∀ T ⊆ G.edgeFinset, IsMinimalObstruction (conflictGraph G) (B Δ) T →
      (T.card : ℤ) ≤ 2 * (B Δ) + ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋) :
    HasStrongEdgeColoring G (B Δ) := by
  refine hasStrongEdgeColoring_of_obstructions hPW G D (B Δ) hD hsum hR ?_ hobs
  intro Q hQE hQ hQcl hQeq
  have hpos := (hPW V G D hD hsum).1
  have hbl := ((hPW V G D hD hsum).2 Q hQE hQ hQcl).2 hQeq
  exact card_le_B_of_blowup hdeg hQ hbl (two_mul_card_le_of_eq hQE hQ hQcl hpos hQeq)

/-- **Component theorem, edge-count form** for a single graph: at most `2K + R` edges. -/
theorem hasStrongEdgeColoring_B_of_card (hPW : PengWuTheorem4) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hD : 0 < D)
    (hsum : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ D)
    (hR : 0 ≤ ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋)
    (hcard : (G.edgeFinset.card : ℤ) ≤ 2 * (B Δ) + ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋) :
    HasStrongEdgeColoring G (B Δ) :=
  hasStrongEdgeColoring_B_of_obstructions hPW G Δ D hdeg hD hsum hR fun T hT _ =>
    le_trans (by exact_mod_cast card_le_card hT) hcard

lemma hasStrongEdgeColoring_of_edgesIn_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : edgesIn G S = ∅) (k : ℕ) : HasStrongEdgeColoring (restrict G S) k := by
  refine ⟨fun _ => 0, fun e he => ?_, fun e he => ?_⟩
  · have : e ∈ edgesIn G S := by rw [← edgeFinset_restrict]; exact mem_edgeFinset.mpr he
    rw [h] at this; exact absurd this (notMem_empty e)
  · have : e ∈ edgesIn G S := by rw [← edgeFinset_restrict]; exact mem_edgeFinset.mpr he
    rw [h] at this; exact absurd this (notMem_empty e)

/-- Apply a theorem about a whole graph to one component. -/
lemma restrict_comp_facts {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.ConnectedComponent)
    {Δ D : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (hsum : ∀ u v, G.Adj u v → u ∈ compSet G c → G.degree u + G.degree v ≤ D) :
    (∀ v, (restrict G (compSet G c)).degree v ≤ Δ) ∧
      (∀ u v, (restrict G (compSet G c)).Adj u v →
        (restrict G (compSet G c)).degree u + (restrict G (compSet G c)).degree v ≤ D) := by
  refine ⟨fun v => (degree_restrict_le _ v).trans (hdeg v), fun u v huv => ?_⟩
  obtain ⟨h, hu, hv⟩ := huv
  rw [degree_restrict_of_closed (compSet_closed c) hu,
    degree_restrict_of_closed (compSet_closed c) hv]
  exact hsum u v h hu

/-- **The component theorem** (`PROOF.md`, "The resulting bounds"). Assume `PengWuTheorem4`.
Let `G` have maximum degree at most `Δ` and put `K = B(Δ)`. Suppose that for every component
containing an edge there is a positive integer `D` bounding all adjacent degree sums there, with
`R = ⌊2K + 2 - 5D²/8⌋ ≥ 0`, such that the component has at most `2K + R` edges. Then `G` has a
strong edge colouring with `K` colours. -/
theorem componentTheorem (hPW : PengWuTheorem4) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hcomp : ∀ c : G.ConnectedComponent, (edgesIn G (compSet G c)).Nonempty →
      ∃ D : ℕ, 0 < D ∧ (∀ u v, G.Adj u v → u ∈ compSet G c → G.degree u + G.degree v ≤ D) ∧
        0 ≤ ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋ ∧
        ((edgesIn G (compSet G c)).card : ℤ) ≤
          2 * (B Δ) + ⌊(2 * (B Δ) + 2 : ℝ) - 5 * (D : ℝ) ^ 2 / 8⌋) :
    HasStrongEdgeColoring G (B Δ) := by
  apply hasStrongEdgeColoring_of_components
  intro c
  rcases (edgesIn G (compSet G c)).eq_empty_or_nonempty with h | h
  · exact hasStrongEdgeColoring_of_edgesIn_empty h _
  obtain ⟨D, hD, hsum, hR, hcard⟩ := hcomp c h
  obtain ⟨hdeg', hsum'⟩ := restrict_comp_facts c hdeg hsum
  refine hasStrongEdgeColoring_B_of_card hPW _ Δ D hdeg' hD hsum' hR ?_
  rw [edgeFinset_restrict]; exact hcard

end

end ErdosNesetrilStrongEdge
