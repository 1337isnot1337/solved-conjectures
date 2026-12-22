import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleWalkCore
import Conjectures.RainbowSevenCycleBipartite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qualitative stability for all odd `7 ≤ ℓ ≤ c₀ n` (`PROOF.md` §2, `EXACT.md` §2.2–2.3)

Formalizes:
1. Exact two-clique edit distance formula (`stab_editDistToTwoCliques_eq`) and part-size balance
   (`stab_part_balance_of_editDist`), reused in `RainbowSevenCycleLinearStab.lean`.
2. Degree-variance vanishing (`degree_variance_small`) via `bad_edge_deletion_all_odd`,
   `hclean : WalkToCycleCleaningProp`, `variance_reweight_bound`, `weighted_walk_theorem`,
   and `threshold_T_bound`.
3. Minimum-degree pruning (`min_degree_pruning_variance`).
4. Three-edge path split avoiding `≤ ℓ` vertices (`unified_qualitative_stability_of_cleaning`):
   for every `ε > 0`, eventually `twoCliqueEditDist G ≤ ε n²`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Exact edit-distance formulas and balance lemmas -/

section EditDistanceHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges in a complete graph on `S : Finset V` (equivalently inside `twoCliqueGraph A`). -/
lemma card_inducedEdgeFinset_le_choose (G : SimpleGraph V) (S : Finset V) :
    (inducedEdgeFinset G S).card ≤ S.card.choose 2 := by
  let toP : Sym2 V → Finset V := fun e => S.filter (fun u => u ∈ e)
  have hsub : (inducedEdgeFinset G S).image toP ⊆ S.powersetCard 2 := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
    rw [inducedEdgeFinset, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
        have huv := (SimpleGraph.mem_edgeFinset.mp he.1).ne
        have huS := he.2 u (Sym2.mem_mk_left u v)
        have hvS := he.2 v (Sym2.mem_mk_right u v)
        have hEq : toP s(u, v) = {u, v} := by
          ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huS, Or.inl rfl⟩; exact ⟨hvS, Or.inr rfl⟩⟩
        rw [hEq, Finset.mem_powersetCard]
        refine ⟨fun w hw => ?_, Finset.card_pair huv⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact huS
        · rw [Finset.mem_singleton.mp hw]; exact hvS
  have hinj : Set.InjOn toP (inducedEdgeFinset G S : Set (Sym2 V)) := by
    intro e₁ h1 e₂ h2 heq
    rw [Finset.mem_coe, inducedEdgeFinset, Finset.mem_filter] at h1 h2
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
          have hne1 := (SimpleGraph.mem_edgeFinset.mp h1.1).ne
          have hu1 := h1.2 u₁ (Sym2.mem_mk_left u₁ v₁)
          have hv1 := h1.2 v₁ (Sym2.mem_mk_right u₁ v₁)
          have hm1 : u₁ ∈ toP s(u₂, v₂) :=
            heq ▸ Finset.mem_filter.mpr ⟨hu1, Sym2.mem_mk_left u₁ v₁⟩
          have hm2 : v₁ ∈ toP s(u₂, v₂) :=
            heq ▸ Finset.mem_filter.mpr ⟨hv1, Sym2.mem_mk_right u₁ v₁⟩
          have h1' := Sym2.mem_iff.mp (Finset.mem_filter.mp hm1).2
          have h2' := Sym2.mem_iff.mp (Finset.mem_filter.mp hm2).2
          rw [Sym2.eq_iff]
          rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
          · exact absurd rfl hne1
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne1
  calc
    (inducedEdgeFinset G S).card = ((inducedEdgeFinset G S).image toP).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

/-- Exact edge count of a clique on `S`. -/
lemma card_inducedEdgeFinset_clique {G : SimpleGraph V} {S : Finset V}
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (inducedEdgeFinset G S).card = S.card.choose 2 := by
  let toP : Sym2 V → Finset V := fun e => S.filter (fun u => u ∈ e)
  have hbi : (inducedEdgeFinset G S).image toP = S.powersetCard 2 := by
    ext T
    simp only [Finset.mem_image, Finset.mem_powersetCard, inducedEdgeFinset, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨heG, heS⟩, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
          have huv := (SimpleGraph.mem_edgeFinset.mp heG).ne
          have huS := heS u (Sym2.mem_mk_left u v)
          have hvS := heS v (Sym2.mem_mk_right u v)
          have hEq : toP s(u, v) = {u, v} := by
            ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
              Finset.mem_singleton]
            exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huS, Or.inl rfl⟩; exact ⟨hvS, Or.inr rfl⟩⟩
          rw [hEq]
          refine ⟨fun w hw => ?_, Finset.card_pair huv⟩
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact huS
          · rw [Finset.mem_singleton.mp hw]; exact hvS
    · rintro ⟨hTS, hT2⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT2
      have huS : u ∈ S := hTS (by simp)
      have hvS : v ∈ S := hTS (by simp)
      refine ⟨s(u, v), ⟨SimpleGraph.mem_edgeFinset.mpr (hcl u huS v hvS huv), ?_⟩, ?_⟩
      · intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huS, Or.inl rfl⟩; exact ⟨hvS, Or.inr rfl⟩⟩
  have hinj : Set.InjOn toP (inducedEdgeFinset G S : Set (Sym2 V)) := by
    intro e₁ h1 e₂ h2 heq
    rw [Finset.mem_coe, inducedEdgeFinset, Finset.mem_filter] at h1 h2
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
          have hne1 := (SimpleGraph.mem_edgeFinset.mp h1.1).ne
          have hu1 := h1.2 u₁ (Sym2.mem_mk_left u₁ v₁)
          have hv1 := h1.2 v₁ (Sym2.mem_mk_right u₁ v₁)
          have hm1 : u₁ ∈ toP s(u₂, v₂) :=
            heq ▸ Finset.mem_filter.mpr ⟨hu1, Sym2.mem_mk_left u₁ v₁⟩
          have hm2 : v₁ ∈ toP s(u₂, v₂) :=
            heq ▸ Finset.mem_filter.mpr ⟨hv1, Sym2.mem_mk_right u₁ v₁⟩
          have h1' := Sym2.mem_iff.mp (Finset.mem_filter.mp hm1).2
          have h2' := Sym2.mem_iff.mp (Finset.mem_filter.mp hm2).2
          rw [Sym2.eq_iff]
          rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
          · exact absurd rfl hne1
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne1
  rw [← Finset.card_image_of_injOn hinj, hbi, Finset.card_powersetCard]

/-- Exact formula for `editDistToTwoCliques G A`:
sum of missing edges inside `A`, missing edges inside `Aᶜ`, and cross edges between `A` and `Aᶜ`. -/
theorem stab_editDistToTwoCliques_eq (G : SimpleGraph V) (A : Finset V) :
    editDistToTwoCliques G A =
      (A.card.choose 2 - (inducedEdgeFinset G A).card) +
      (Aᶜ.card.choose 2 - (inducedEdgeFinset G Aᶜ).card) +
      (crossEdgeFinset G A Aᶜ).card := by
  let K := twoCliqueGraph A
  have hK_A : (inducedEdgeFinset K A).card = A.card.choose 2 :=
    card_inducedEdgeFinset_clique fun u hu v hv huv => ⟨huv, Or.inl ⟨hu, hv⟩⟩
  have hK_Ac : (inducedEdgeFinset K Aᶜ).card = Aᶜ.card.choose 2 :=
    card_inducedEdgeFinset_clique fun u hu v hv huv =>
      ⟨huv, Or.inr ⟨Finset.mem_compl.mp hu, Finset.mem_compl.mp hv⟩⟩
  have hK_edges : K.edgeFinset = inducedEdgeFinset K A ∪ inducedEdgeFinset K Aᶜ := by
    ext e
    simp only [Finset.mem_union, inducedEdgeFinset, Finset.mem_filter]
    induction e using Sym2.ind with
    | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset]
        change K.Adj u v ↔
          (K.Adj u v ∧ ∀ w ∈ s(u, v), w ∈ A) ∨ (K.Adj u v ∧ ∀ w ∈ s(u, v), w ∈ Aᶜ)
        dsimp only [K, twoCliqueGraph]
        constructor
        · rintro ⟨hne, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
          · exact Or.inl ⟨⟨hne, Or.inl ⟨hu, hv⟩⟩, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
          · exact Or.inr ⟨⟨hne, Or.inr ⟨hu, hv⟩⟩, fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Finset.mem_compl.mpr (by assumption)⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hK_disj : Disjoint (inducedEdgeFinset K A) (inducedEdgeFinset K Aᶜ) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [inducedEdgeFinset, Finset.mem_filter] at h1 h2
    induction e using Sym2.ind with
    | _ u v => exact Finset.mem_compl.mp (h2.2 u (Sym2.mem_mk_left u v)) (h1.2 u (Sym2.mem_mk_left u v))
  have hG_sdiff_K : G.edgeFinset \ K.edgeFinset = crossEdgeFinset G A Aᶜ := by
    ext e
    simp only [Finset.mem_sdiff, crossEdgeFinset, Finset.mem_filter]
    induction e using Sym2.ind with
    | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, Sym2.eq_iff]
        change G.Adj u v ∧ ¬ K.Adj u v ↔
          G.Adj u v ∧ ∃ a ∈ A, ∃ b ∈ Aᶜ, u = a ∧ v = b ∨ u = b ∧ v = a
        dsimp only [K, twoCliqueGraph]
        constructor
        · rintro ⟨huv, hnot⟩
          refine ⟨huv, ?_⟩
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · exact absurd ⟨huv.ne, Or.inl ⟨hu, hv⟩⟩ hnot
          · exact ⟨u, hu, v, Finset.mem_compl.mpr hv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨v, hv, u, Finset.mem_compl.mpr hu, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd ⟨huv.ne, Or.inr ⟨hu, hv⟩⟩ hnot
        · rintro ⟨huv, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨huv, ?_⟩; rintro ⟨_, ⟨_, hbA⟩ | ⟨haNA, _⟩⟩
            · exact Finset.mem_compl.mp hb hbA
            · exact haNA ha
          · refine ⟨huv, ?_⟩; rintro ⟨_, ⟨hbA, _⟩ | ⟨_, haNA⟩⟩
            · exact Finset.mem_compl.mp hb hbA
            · exact haNA ha
  have hK_sdiff_G : K.edgeFinset \ G.edgeFinset =
      (inducedEdgeFinset K A \ inducedEdgeFinset G A) ∪
      (inducedEdgeFinset K Aᶜ \ inducedEdgeFinset G Aᶜ) := by
    rw [hK_edges, Finset.union_sdiff_distrib]
    congr 1
    · ext e; simp only [Finset.mem_sdiff, inducedEdgeFinset, Finset.mem_filter]
      exact ⟨fun ⟨⟨heK, hall⟩, hnotG⟩ => ⟨⟨heK, hall⟩, fun h => hnotG h.1⟩,
        fun ⟨⟨heK, hall⟩, hnot⟩ => ⟨⟨heK, hall⟩, fun heG => hnot ⟨heG, hall⟩⟩⟩
    · ext e; simp only [Finset.mem_sdiff, inducedEdgeFinset, Finset.mem_filter]
      exact ⟨fun ⟨⟨heK, hall⟩, hnotG⟩ => ⟨⟨heK, hall⟩, fun h => hnotG h.1⟩,
        fun ⟨⟨heK, hall⟩, hnot⟩ => ⟨⟨heK, hall⟩, fun heG => hnot ⟨heG, hall⟩⟩⟩
  have hsubA : inducedEdgeFinset G A ⊆ inducedEdgeFinset K A := by
    intro e he; rw [inducedEdgeFinset, Finset.mem_filter] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ⟨(SimpleGraph.mem_edgeFinset.mp he.1).ne,
          Or.inl ⟨he.2 u (Sym2.mem_mk_left u v), he.2 v (Sym2.mem_mk_right u v)⟩⟩, he.2⟩
  have hsubAc : inducedEdgeFinset G Aᶜ ⊆ inducedEdgeFinset K Aᶜ := by
    intro e he; rw [inducedEdgeFinset, Finset.mem_filter] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ⟨(SimpleGraph.mem_edgeFinset.mp he.1).ne,
          Or.inr ⟨Finset.mem_compl.mp (he.2 u (Sym2.mem_mk_left u v)),
            Finset.mem_compl.mp (he.2 v (Sym2.mem_mk_right u v))⟩⟩, he.2⟩
  have hdisj_sd : Disjoint (inducedEdgeFinset K A \ inducedEdgeFinset G A)
      (inducedEdgeFinset K Aᶜ \ inducedEdgeFinset G Aᶜ) :=
    hK_disj.mono Finset.sdiff_subset Finset.sdiff_subset
  unfold editDistToTwoCliques
  have hsd_eq : ∀ S : Finset (Sym2 V),
      (∀ e, e ∈ S ↔ e ∈ (G.edgeFinset \ K.edgeFinset) ∪ (K.edgeFinset \ G.edgeFinset)) →
      S.card = ((G.edgeFinset \ K.edgeFinset) ∪ (K.edgeFinset \ G.edgeFinset)).card :=
    fun S h => congrArg Finset.card (Finset.ext h)
  rw [hsd_eq _ (fun e => by simp [K, Finset.mem_symmDiff]),
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    hG_sdiff_K, hK_sdiff_G, Finset.card_union_of_disjoint hdisj_sd,
    Finset.card_sdiff_of_subset hsubA, Finset.card_sdiff_of_subset hsubAc, hK_A, hK_Ac]
  omega

/-- Trivial upper bound `twoCliqueEditDist G ≤ n ^ 2`. -/
lemma twoCliqueEditDist_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (twoCliqueEditDist G : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hle : twoCliqueEditDist G ≤ editDistToTwoCliques G ∅ := twoCliqueEditDist_le G ∅
  rw [stab_editDistToTwoCliques_eq] at hle
  have hcross : (crossEdgeFinset G ∅ (∅ : Finset (Fin n))ᶜ).card = 0 := by
    rw [card_crossEdgeFinset G disjoint_compl_right]; simp
  have hch : (∅ : Finset (Fin n))ᶜ.card.choose 2 ≤ n * n := by
    have hc : (∅ : Finset (Fin n))ᶜ.card = n := by simp
    rw [hc, Nat.choose_two_right]
    exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hnat : twoCliqueEditDist G ≤ n * n := by
    have h0 : (∅ : Finset (Fin n)).card.choose 2 = 0 := by simp
    omega
  have hr : (twoCliqueEditDist G : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [sq] using hr

/-- Real formula for `k.choose 2`: `(k.choose 2 : ℝ) = k * (k - 1) / 2`. -/
lemma choose_two_cast (k : ℕ) : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self k with ⟨r, hr⟩
    omega
  cases k with
  | zero => simp
  | succ m =>
      have h2r : (2 : ℝ) * ((Nat.choose (m + 1) 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast h2
      push_cast at h2r ⊢
      linarith

/-- Part-size balance from small two-clique edit distance at the threshold (`PROOF.md` §2 & §6). -/
theorem stab_part_balance_of_editDist {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + 1) :
    ((A.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤
      (editDistToTwoCliques G A : ℝ) + (n : ℝ) / 2 + 1 := by
  have hed := stab_editDistToTwoCliques_eq G A
  have hpart := card_edgeFinset_cut_partition G A
  have hleA := card_inducedEdgeFinset_le_choose G A
  have hleAc := card_inducedEdgeFinset_le_choose G Aᶜ
  have hdiff_nat : A.card.choose 2 + Aᶜ.card.choose 2 ≤
      G.edgeFinset.card + editDistToTwoCliques G A := by omega
  have hdiff_r : ((A.card.choose 2 : ℕ) : ℝ) + ((Aᶜ.card.choose 2 : ℕ) : ℝ) ≤
      (G.edgeFinset.card : ℝ) + (editDistToTwoCliques G A : ℝ) := by exact_mod_cast hdiff_nat
  rw [choose_two_cast, choose_two_cast] at hdiff_r
  have hAc_card : (Aᶜ.card : ℝ) = (n : ℝ) - (A.card : ℝ) := by
    have h1 : A.card + Aᶜ.card = n := by simp
    have h1r : (A.card : ℝ) + (Aᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith
  have hedge_le : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 1 := by
    rw [hedge]
    have hdiv : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le _ _
    have hdiv_r : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hdiv
    push_cast; linarith
  rw [hAc_card] at hdiff_r
  nlinarith

/-- Bounding `editDistToTwoCliques G W` from a large subgraph `U` (`W ⊆ U`). -/
lemma editDist_of_subgraph_partition {n : ℕ} (G : SimpleGraph (Fin n))
    {U W : Finset (Fin n)} (hWU : W ⊆ U) :
    editDistToTwoCliques G W ≤
      (W.card.choose 2 - (inducedEdgeFinset G W).card) +
      ((U \ W).card.choose 2 - (inducedEdgeFinset G (U \ W)).card) +
      (crossEdgeFinset G W (U \ W)).card + 2 * (n - U.card) * n := by
  rw [stab_editDistToTwoCliques_eq]
  have hWc_part : Wᶜ = (U \ W) ∪ Uᶜ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxU : x ∈ U <;> simp [hxU]
    intro hxW; exact hxU (hWU hxW)
  have hdisj_UW_Uc : Disjoint (U \ W) Uᶜ :=
    disjoint_compl_right.mono_left Finset.sdiff_subset
  have hWc_card : Wᶜ.card = (U \ W).card + Uᶜ.card := by
    rw [hWc_part, Finset.card_union_of_disjoint hdisj_UW_Uc]
  have hUc_card : Uᶜ.card = n - U.card := by simp [Finset.card_compl, Fintype.card_fin]
  -- Bound `crossEdgeFinset G W Wᶜ` by `crossEdgeFinset G W (U \ W)` plus `|W| * |Uᶜ|`
  have hcross_le : (crossEdgeFinset G W Wᶜ).card ≤
      (crossEdgeFinset G W (U \ W)).card + (n - U.card) * n := by
    have hsub : crossEdgeFinset G W Wᶜ ⊆ crossEdgeFinset G W (U \ W) ∪ crossEdgeFinset G W Uᶜ := by
      intro e he
      simp only [crossEdgeFinset, Finset.mem_filter] at he
      rcases he with ⟨heG, a, haW, b, hbWc, rfl⟩
      rw [hWc_part, Finset.mem_union] at hbWc
      simp only [Finset.mem_union, crossEdgeFinset, Finset.mem_filter]
      rcases hbWc with hb1 | hb2
      · exact Or.inl ⟨heG, a, haW, b, hb1, rfl⟩
      · exact Or.inr ⟨heG, a, haW, b, hb2, rfl⟩
    have hdisj_W_Uc : Disjoint W Uᶜ := disjoint_compl_right.mono_left hWU
    have hWle : W.card ≤ n := by simpa using Finset.card_le_univ W
    calc
      (crossEdgeFinset G W Wᶜ).card
          ≤ (crossEdgeFinset G W (U \ W) ∪ crossEdgeFinset G W Uᶜ).card := Finset.card_le_card hsub
      _ ≤ (crossEdgeFinset G W (U \ W)).card + (crossEdgeFinset G W Uᶜ).card := Finset.card_union_le _ _
      _ ≤ (crossEdgeFinset G W (U \ W)).card + W.card * Uᶜ.card := by
            gcongr; exact card_crossEdgeFinset_le G hdisj_W_Uc
      _ ≤ (crossEdgeFinset G W (U \ W)).card + (n - U.card) * n := by
            rw [hUc_card, mul_comm W.card]; gcongr
  -- Bound `Wᶜ.card.choose 2 - (inducedEdgeFinset G Wᶜ).card`
  have hind_mono : (inducedEdgeFinset G (U \ W)).card ≤ (inducedEdgeFinset G Wᶜ).card :=
    Finset.card_le_card (inducedEdgeFinset_mono (by rw [hWc_part]; exact Finset.subset_union_left))
  have hch_diff : Wᶜ.card.choose 2 ≤ (U \ W).card.choose 2 + (n - U.card) * n := by
    have h2 : 2 * Wᶜ.card.choose 2 ≤ 2 * (U \ W).card.choose 2 + 2 * ((n - U.card) * n) := by
      have hch1 : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := by
        intro k; rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self k with ⟨r, hr⟩; omega
      rw [hch1, hch1, hWc_card, hUc_card]
      have hUW_le : (U \ W).card + (n - U.card) ≤ n := by
        have h1 : (U \ W).card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
        have h2 : U.card ≤ n := by simpa using Finset.card_le_univ U
        omega
      cases h : (U \ W).card with
      | zero =>
          simp only [zero_add, zero_mul]
          have hle1 : n - U.card - 1 ≤ n := by omega
          nlinarith
      | succ m =>
          have hsub1 : m + 1 + (n - U.card) - 1 = m + (n - U.card) := by omega
          have hsub2 : m + 1 - 1 = m := by omega
          rw [hsub1, hsub2]
          nlinarith
    omega
  have hassoc : 2 * (n - U.card) * n = (n - U.card) * n + (n - U.card) * n := by ring
  omega

end EditDistanceHelpers

/-! ## 2. Degree variance vanishes (`PROOF.md` §2 + `EXACT.md` §2.2) -/

section DegreeVariance

/-- Normalized degree variance `V(G) = (1/n) ∑_i (d(i)/n - 2 e(G)/n²)²`. -/
noncomputable def normDegVar {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  let q : ℝ := (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  (∑ i : Fin n, ((G.degree i : ℝ) / (n : ℝ) - 2 * q) ^ 2) / (n : ℝ)

lemma normDegVar_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ normDegVar G := by
  unfold normDegVar
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Deleting at most `ε n²` edges reduces `normDegVar` by at most `8 ε`. -/
lemma normDegVar_sub_le {n : ℕ} (hn : 2 ≤ n) {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    (hG_le : 2 * G.edgeFinset.card ≤ n ^ 2)
    {ε : ℝ} (hdel : ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ ε * (n : ℝ) ^ 2) :
    normDegVar G - normDegVar H ≤ 8 * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let qG : ℝ := (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  let qH : ℝ := (H.edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  let zG : Fin n → ℝ := fun i => (G.degree i : ℝ) / (n : ℝ) - 2 * qG
  let zH : Fin n → ℝ := fun i => (H.degree i : ℝ) / (n : ℝ) - 2 * qH
  have hHsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
  have hHcard_le : H.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hHsub
  have hqG_le : 2 * qG ≤ 1 := by
    dsimp only [qG]
    rw [mul_div_assoc', div_le_one (sq_pos_of_pos hn_pos)]
    exact_mod_cast hG_le
  have hqH_le : 2 * qH ≤ 1 := by
    dsimp only [qH]
    rw [mul_div_assoc', div_le_one (sq_pos_of_pos hn_pos)]
    have : 2 * H.edgeFinset.card ≤ n ^ 2 := by omega
    exact_mod_cast this
  have hq_diff : qG - qH ≤ ε := by
    have hs : G.edgeFinset.card - H.edgeFinset.card = (G.edgeFinset \ H.edgeFinset).card :=
      (Finset.card_sdiff_of_subset hHsub).symm
    have hdiff_r : (G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ) =
        ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
      rw [← hs, Nat.cast_sub hHcard_le]
    have h1 : qG - qH = ((G.edgeFinset \ H.edgeFinset).card : ℝ) / (n : ℝ) ^ 2 := by
      dsimp only [qG, qH]; rw [← sub_div, hdiff_r]
    rw [h1, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    exact hdel
  have hq_nn : 0 ≤ qG - qH := by
    dsimp only [qG, qH]; rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hHcard_le)) (sq_nonneg _)
  have hdeg_le : ∀ i : Fin n, H.degree i ≤ G.degree i := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun j hj =>
      (SimpleGraph.mem_neighborFinset G i j).mpr (hHG ((SimpleGraph.mem_neighborFinset H i j).mp hj))
  have hdeg_le_n : ∀ i : Fin n, (G.degree i : ℝ) / (n : ℝ) ≤ 1 := fun i => by
    rw [div_le_one hn_pos]
    have : G.degree i ≤ n := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      simpa using Finset.card_le_univ (G.neighborFinset i)
    exact_mod_cast this
  have hpt : ∀ i : Fin n,
      (zG i) ^ 2 - (zH i) ^ 2 ≤
        2 * (((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) + 2 * (qG - qH)) := by
    intro i
    have hzG1 : -1 ≤ zG i ∧ zG i ≤ 1 := by
      have h0 : 0 ≤ (G.degree i : ℝ) / (n : ℝ) := by positivity
      have h1 := hdeg_le_n i
      have hq0 : 0 ≤ 2 * qG := by dsimp only [qG]; positivity
      dsimp only [zG]; constructor <;> linarith
    have hzH1 : -1 ≤ zH i ∧ zH i ≤ 1 := by
      have h0 : 0 ≤ (H.degree i : ℝ) / (n : ℝ) := by positivity
      have h1 : (H.degree i : ℝ) / (n : ℝ) ≤ 1 :=
        le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hdeg_le i) (le_of_lt hn_pos)) (hdeg_le_n i)
      have hq0 : 0 ≤ 2 * qH := by dsimp only [qH]; positivity
      dsimp only [zH]; constructor <;> linarith
    have habs_sum : |zG i + zH i| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hd_nn : 0 ≤ ((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hdeg_le i)) (le_of_lt hn_pos)
    have habs_diff : |zG i - zH i| ≤ ((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) + 2 * (qG - qH) := by
      have hrew : zG i - zH i = ((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) - 2 * (qG - qH) := by
        dsimp only [zG, zH]; ring
      rw [hrew, abs_le]; constructor <;> linarith
    have hfac : (zG i) ^ 2 - (zH i) ^ 2 ≤ |zG i + zH i| * |zG i - zH i| := by
      rw [← abs_mul, show (zG i + zH i) * (zG i - zH i) = (zG i) ^ 2 - (zH i) ^ 2 by ring]
      exact le_abs_self _
    have hmul : |zG i + zH i| * |zG i - zH i| ≤
        2 * (((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) + 2 * (qG - qH)) :=
      mul_le_mul habs_sum habs_diff (abs_nonneg _) (by positivity)
    linarith
  have hsum_deg : ∑ i : Fin n, ((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) =
      2 * (n : ℝ) * (qG - qH) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    have hsG : (∑ i : Fin n, (G.degree i : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsH : (∑ i : Fin n, (H.degree i : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [hsG, hsH]; dsimp only [qG, qH]; field_simp
  have hsum : ∑ i : Fin n, ((zG i) ^ 2 - (zH i) ^ 2) ≤ 8 * (n : ℝ) * (qG - qH) := by
    calc
      ∑ i : Fin n, ((zG i) ^ 2 - (zH i) ^ 2)
          ≤ ∑ i : Fin n, 2 * (((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ) + 2 * (qG - qH)) :=
        Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * ((∑ i : Fin n, ((G.degree i : ℝ) - (H.degree i : ℝ)) / (n : ℝ)) +
            ∑ _i : Fin n, 2 * (qG - qH)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 8 * (n : ℝ) * (qG - qH) := by
        rw [hsum_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hvar : normDegVar G - normDegVar H =
      (∑ i : Fin n, ((zG i) ^ 2 - (zH i) ^ 2)) / (n : ℝ) := by
    unfold normDegVar; rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [hvar, div_le_iff₀ hn_pos]
  nlinarith

/-- **`PROOF.md` §2 + `EXACT.md` §2.2 (Vanishing degree variance)**:
if `e(G) = ⌊n²/4⌋ + 1` and `k_ℓ(G) ≤ (1/8 + δ) n²`, then `normDegVar G ≤ v`. -/
theorem degree_variance_small (hclean : WalkToCycleCleaningProp) {v : ℝ} (hv : 0 < v) :
    ∃ (δ c₀ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < c₀ ∧
      ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (maxCompatible G ℓ : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2 →
        normDegVar G ≤ v := by
  let lam : ℝ := min (1 / 4) (v / 256)
  have hlam_pos : 0 < lam := by positivity
  have hlam_le14 : lam ≤ 1 / 4 := min_le_left _ _
  have hlam_lev : lam ≤ v / 256 := min_le_right _ _
  let δ : ℝ := (1 / 32) * Real.sqrt (lam * v / 8)
  have hδ_pos : 0 < δ := by positivity
  let ε_del : ℝ := min (v / 16) (lam * v / 16)
  have hε_pos : 0 < ε_del := by positivity
  obtain ⟨c₀, n₀_bad, hc₀_pos, hbad⟩ := bad_edge_deletion_all_odd (ε := ε_del / 2) (by positivity)
  obtain ⟨n₀_cl, hcl⟩ := hclean (ε_del / 2) (by positivity)
  let n₀ : ℕ := max 4 (max n₀_bad n₀_cl)
  refine ⟨δ, c₀, n₀, hδ_pos, hc₀_pos, ?_⟩
  intro n ℓ G hn hℓ7 hℓodd hℓc₀ hedge hk_le
  by_contra hvar_gt
  push Not at hvar_gt
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnbad : n₀_bad ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hncl : n₀_cl ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  -- Step 1: Delete bad edges (`G' ≤ G`), then apply spectral cleaning (`H ≤ G'`)!
  obtain ⟨G', hG'G, hdel1, hcompat_bad⟩ := hbad n ℓ G hnbad hℓ7 hℓodd hℓc₀
  obtain ⟨H, hHG', hdel2, hclean_H⟩ := hcl n hncl G'
  have hHG : H ≤ G := le_trans hHG' hG'G
  have hdel_tot : ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ ε_del * (n : ℝ) ^ 2 := by
    have hsub : G.edgeFinset \ H.edgeFinset ⊆
        (G.edgeFinset \ G'.edgeFinset) ∪ (G'.edgeFinset \ H.edgeFinset) := by
      intro e he; rw [Finset.mem_sdiff] at he
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases hG' : e ∈ G'.edgeFinset
      · exact Or.inr ⟨hG', he.2⟩
      · exact Or.inl ⟨he.1, hG'⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcr : ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤
        ((G.edgeFinset \ G'.edgeFinset).card : ℝ) + ((G'.edgeFinset \ H.edgeFinset).card : ℝ) := by
      exact_mod_cast hc
    linarith
  have h2G_le : 2 * G.edgeFinset.card ≤ n ^ 2 := by
    rw [hedge]
    have : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le _ _
    nlinarith
  -- Step 2: Variance and density of `H` remain large!
  have hV_H : v / 2 ≤ normDegVar H := by
    have hsub := normDegVar_sub_le (by omega) hHG h2G_le hdel_tot
    have hεv : ε_del ≤ v / 16 := min_le_left _ _
    linarith
  let qH : ℝ := (H.edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have hqH_ge : 1 / 4 - ε_del ≤ qH := by
    have hG_gt : (n : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ) := by
      rw [hedge]
      have hnat : n ^ 2 < 4 * (n ^ 2 / 4 + 1) := by omega
      have hr : ((n ^ 2 : ℕ) : ℝ) < ((4 * (n ^ 2 / 4 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr ⊢; linarith
    have hHsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
    have hs : G.edgeFinset.card - H.edgeFinset.card = (G.edgeFinset \ H.edgeFinset).card :=
      (Finset.card_sdiff_of_subset hHsub).symm
    have hHle : H.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hHsub
    have hdiff_r : (G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ) =
        ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by rw [← hs, Nat.cast_sub hHle]
    dsimp only [qH]
    rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
    linarith
  -- Step 3: Reweight `H` with `w i = (1 + lam * zH i) / n` and apply `variance_reweight_bound`!
  let zH : Fin n → ℝ := fun i => (H.degree i : ℝ) / (n : ℝ) - 2 * qH
  let w : Fin n → ℝ := fun i => (1 + lam * zH i) / (n : ℝ)
  have hzH_bdd : ∀ i : Fin n, -1 ≤ zH i ∧ zH i ≤ 1 := by
    intro i
    have h2H_le : 2 * H.edgeFinset.card ≤ n ^ 2 := by
      have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hHG); omega
    have hqH_le : 2 * qH ≤ 1 := by
      dsimp only [qH]; rw [mul_div_assoc', div_le_one (sq_pos_of_pos hn_pos)]
      exact_mod_cast h2H_le
    have hqH_nn : 0 ≤ 2 * qH := by dsimp only [qH]; positivity
    have hd_nn : 0 ≤ (H.degree i : ℝ) / (n : ℝ) := by positivity
    have hd_le1 : (H.degree i : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : H.degree i ≤ n := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        simpa using Finset.card_le_univ (H.neighborFinset i)
      exact_mod_cast this
    dsimp only [zH]; constructor <;> linarith
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i => by
    dsimp only [w]; apply div_nonneg _ (le_of_lt hn_pos)
    nlinarith only [(hzH_bdd i).1, hlam_pos, hlam_le14]
  have hw_le : ∀ i : Fin n, w i ≤ (1 + lam) / (n : ℝ) := fun i => by
    dsimp only [w]; apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    nlinarith only [(hzH_bdd i).2, hlam_pos]
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    have hshake : (∑ i : Fin n, (H.degree i : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    have hsum_z : ∑ i : Fin n, zH i = 0 := by
      simp only [zH, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hshake, qH]
      field_simp; ring
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_z, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (ne_of_gt hn_pos)
  have hQ_ge : 1 / 4 + lam * v / 8 ≤ edgeWeight H w := by
    have hrew := variance_reweight_bound H (by simp; omega : 0 < Fintype.card (Fin n)) (le_of_lt hlam_pos)
    have hcard_eq : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
    simp only [hcard_eq] at hrew
    change qH + (lam - lam ^ 2 / 2) * normDegVar H ≤ edgeWeight H w at hrew
    have hε_lam : ε_del ≤ lam * v / 16 := min_le_right _ _
    have hlam_fac : (7 / 8 : ℝ) * lam ≤ lam - lam ^ 2 / 2 := by nlinarith only [hlam_pos, hlam_le14]
    have hterm : (7 / 16 : ℝ) * (lam * v) ≤ (lam - lam ^ 2 / 2) * normDegVar H := by
      nlinarith only [hlam_fac, hV_H, hlam_pos, hv]
    linarith [hrew, hqH_ge, hε_lam, hterm]
  have hQ_gt : (1 / 4 : ℝ) < edgeWeight H w := by nlinarith only [hQ_ge, hlam_pos, hv]
  -- Step 4: Apply `weighted_walk_theorem` and `threshold_T_bound`!
  obtain ⟨m, F, ⟨hm_ge, hm_le1⟩, hD_nn, hFsub, hFwalk, hFweight⟩ :=
    weighted_walk_theorem H hw_nn hw_sum hQ_gt
  have hT_bd := threshold_T_bound (Q := edgeWeight H w) (u := 1 - m)
    (T := (1 - m) / 2 * ((1 - m) + Real.sqrt (1 / 2 - edgeWeight H w - (1 - m) + (1 - m) ^ 2)))
    hQ_gt (by linarith) (by linarith) hD_nn rfl
  have hF_wt_lo : 1 / 8 + (1 / 4) * Real.sqrt (lam * v / 8) ≤ ∑ e ∈ F, sym2Weight w e := by
    have hsqrt_le : Real.sqrt (lam * v / 8) ≤ Real.sqrt (edgeWeight H w - 1 / 4) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith [hFweight, hT_bd.1, hT_bd.2, hQ_ge]
  -- Step 5: Every pair of distinct edges in `F` is `ℓ`-compatible in `G`!
  have hFcompat : IsCompatibleFamily G ℓ F := by
    refine ⟨hFsub.trans (SimpleGraph.edgeFinset_mono hHG), ?_⟩
    intro e₁ h1 e₂ h2 hne
    have hw7 : OnClosedSevenWalk H e₁ e₂ := hFwalk e₁ h1 e₂ h2 hne
    have hc7 : Compatible G' 7 e₁ e₂ := hclean_H e₁ (hFsub h1) e₂ (hFsub h2) hne hw7
    exact hcompat_bad e₁ e₂ hne hc7
  have hFcard_le : (F.card : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast card_le_maxCompatible hFcompat) hk_le
  have hF_wt_hi : ∑ e ∈ F, sym2Weight w e ≤ (1 + lam) ^ 2 * (1 / 8 + δ) := by
    have hpt : ∀ e ∈ F, sym2Weight w e ≤ (1 + lam) ^ 2 / (n : ℝ) ^ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
          simp only [sym2Weight, Sym2.lift_mk]
          have ha := hw_le a; have hb := hw_le b
          have ha0 := hw_nn a; have hb0 := hw_nn b
          calc
            w a * w b ≤ ((1 + lam) / (n : ℝ)) * ((1 + lam) / (n : ℝ)) :=
              mul_le_mul ha hb hb0 (by positivity)
            _ = (1 + lam) ^ 2 / (n : ℝ) ^ 2 := by ring
    calc
      ∑ e ∈ F, sym2Weight w e ≤ ∑ _e ∈ F, ((1 + lam) ^ 2 / (n : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = (F.card : ℝ) * ((1 + lam) ^ 2 / (n : ℝ) ^ 2) := by simp
      _ ≤ ((1 / 8 + δ) * (n : ℝ) ^ 2) * ((1 + lam) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hFcard_le (by positivity)
      _ = (1 + lam) ^ 2 * (1 / 8 + δ) := by field_simp
  -- Contradiction: `(1 + lam)^2 * (1/8 + δ) < 1/8 + (1/4) √(lam * v / 8)`!
  have hlam_lt_sqrt : (1 / 2 : ℝ) * lam < (1 / 8 : ℝ) * Real.sqrt (lam * v / 8) := by
    have hsq : ((1 / 2 : ℝ) * lam) ^ 2 < ((1 / 8 : ℝ) * Real.sqrt (lam * v / 8)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hlam_pos, hlam_lev, hv]
    nlinarith only [hsq, hlam_pos, Real.sqrt_nonneg (lam * v / 8)]
  have hδ_lt_sqrt : (2 : ℝ) * δ < (1 / 8 : ℝ) * Real.sqrt (lam * v / 8) := by
    dsimp only [δ]
    have : 0 < Real.sqrt (lam * v / 8) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have h1lam_le : (1 + lam) ^ 2 ≤ 2 := by nlinarith only [hlam_pos, hlam_le14]
  have hexp : (1 + lam) ^ 2 * (1 / 8 + δ) ≤ 1 / 8 + (1 / 2) * lam + 2 * δ := by
    have h1 : (1 + lam) ^ 2 * (1 / 8) ≤ 1 / 8 + (1 / 2) * lam := by nlinarith only [hlam_pos, hlam_le14]
    nlinarith only [h1, h1lam_le, hδ_pos]
  linarith

end DegreeVariance

/-! ## 3. Minimum-degree pruning (`PROOF.md` §2) -/

section MinDegreePruning

/-- Exact Nat identity `(N - 1)² / 4 + N / 2 = N² / 4` for `N ≥ 1`. -/
private lemma sq_pred_div_four_add (N : ℕ) (hN : 1 ≤ N) :
    (N - 1) ^ 2 / 4 + N / 2 = N ^ 2 / 4 := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h1 : N = 2 * m := by omega
    have h2 : N ^ 2 = 4 * (m * m) := by rw [h1]; ring
    have h3 : (N - 1) ^ 2 = 4 * (m * (m - 1)) + 1 := by
      cases m with | zero => omega | succ k => have : N - 1 = 2 * k + 1 := by omega
                                               rw [this]; simp only [Nat.add_sub_cancel]; ring
    rw [h2, h3, Nat.mul_div_cancel_left _ (by omega)]
    have h4 : (4 * (m * (m - 1)) + 1) / 4 = m * (m - 1) := by omega
    rw [h4, show N / 2 = m by omega]
    cases m with | zero => omega | succ k => simp; ring
  · have h1 : N = 2 * m + 1 := by omega
    have h2 : N ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [h1]; ring
    have h3 : (N - 1) ^ 2 = 4 * (m * m) := by rw [show N - 1 = 2 * m by omega]; ring
    rw [h2, h3, Nat.mul_div_cancel_left _ (by omega)]
    have h4 : (4 * (m * (m + 1)) + 1) / 4 = m * (m + 1) := by omega
    rw [h4, show N / 2 = m by omega]; ring

/-- Minimum-degree pruning under small degree variance (`PROOF.md` §2):
produces `U ⊆ Finset.univ` with `|U| ≥ (1 - h) n`, strict edge excess `|U|²/4 < e(G[U])`,
and minimum induced degree `≥ |U|/2 - h n`. -/
theorem min_degree_pruning_variance {n : ℕ} (G : SimpleGraph (Fin n))
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 20)
    (hn : 100 / h ≤ (n : ℝ))
    (hvar : normDegVar G ≤ h ^ 4 / 64) :
    ∃ U : Finset (Fin n),
      (1 - h) * (n : ℝ) ≤ (U.card : ℝ) ∧
      U.card ^ 2 / 4 < (inducedEdgeFinset G U).card ∧
      ∀ u ∈ U, (U.card : ℝ) / 2 - h * (n : ℝ) ≤ ((G.neighborFinset u ∩ U).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hhn : 100 ≤ h * (n : ℝ) := by linarith [(div_le_iff₀ hh0).mp hn]
  let t₀ : ℕ := Nat.floor (h * (n : ℝ) / 2)
  have ht₀_le : (t₀ : ℝ) ≤ h * (n : ℝ) / 2 := Nat.floor_le (by positivity)
  have ht₀_gt : h * (n : ℝ) / 2 - 1 < (t₀ : ℝ) := Nat.sub_one_lt_floor _
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun U =>
    n - U.card ≤ t₀ ∧
    U.card ^ 2 / 4 < (inducedEdgeFinset G U).card ∧
    ∀ x ∈ Uᶜ, (G.degree x : ℝ) < (n : ℝ) / 2 - h * (n : ℝ) / 2
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, Finset.card_univ, Fintype.card_fin,
      Nat.sub_self, Nat.zero_le, inducedEdgeFinset_univ, hedge, Nat.lt_succ_self,
      Finset.compl_univ, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_self]
  obtain ⟨U, hUmem, hUmin⟩ := Finset.exists_min_image S Finset.card ⟨Finset.univ, huniv_mem⟩
  simp only [S, Finset.mem_filter] at hUmem
  rcases hUmem with ⟨_, hUt₀, hUexc, hUlow⟩
  -- Bound `Uᶜ.card` via Markov's inequality on `normDegVar G`!
  let qG : ℝ := (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have h2qG_ge : (1 / 2 : ℝ) ≤ 2 * qG := by
    dsimp only [qG]
    rw [hedge]
    have hnat : n ^ 2 < 4 * (n ^ 2 / 4 + 1) := by omega
    have hr : (n : ℝ) ^ 2 < 4 * ((n ^ 2 / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hn_pos)]
    linarith
  have hUc_le : (Uᶜ.card : ℝ) ≤ (h ^ 2 / 16) * (n : ℝ) := by
    have hmark : (Uᶜ.card : ℝ) * (h / 2) ^ 2 ≤ (n : ℝ) * normDegVar G := by
      have hterm : ∀ x ∈ Uᶜ, (h / 2) ^ 2 ≤ ((G.degree x : ℝ) / (n : ℝ) - 2 * qG) ^ 2 := by
        intro x hx
        have hdx := hUlow x hx
        have hdiff : h / 2 < 2 * qG - (G.degree x : ℝ) / (n : ℝ) := by
          have : (G.degree x : ℝ) / (n : ℝ) < 1 / 2 - h / 2 := by
            rw [div_lt_iff₀ hn_pos]; linarith
          linarith
        nlinarith only [hdiff, hh0]
      calc
        (Uᶜ.card : ℝ) * (h / 2) ^ 2 = ∑ _x ∈ Uᶜ, (h / 2) ^ 2 := by simp
        _ ≤ ∑ x ∈ Uᶜ, ((G.degree x : ℝ) / (n : ℝ) - 2 * qG) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ x : Fin n, ((G.degree x : ℝ) / (n : ℝ) - 2 * qG) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = (n : ℝ) * normDegVar G := by
            unfold normDegVar; dsimp only [qG]
            exact (mul_div_cancel₀ _ (ne_of_gt hn_pos)).symm
    have h1 : (Uᶜ.card : ℝ) * (h ^ 2 / 4) ≤ (n : ℝ) * (h ^ 4 / 64) := by
      have : (h / 2) ^ 2 = h ^ 2 / 4 := by ring
      rw [this] at hmark
      nlinarith only [hmark, hvar, hn_pos]
    have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh0
    have hpow4 : h ^ 4 = h ^ 2 * h ^ 2 := by ring
    nlinarith only [h1, hh2_pos, hpow4]
  have hUc_eq : Uᶜ.card = n - U.card := by simp [Finset.card_compl, Fintype.card_fin]
  have hUcard_ge : (1 - h) * (n : ℝ) ≤ (U.card : ℝ) := by
    have h1 : U.card + Uᶜ.card = n := by simp
    have h1r : (U.card : ℝ) + (Uᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
    nlinarith only [h1r, hUc_le, hh0, hh1, hn_pos]
  have hU_lt_t₀ : n - U.card < t₀ := by
    have : ((n - U.card : ℕ) : ℝ) < (t₀ : ℝ) := by
      rw [← hUc_eq]; nlinarith only [hUc_le, ht₀_gt, hh0, hh1, hhn, hn_pos]
    exact_mod_cast this
  refine ⟨U, hUcard_ge, hUexc, ?_⟩
  intro u huU
  by_contra hlt
  push Not at hlt
  -- Show `U.erase u ∈ S`, contradicting minimality of `U.card`!
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, huU⟩
  have hUle_n : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hdeg_le_half : (G.neighborFinset u ∩ U).card ≤ U.card / 2 := by
    have hr : ((G.neighborFinset u ∩ U).card : ℝ) < (U.card : ℝ) / 2 - 1 := by linarith
    have h2 : 2 * (G.neighborFinset u ∩ U).card < U.card := by
      have : (2 * ((G.neighborFinset u ∩ U).card : ℝ)) < (U.card : ℝ) := by linarith
      exact_mod_cast this
    omega
  have her_card : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem huU
  have her_exc : (U.erase u).card ^ 2 / 4 < (inducedEdgeFinset G (U.erase u)).card := by
    rw [her_card]
    have h1 := card_inducedEdgeFinset_erase G huU
    have h2 := sq_pred_div_four_add U.card hUpos
    omega
  have hu_low : (G.degree u : ℝ) < (n : ℝ) / 2 - h * (n : ℝ) / 2 := by
    have hpart_nb : G.degree u = (G.neighborFinset u ∩ U).card + (G.neighborFinset u ∩ Uᶜ).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint
          (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      by_cases hv : v ∈ U <;> simp [hv]
    have hnb_Uc : (G.neighborFinset u ∩ Uᶜ).card ≤ Uᶜ.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hr : (G.degree u : ℝ) ≤ ((G.neighborFinset u ∩ U).card : ℝ) + (Uᶜ.card : ℝ) := by
      have : G.degree u ≤ (G.neighborFinset u ∩ U).card + Uᶜ.card := by omega
      exact_mod_cast this
    have hUle_r : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUle_n
    have hUc_le_t₀ : (Uᶜ.card : ℝ) ≤ h * (n : ℝ) / 2 := by
      nlinarith only [hUc_le, hh0, hh1, hn_pos]
    linarith
  have her_mem : U.erase u ∈ S := by
    simp only [S, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, her_exc, ?_⟩
    · rw [her_card]; omega
    · intro x hx
      rw [Finset.mem_compl, Finset.mem_erase, not_and] at hx
      by_cases hxu : x = u
      · subst hxu; exact hu_low
      · exact hUlow x (Finset.mem_compl.mpr (hx hxu))
  have hmin := hUmin (U.erase u) her_mem
  rw [her_card] at hmin
  omega

end MinDegreePruning

end RainbowSevenCycle
