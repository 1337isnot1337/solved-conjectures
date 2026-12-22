import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleStabHelpers
import Conjectures.RainbowSevenCycleStabBipFam
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearly bipartite gap for all odd cycles (`PROOF.md` §1 + `EXACT.md` §2.1)

Combines `nearly_bipartite_case1_family` and `nearly_bipartite_case2_family` with the
maximum-cut counting estimates to prove `nearly_bipartite_gap`: any `n`-vertex graph with
more than `⌊n²/4⌋` edges and at most `δ n²` internal edges has an `ℓ`-compatible family
of size at least `(1/6 - η) n²` for all odd `7 ≤ ℓ ≤ c₀ n`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section NearlyBipartite

/-- Quantitative Case 1 lower bound for `nearly_bipartite_gap`. -/
private lemma nearly_bipartite_case1_bound {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (P1 Q1 P1t Q1t : Finset (Fin n)) (M_typ : ℕ) {α η : ℝ}
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1 / 1000) (hα_leη : α ≤ η / 20)
    (hαn : (100 : ℝ) ≤ α * (n : ℝ))
    (hn2000 : 2000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓodd : Odd ℓ)
    (hM_typ_le : (M_typ : ℝ) ≤ α * (n : ℝ))
    (hdisj : Disjoint P1 Q1) (hP1t : P1t ⊆ P1) (hQ1t : Q1t ⊆ Q1)
    (hP1d : ∀ x ∈ P1t, Q1t.card ≤ (Q1t.filter (G.Adj x)).card + M_typ)
    (hQ1d : ∀ y ∈ Q1t, P1t.card ≤ (P1t.filter (G.Adj y)).card + M_typ)
    (hs1P : 2 * M_typ + ℓ + 4 < P1t.card) (hs1Q : 2 * M_typ + ℓ + 4 < Q1t.card)
    (hP1c : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (P1t.card : ℝ))
    (hQ1c : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (Q1t.card : ℝ))
    (hex : ∃ u ∈ P1, ∃ v ∈ P1, G.Adj u v ∧
      ((Q1.card - (G.neighborFinset u ∩ Q1).card : ℕ) : ℝ) < (n : ℝ) / 12 ∧
      ((Q1.card - (G.neighborFinset v ∩ Q1).card : ℕ) : ℝ) < (n : ℝ) / 12) :
    (1 / 6 - η) * (n : ℝ) ^ 2 ≤ (maxCompatible G ℓ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα2 : α ^ 2 ≤ α / 1000 := by nlinarith only [hα_pos, hα_le1]
  have hα2n : 2 * α ^ 2 * (n : ℝ) ≤ α * (n : ℝ) := by nlinarith only [hα2, hn_pos, hα_pos]
  rcases hex with ⟨u, hu, v, hv, huv, hmu, hmv⟩
  set S : Finset (Fin n) := Q1t.filter (fun s => G.Adj u s ∧ G.Adj v s) with hS_def
  have hS_card_ge : (1 / 3 - 2 * α ^ 2) * (n : ℝ) ≤ (S.card : ℝ) := by
    have hmiss_sub : Q1t \ S ⊆ (Q1 \ (G.neighborFinset u ∩ Q1)) ∪ (Q1 \ (G.neighborFinset v ∩ Q1)) := by
      intro s hs
      rw [Finset.mem_sdiff, hS_def, Finset.mem_filter] at hs
      have hsQ1 : s ∈ Q1 := hQ1t hs.1
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      by_cases hus : G.Adj u s
      · exact Or.inr ⟨hsQ1, fun h => hs.2 ⟨hs.1, hus, h.1⟩⟩
      · exact Or.inl ⟨hsQ1, fun h => hus h.1⟩
    have h1 := (Finset.card_le_card hmiss_sub).trans (Finset.card_union_le _ _)
    have hSsub : S ⊆ Q1t := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hSsub,
      Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_right] at h1
    have hS_le : S.card ≤ Q1t.card := Finset.card_le_card hSsub
    have hnat : Q1t.card ≤ S.card + (Q1.card - (G.neighborFinset u ∩ Q1).card) +
        (Q1.card - (G.neighborFinset v ∩ Q1).card) := by omega
    have hr : (Q1t.card : ℝ) ≤ (S.card : ℝ) +
        ((Q1.card - (G.neighborFinset u ∩ Q1).card : ℕ) : ℝ) +
        ((Q1.card - (G.neighborFinset v ∩ Q1).card : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hS_size : M_typ + 4 < S.card := by
    have : (M_typ + 4 : ℝ) < (S.card : ℝ) := by
      have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2000
      have hαn_le : α * (n : ℝ) ≤ (n : ℝ) / 1000 := by nlinarith only [hα_le1, hn_pos]
      linarith
    exact_mod_cast this
  have hfam := nearly_bipartite_case1_family G P1 Q1 P1t Q1t M_typ hdisj hP1t hQ1t
    hP1d hQ1d hℓ7 hℓodd hs1P hs1Q hu hv huv S (Finset.filter_subset _ _)
    (fun s hs => (Finset.mem_filter.mp hs).2) hS_size
  have hk_ge := card_le_maxCompatible hfam
  have hdisj_er : Disjoint ((P1t.erase u).erase v) S :=
    hdisj.mono ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hP1t))
      ((Finset.filter_subset _ _).trans hQ1t)
  rw [card_crossEdgeFinset G hdisj_er] at hk_ge
  have hdeg_a : ∀ a ∈ (P1t.erase u).erase v, S.card - M_typ ≤ (G.neighborFinset a ∩ S).card := by
    intro a ha
    have haP1t : a ∈ P1t := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
    have haQ := hP1d a haP1t
    have hsub : S \ (G.neighborFinset a ∩ S) ⊆ Q1t \ Q1t.filter (G.Adj a) := by
      intro s hs; rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hs
      rw [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hs.1).1, fun h => hs.2 ⟨h.2, hs.1⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
    have h1 : (G.neighborFinset a ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : (Q1t.filter (G.Adj a)).card ≤ Q1t.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hsum_ge : ((P1t.erase u).erase v).card * (S.card - M_typ) ≤ maxCompatible G ℓ := by
    calc
      ((P1t.erase u).erase v).card * (S.card - M_typ)
          = ∑ _a ∈ (P1t.erase u).erase v, (S.card - M_typ) := by simp
      _ ≤ ∑ a ∈ (P1t.erase u).erase v, (G.neighborFinset a ∩ S).card := Finset.sum_le_sum hdeg_a
      _ ≤ maxCompatible G ℓ := hk_ge
  have her_ge : (P1t.card : ℝ) - 2 ≤ (((P1t.erase u).erase v).card : ℝ) := by
    have h1 : P1t.card - 1 ≤ (P1t.erase u).card := by
      by_cases h : u ∈ P1t; rw [Finset.card_erase_of_mem h]; rw [Finset.erase_eq_of_notMem h]; omega
    have h2 : (P1t.erase u).card - 1 ≤ ((P1t.erase u).erase v).card := by
      by_cases h : v ∈ P1t.erase u; rw [Finset.card_erase_of_mem h]; rw [Finset.erase_eq_of_notMem h]; omega
    have h3 : P1t.card ≤ ((P1t.erase u).erase v).card + 2 := by omega
    have h3r : (P1t.card : ℝ) ≤ (((P1t.erase u).erase v).card : ℝ) + 2 := by exact_mod_cast h3
    linarith
  have hSM_ge : (S.card : ℝ) - (M_typ : ℝ) ≤ ((S.card - M_typ : ℕ) : ℝ) := by
    have hle : M_typ ≤ S.card := by omega
    rw [Nat.cast_sub hle]
  have hprod_r : (((P1t.erase u).erase v).card : ℝ) * ((S.card - M_typ : ℕ) : ℝ) ≤
      (maxCompatible G ℓ : ℝ) := by exact_mod_cast hsum_ge
  have hP_lo : (1 / 2 - 2 * α) * (n : ℝ) ≤ (((P1t.erase u).erase v).card : ℝ) := by linarith
  have hS_lo : (1 / 3 - 2 * α) * (n : ℝ) ≤ ((S.card - M_typ : ℕ) : ℝ) := by linarith
  have hmul_lo : ((1 / 2 - 2 * α) * (n : ℝ)) * ((1 / 3 - 2 * α) * (n : ℝ)) ≤
      (((P1t.erase u).erase v).card : ℝ) * ((S.card - M_typ : ℕ) : ℝ) :=
    mul_le_mul hP_lo hS_lo (by nlinarith only [hα_le1, hn_pos]) (by nlinarith only [hα_le1, hn_pos])
  have hcoeff : 1 / 6 - η ≤ (1 / 2 - 2 * α) * (1 / 3 - 2 * α) := by
    nlinarith only [hα_pos, hα_le1, hα_leη, sq_nonneg α]
  have hfinal : (1 / 6 - η) * (n : ℝ) ^ 2 ≤ ((1 / 2 - 2 * α) * (n : ℝ)) * ((1 / 3 - 2 * α) * (n : ℝ)) := by
    have heq : ((1 / 2 - 2 * α) * (n : ℝ)) * ((1 / 3 - 2 * α) * (n : ℝ)) =
        ((1 / 2 - 2 * α) * (1 / 3 - 2 * α)) * (n : ℝ) ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  linarith

/-- Quantitative Case 2 lower bound for `nearly_bipartite_gap`. -/
private lemma nearly_bipartite_case2_bound {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (P1 Q1 P1t Q1t : Finset (Fin n)) (M_typ Xcard : ℕ) {α η : ℝ}
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1 / 1000) (hη_pos : 0 < η)
    (hαn : (100 : ℝ) ≤ α * (n : ℝ))
    (hn2000 : 2000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓodd : Odd ℓ)
    (hM_typ_le : (M_typ : ℝ) ≤ α * (n : ℝ))
    (hX_le : (Xcard : ℝ) ≤ 24 * α ^ 4 * (n : ℝ))
    (hdisj : Disjoint P1 Q1) (hP1t : P1t ⊆ P1) (hQ1t : Q1t ⊆ Q1)
    (hP1d : ∀ z ∈ P1t, Q1t.card ≤ (Q1t.filter (G.Adj z)).card + M_typ)
    (hQ1d : ∀ y ∈ Q1t, P1t.card ≤ (P1t.filter (G.Adj y)).card + M_typ)
    (hs1P : 2 * M_typ + ℓ + 6 < P1t.card) (hs1Q : 2 * M_typ + ℓ + 6 < Q1t.card)
    (hP1c : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (P1t.card : ℝ))
    (hQ1c : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (Q1t.card : ℝ))
    (hP1a : ((P1 \ P1t).card : ℝ) ≤ 2 * α ^ 3 * (n : ℝ))
    (hQ1a : ((Q1 \ Q1t).card : ℝ) ≤ 2 * α ^ 3 * (n : ℝ))
    {x : Fin n} (hxP1 : x ∈ P1)
    (hxloc : (G.neighborFinset x ∩ P1).card ≤ (G.neighborFinset x ∩ Q1).card)
    (hxmiss : (n : ℝ) / 12 ≤ ((Q1.card - (G.neighborFinset x ∩ Q1).card : ℕ) : ℝ))
    (hxdin : Q1.card - (G.neighborFinset x ∩ Q1).card ≤ (G.neighborFinset x ∩ P1).card + Xcard)
    (hQ1lo : (1 / 2 - α ^ 2) * (n : ℝ) ≤ (Q1.card : ℝ)) :
    (1 / 6 - η) * (n : ℝ) ^ 2 ≤ (maxCompatible G ℓ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2000
  have hα2 : α ^ 2 ≤ α / 1000 := by nlinarith only [hα_pos, hα_le1]
  have hα3 : α ^ 3 ≤ α ^ 2 / 1000 := by
    have : α ^ 3 = α ^ 2 * α := by ring
    rw [this]; nlinarith only [hα_pos, hα_le1, sq_nonneg α]
  have hα4 : α ^ 4 ≤ α ^ 2 / 1000000 := by
    have : α ^ 4 = α ^ 3 * α := by ring
    rw [this]; nlinarith only [hα_pos, hα_le1, hα3]
  have hαn_le : α * (n : ℝ) ≤ (n : ℝ) / 1000 := by nlinarith only [hα_le1, hn_pos]
  have hα2n_le : α ^ 2 * (n : ℝ) ≤ α * (n : ℝ) / 1000 := by nlinarith only [hα2, hn_pos]
  have hα3n_le : α ^ 3 * (n : ℝ) ≤ α ^ 2 * (n : ℝ) / 1000 := by nlinarith only [hα3, hn_pos]
  have hα4n_le : α ^ 4 * (n : ℝ) ≤ α ^ 2 * (n : ℝ) / 1000000 := by nlinarith only [hα4, hn_pos]
  set S : Finset (Fin n) := (P1t.erase x).filter (G.Adj x) with hS_def
  set T : Finset (Fin n) := Q1t.filter (G.Adj x) with hT_def
  have hS_ge : ((G.neighborFinset x ∩ P1).card : ℝ) - ((P1 \ P1t).card : ℝ) ≤ (S.card : ℝ) := by
    have hsub : (G.neighborFinset x ∩ P1) \ S ⊆ P1 \ P1t := by
      intro z hz; rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        hS_def, Finset.mem_filter, Finset.mem_erase] at hz
      refine Finset.mem_sdiff.mpr ⟨hz.1.2, fun hzP1t => hz.2 ⟨⟨hz.1.1.ne.symm, hzP1t⟩, hz.1.1⟩⟩
    have hle := Finset.card_le_card hsub
    have hSsub : S ⊆ G.neighborFinset x ∩ P1 := fun z hz => by
      rw [hS_def, Finset.mem_filter, Finset.mem_erase] at hz
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr hz.2, hP1t hz.1.2⟩
    rw [Finset.card_sdiff_of_subset hSsub] at hle
    have hSc : S.card ≤ (G.neighborFinset x ∩ P1).card := Finset.card_le_card hSsub
    have hr : ((G.neighborFinset x ∩ P1).card : ℝ) - (S.card : ℝ) ≤ ((P1 \ P1t).card : ℝ) := by
      rw [← Nat.cast_sub hSc]; exact_mod_cast hle
    linarith
  have hT_ge : ((G.neighborFinset x ∩ Q1).card : ℝ) - ((Q1 \ Q1t).card : ℝ) ≤ (T.card : ℝ) := by
    have hsub : (G.neighborFinset x ∩ Q1) \ T ⊆ Q1 \ Q1t := by
      intro y hy; rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        hT_def, Finset.mem_filter] at hy
      exact Finset.mem_sdiff.mpr ⟨hy.1.2, fun hyQ1t => hy.2 ⟨hyQ1t, hy.1.1⟩⟩
    have hle := Finset.card_le_card hsub
    have hTsub : T ⊆ G.neighborFinset x ∩ Q1 := fun y hy => by
      rw [hT_def, Finset.mem_filter] at hy
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x y).mpr hy.2, hQ1t hy.1⟩
    rw [Finset.card_sdiff_of_subset hTsub] at hle
    have hTc : T.card ≤ (G.neighborFinset x ∩ Q1).card := Finset.card_le_card hTsub
    have hr : ((G.neighborFinset x ∩ Q1).card : ℝ) - (T.card : ℝ) ≤ ((Q1 \ Q1t).card : ℝ) := by
      rw [← Nat.cast_sub hTc]; exact_mod_cast hle
    linarith
  have hxP1_ge : (n : ℝ) / 12 - 24 * α ^ 4 * (n : ℝ) ≤ ((G.neighborFinset x ∩ P1).card : ℝ) := by
    have hr : ((Q1.card - (G.neighborFinset x ∩ Q1).card : ℕ) : ℝ) ≤
        ((G.neighborFinset x ∩ P1).card : ℝ) + (Xcard : ℝ) := by exact_mod_cast hxdin
    linarith
  have hxQ1_ge : (n : ℝ) / 12 - 24 * α ^ 4 * (n : ℝ) ≤ ((G.neighborFinset x ∩ Q1).card : ℝ) := by
    have hr : ((G.neighborFinset x ∩ P1).card : ℝ) ≤ ((G.neighborFinset x ∩ Q1).card : ℝ) := by
      exact_mod_cast hxloc
    linarith
  have hS_size : M_typ + 4 < S.card := by
    have : (M_typ + 4 : ℝ) < (S.card : ℝ) := by linarith
    exact_mod_cast this
  have hT_size : M_typ + 4 < T.card := by
    have : (M_typ + 4 : ℝ) < (T.card : ℝ) := by linarith
    exact_mod_cast this
  have hfam0 :=
    nearly_bipartite_case2_family G P1 Q1 P1t Q1t M_typ hdisj hP1t hQ1t hP1d hQ1d
      hℓ7 hℓodd hs1P hs1Q hxP1 S T (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun s hs => (Finset.mem_filter.mp hs).2) (fun t ht => (Finset.mem_filter.mp ht).2)
      hS_size hT_size
  set F := (crossEdgeFinset G (P1t.erase x) Q1t).filter
    (fun e => ∃ a ∈ P1t.erase x, ∃ b ∈ Q1t, e = s(a, b) ∧ (a ∈ S ∨ b ∈ T)) with hF_def
  have hfam : IsCompatibleFamily G ℓ F := by
    have htr : ∀ F₀ : Finset (Sym2 (Fin n)), (∀ e, e ∈ F₀ ↔ e ∈ F) →
        IsCompatibleFamily G ℓ F₀ → IsCompatibleFamily G ℓ F := by
      intro F₀ hiff h; have : F₀ = F := Finset.ext hiff; rwa [← this]
    exact htr _ (fun e => by simp [hF_def]) hfam0
  have hk_ge := card_le_maxCompatible hfam
  set GoodPairs : Finset (Fin n × Fin n) := (S ×ˢ Q1t) ∪ ((P1t.erase x) ×ˢ T) with hGP_def
  set AdjGood : Finset (Fin n × Fin n) := GoodPairs.filter (fun p => G.Adj p.1 p.2) with hAG_def
  have hAdj_le_F : AdjGood.card ≤ F.card := by
    have himg : AdjGood.image (fun p : Fin n × Fin n => s(p.1, p.2)) ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hp, rfl⟩
      rw [hAG_def, Finset.mem_filter, hGP_def, Finset.mem_union,
        Finset.mem_product, Finset.mem_product] at hp
      rw [hF_def]
      simp only [crossEdgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      rcases hp with ⟨⟨haS, hbQ⟩ | ⟨haP, hbT⟩, hab⟩
      · have haP : a ∈ P1t.erase x := (Finset.mem_filter.mp haS).1
        exact ⟨⟨hab, a, haP, b, hbQ, rfl⟩, a, haP, b, hbQ, rfl, Or.inl haS⟩
      · have hbQ : b ∈ Q1t := (Finset.mem_filter.mp hbT).1
        exact ⟨⟨hab, a, haP, b, hbQ, rfl⟩, a, haP, b, hbQ, rfl, Or.inr hbT⟩
    have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (AdjGood : Set (Fin n × Fin n)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Finset.mem_coe, hAG_def, hGP_def, Finset.mem_filter, Finset.mem_union,
        Finset.mem_product] at h1 h2
      have ha1 : a₁ ∈ P1 := by
        rcases h1.1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hP1t (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
        · exact hP1t (Finset.mem_erase.mp h).2
      have hb2 : b₂ ∈ Q1 := by
        rcases h2.1 with ⟨_, h⟩ | ⟨_, h⟩
        · exact hQ1t h
        · exact hQ1t (Finset.mem_filter.mp h).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hb2 (Finset.disjoint_left.mp hdisj ha1)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hMiss_le : (GoodPairs \ AdjGood).card ≤ P1t.card * M_typ := by
    have hsub : GoodPairs \ AdjGood ⊆
        P1t.biUnion (fun a => (Q1t \ Q1t.filter (G.Adj a)).image (fun b => (a, b))) := by
      intro ⟨a, b⟩ hp
      rw [Finset.mem_sdiff, hAG_def, Finset.mem_filter] at hp
      have haP1t : a ∈ P1t := by
        rcases Finset.mem_union.mp hp.1 with h | h
        · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1).2
        · exact (Finset.mem_erase.mp (Finset.mem_product.mp h).1).2
      have hbQ1t : b ∈ Q1t := by
        rcases Finset.mem_union.mp hp.1 with h | h
        · exact (Finset.mem_product.mp h).2
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
      refine Finset.mem_biUnion.mpr ⟨a, haP1t, Finset.mem_image.mpr ⟨b, ?_, rfl⟩⟩
      exact Finset.mem_sdiff.mpr ⟨hbQ1t, fun hb => hp.2 ⟨hp.1, (Finset.mem_filter.mp hb).2⟩⟩
    calc
      (GoodPairs \ AdjGood).card
          ≤ (P1t.biUnion (fun a => (Q1t \ Q1t.filter (G.Adj a)).image (fun b => (a, b)))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ a ∈ P1t, ((Q1t \ Q1t.filter (G.Adj a)).image (fun b => (a, b))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ a ∈ P1t, (Q1t \ Q1t.filter (G.Adj a)).card :=
        Finset.sum_le_sum fun a _ => Finset.card_image_le
      _ ≤ ∑ _a ∈ P1t, M_typ := Finset.sum_le_sum fun a ha => by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          have := hP1d a ha; omega
      _ = P1t.card * M_typ := by simp
  have hGood_card : GoodPairs.card + S.card * T.card =
      S.card * Q1t.card + (P1t.erase x).card * T.card := by
    have hinter : (S ×ˢ Q1t) ∩ ((P1t.erase x) ×ˢ T) = S ×ˢ T := by
      ext ⟨a, b⟩
      simp only [Finset.mem_inter, Finset.mem_product]
      constructor
      · rintro ⟨⟨haS, _⟩, ⟨_, hbT⟩⟩; exact ⟨haS, hbT⟩
      · rintro ⟨haS, hbT⟩
        exact ⟨⟨haS, (Finset.mem_filter.mp hbT).1⟩, ⟨(Finset.mem_filter.mp haS).1, hbT⟩⟩
    have hu := Finset.card_union_add_card_inter (S ×ˢ Q1t) ((P1t.erase x) ×ˢ T)
    rw [hinter, Finset.card_product, Finset.card_product, Finset.card_product] at hu
    exact hu
  let σ : ℝ := (S.card : ℝ) / (n : ℝ)
  let ρ : ℝ := (T.card : ℝ) / (n : ℝ)
  have hσ_nn : 0 ≤ σ := by positivity
  have hρ_nn : 0 ≤ ρ := by positivity
  have hσρ_le1 : σ + ρ ≤ 1 := by
    have hST_disj : Disjoint S T :=
      hdisj.mono ((Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hP1t))
        ((Finset.filter_subset _ _).trans hQ1t)
    have hcard_le : S.card + T.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hST_disj]
      simpa using Finset.card_le_univ (S ∪ T)
    have hr : (S.card : ℝ) + (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_le
    dsimp only [σ, ρ]
    rw [← add_div, div_le_one hn_pos]
    exact hr
  have hσρ_ge : 1 / 2 - 2 * α ^ 2 ≤ σ + ρ := by
    have hsum_deg : (Q1.card : ℝ) - (Xcard : ℝ) ≤
        ((G.neighborFinset x ∩ P1).card : ℝ) + ((G.neighborFinset x ∩ Q1).card : ℝ) := by
      have hle_Q1 : (G.neighborFinset x ∩ Q1).card ≤ Q1.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hnat : Q1.card ≤ (G.neighborFinset x ∩ P1).card + (G.neighborFinset x ∩ Q1).card + Xcard := by
        omega
      have hr : (Q1.card : ℝ) ≤ ((G.neighborFinset x ∩ P1).card : ℝ) +
          ((G.neighborFinset x ∩ Q1).card : ℝ) + (Xcard : ℝ) := by exact_mod_cast hnat
      linarith
    have hST_ge : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by linarith
    dsimp only [σ, ρ]
    rw [← add_div, le_div_iff₀ hn_pos]
    exact hST_ge
  let σ' : ℝ := max σ (1 / 2 - ρ)
  have hgap := bipartite_cut_gap_ineq (σ := σ') (ρ := ρ)
    (by dsimp only [σ']; linarith [le_max_right σ (1 / 2 - ρ)])
    (by
      dsimp only [σ']
      rcases le_total σ (1 / 2 - ρ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; exact hσρ_le1)
  have hσ'_diff : 0 ≤ σ' - σ ∧ σ' - σ ≤ 2 * α ^ 2 := by
    dsimp only [σ']
    constructor
    · linarith [le_max_left σ (1 / 2 - ρ)]
    · rcases le_total σ (1 / 2 - ρ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [sq_nonneg α]
  have hgap_σρ : (3 : ℝ) / 16 - α ^ 2 ≤ (σ + ρ) / 2 - σ * ρ := by
    have hid : ((σ' + ρ) / 2 - σ' * ρ) - ((σ + ρ) / 2 - σ * ρ) =
        (σ' - σ) * (1 / 2 - ρ) := by ring
    have hle : (σ' - σ) * (1 / 2 - ρ) ≤ (2 * α ^ 2) * (1 / 2) := by
      have h1 : (σ' - σ) * (1 / 2 - ρ) ≤ (σ' - σ) * (1 / 2) := by
        nlinarith only [hσ'_diff.1, hρ_nn]
      linarith only [h1, hσ'_diff.2]
    linarith
  have her_ge : (1 / 2 - α) * (n : ℝ) ≤ ((P1t.erase x).card : ℝ) := by
    have h1 : P1t.card - 1 ≤ (P1t.erase x).card := by
      by_cases h : x ∈ P1t; rw [Finset.card_erase_of_mem h]; rw [Finset.erase_eq_of_notMem h]; omega
    have h2 : P1t.card ≤ (P1t.erase x).card + 1 := by omega
    have h2r : (P1t.card : ℝ) ≤ ((P1t.erase x).card : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hQ1t_ge : (1 / 2 - α) * (n : ℝ) ≤ (Q1t.card : ℝ) := by linarith
  have hGood_r : (GoodPairs.card : ℝ) + (S.card : ℝ) * (T.card : ℝ) =
      (S.card : ℝ) * (Q1t.card : ℝ) + ((P1t.erase x).card : ℝ) * (T.card : ℝ) := by
    exact_mod_cast hGood_card
  have hGood_lo : ((3 : ℝ) / 16 - α ^ 2 - α) * (n : ℝ) ^ 2 ≤ (GoodPairs.card : ℝ) := by
    have h1 : (S.card : ℝ) * ((1 / 2 - α) * (n : ℝ)) ≤ (S.card : ℝ) * (Q1t.card : ℝ) :=
      mul_le_mul_of_nonneg_left hQ1t_ge (Nat.cast_nonneg _)
    have h2 : ((1 / 2 - α) * (n : ℝ)) * (T.card : ℝ) ≤ ((P1t.erase x).card : ℝ) * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_right her_ge (Nat.cast_nonneg _)
    have hSn : (S.card : ℝ) = σ * (n : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have hTn : (T.card : ℝ) = ρ * (n : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
    have h3 : ((σ + ρ) / 2 - σ * ρ - α * (σ + ρ)) * (n : ℝ) ^ 2 ≤ (GoodPairs.card : ℝ) := by
      have hid : (σ * (n : ℝ)) * ((1 / 2 - α) * (n : ℝ)) + ((1 / 2 - α) * (n : ℝ)) * (ρ * (n : ℝ)) -
          (σ * (n : ℝ)) * (ρ * (n : ℝ)) = ((σ + ρ) / 2 - σ * ρ - α * (σ + ρ)) * (n : ℝ) ^ 2 := by ring
      rw [hSn, hTn] at hGood_r; rw [hSn] at h1; rw [hTn] at h2
      linarith only [hGood_r, h1, h2, hid]
    have hcoeff : (3 : ℝ) / 16 - α ^ 2 - α ≤ (σ + ρ) / 2 - σ * ρ - α * (σ + ρ) := by
      have hα_s : α * (σ + ρ) ≤ α := by nlinarith only [hα_pos, hσρ_le1]
      linarith only [hgap_σρ, hα_s]
    have h4 : ((3 : ℝ) / 16 - α ^ 2 - α) * (n : ℝ) ^ 2 ≤
        ((σ + ρ) / 2 - σ * ρ - α * (σ + ρ)) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith
  have hMiss_r : ((GoodPairs \ AdjGood).card : ℝ) ≤ α * (n : ℝ) ^ 2 := by
    have h1 : ((GoodPairs \ AdjGood).card : ℝ) ≤ (P1t.card : ℝ) * (M_typ : ℝ) := by
      exact_mod_cast hMiss_le
    have hP1t_le_n : (P1t.card : ℝ) ≤ (n : ℝ) := by
      have : P1t.card ≤ n := by simpa using Finset.card_le_univ P1t
      exact_mod_cast this
    have h2 : (P1t.card : ℝ) * (M_typ : ℝ) ≤ (n : ℝ) * (α * (n : ℝ)) :=
      mul_le_mul hP1t_le_n hM_typ_le (Nat.cast_nonneg _) (le_of_lt hn_pos)
    linarith
  have hAdj_ge : (GoodPairs.card : ℝ) - ((GoodPairs \ AdjGood).card : ℝ) ≤ (AdjGood.card : ℝ) := by
    have hsub : AdjGood ⊆ GoodPairs := Finset.filter_subset _ _
    have hs : AdjGood.card + (GoodPairs \ AdjGood).card = GoodPairs.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub; omega
    have hsr : (AdjGood.card : ℝ) + ((GoodPairs \ AdjGood).card : ℝ) = (GoodPairs.card : ℝ) := by
      exact_mod_cast hs
    linarith
  have hk_r : (AdjGood.card : ℝ) ≤ (maxCompatible G ℓ : ℝ) := by
    exact_mod_cast (le_trans hAdj_le_F hk_ge)
  have hcoeff2 : 1 / 6 - η ≤ (3 : ℝ) / 16 - α ^ 2 - 2 * α := by linarith
  have hfinal : (1 / 6 - η) * (n : ℝ) ^ 2 ≤ ((3 : ℝ) / 16 - α ^ 2 - 2 * α) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg _)
  linarith

/-- **Nearly Bipartite Gap (`PROOF.md` §1 + `EXACT.md` §2.1)**:
for every `η > 0`, there exist `δ > 0`, `c₀ > 0`, and `n₀ : ℕ` such that whenever `n ≥ n₀`,
`7 ≤ ℓ` is odd with `(ℓ : ℝ) ≤ c₀ * n`, `G` has strictly more than `n²/4` edges, and some
bipartition `(P₀, P₀ᶜ)` has at most `δ n²` internal edges, we have
`maxCompatible G ℓ ≥ (1/6 - η) n²`. -/
theorem nearly_bipartite_gap {η : ℝ} (hη : 0 < η) :
    ∃ (δ c₀ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < c₀ ∧
      ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)) (P₀ : Finset (Fin n)),
        n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
        n ^ 2 / 4 < G.edgeFinset.card →
        (((inducedEdgeFinset G P₀).card + (inducedEdgeFinset G P₀ᶜ).card : ℕ) : ℝ) ≤ δ * (n : ℝ) ^ 2 →
        (1 / 6 - η) * (n : ℝ) ^ 2 ≤ (maxCompatible G ℓ : ℝ) := by
  let α : ℝ := min (η / 20) (1 / 1000)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 / 1000 := min_le_right _ _
  have hα_leη : α ≤ η / 20 := min_le_left _ _
  let δ : ℝ := α ^ 4
  have hδ_pos : 0 < δ := by positivity
  let c₀ : ℝ := 1 / 100
  let n₀ : ℕ := max 2000 (Nat.ceil (100 / α))
  refine ⟨δ, c₀, n₀, hδ_pos, by positivity, ?_⟩
  intro n ℓ G P₀ hn hℓ7 hℓodd hℓc₀ hedge hP₀int
  have hn2000 : 2000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hαn : (100 : ℝ) ≤ α * (n : ℝ) := by
    have h1 : 100 / α ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    linarith [(div_le_iff₀ hα_pos).mp h1]
  -- Take a maximum cut `(P, Pᶜ)`.
  obtain ⟨P, hPmax, hPloc, hQloc, _⟩ := exists_max_cut G
  have hPQ : Disjoint P Pᶜ := disjoint_compl_right
  have hPQ_card : P.card + Pᶜ.card = n := by simp
  have hcut_P0 := card_edgeFinset_cut_partition G P₀
  have hcut_P := card_edgeFinset_cut_partition G P
  let I : ℕ := (inducedEdgeFinset G P).card + (inducedEdgeFinset G Pᶜ).card
  let C : ℕ := (crossEdgeFinset G P Pᶜ).card
  have hI_le_P0 : I ≤ (inducedEdgeFinset G P₀).card + (inducedEdgeFinset G P₀ᶜ).card := by
    have h1 := hPmax P₀; dsimp only [I]; omega
  have hI_le_δ : (I : ℝ) ≤ δ * (n : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast hI_le_P0) hP₀int
  have hC_le_PQ : C ≤ P.card * Pᶜ.card := card_crossEdgeFinset_le G hPQ
  let M_tot : ℕ := P.card * Pᶜ.card - C
  have hPQ_le_n2 : P.card * Pᶜ.card ≤ n ^ 2 / 4 := by
    have h1 : 4 * (P.card * Pᶜ.card) ≤ (P.card + Pᶜ.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((P.card : ℤ) - (Pᶜ.card : ℤ))]
    rw [hPQ_card] at h1; omega
  have hM_lt_I : M_tot < I := by
    dsimp only [M_tot, C, I] at hC_le_PQ ⊢; omega
  have hM_le_δ : (M_tot : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have : (M_tot : ℝ) ≤ (I : ℝ) := by exact_mod_cast le_of_lt hM_lt_I
    linarith
  have hPQ_bal : |(P.card : ℝ) - (n : ℝ) / 2| ≤ α ^ 2 * (n : ℝ) ∧
      |(Pᶜ.card : ℝ) - (n : ℝ) / 2| ≤ α ^ 2 * (n : ℝ) := by
    have h4C : (n : ℝ) ^ 2 - 4 * (P.card : ℝ) * (Pᶜ.card : ℝ) ≤ 4 * δ * (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) := by
        have hnat : n ^ 2 < 4 * G.edgeFinset.card := by omega
        have hr : ((n ^ 2 : ℕ) : ℝ) < (4 * G.edgeFinset.card : ℕ) := by exact_mod_cast hnat
        push_cast at hr; linarith
      have h2 : (G.edgeFinset.card : ℝ) = (I : ℝ) + (C : ℝ) := by
        have : G.edgeFinset.card = I + C := by dsimp only [I, C]; omega
        exact_mod_cast this
      have h3 : (C : ℝ) ≤ (P.card : ℝ) * (Pᶜ.card : ℝ) := by exact_mod_cast hC_le_PQ
      linarith
    have hsum : (P.card : ℝ) + (Pᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hPQ_card
    have hsq : ((P.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (α ^ 2 * (n : ℝ)) ^ 2 := by
      have hid : 4 * ((P.card : ℝ) - (n : ℝ) / 2) ^ 2 =
          (n : ℝ) ^ 2 - 4 * (P.card : ℝ) * (Pᶜ.card : ℝ) := by
        rw [show (Pᶜ.card : ℝ) = (n : ℝ) - (P.card : ℝ) by linarith]; ring
      dsimp only [δ] at h4C
      have hpow : (α ^ 2 * (n : ℝ)) ^ 2 = α ^ 4 * (n : ℝ) ^ 2 := by ring
      linarith only [hid, h4C, hpow]
    have hP_b : |(P.card : ℝ) - (n : ℝ) / 2| ≤ α ^ 2 * (n : ℝ) :=
      abs_le_of_sq_le_sq hsq (by positivity)
    have hQ_b : |(Pᶜ.card : ℝ) - (n : ℝ) / 2| ≤ α ^ 2 * (n : ℝ) := by
      have : (Pᶜ.card : ℝ) - (n : ℝ) / 2 = -((P.card : ℝ) - (n : ℝ) / 2) := by linarith
      rwa [this, abs_neg]
    exact ⟨hP_b, hQ_b⟩
  let miss : Fin n → ℕ := fun x =>
    if x ∈ P then Pᶜ.card - (G.neighborFinset x ∩ Pᶜ).card
    else P.card - (G.neighborFinset x ∩ P).card
  have hsum_missP : ∑ x ∈ P, miss x = M_tot := by
    have h1 : ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card = C := (card_crossEdgeFinset G hPQ).symm
    have h2 : ∀ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card ≤ Pᶜ.card :=
      fun x _ => Finset.card_le_card Finset.inter_subset_right
    have h3 : ∑ x ∈ P, miss x + ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card = ∑ _x ∈ P, Pᶜ.card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx
      simp only [miss, hx, ↓reduceIte]
      have := h2 x hx; omega
    simp only [Finset.sum_const, smul_eq_mul] at h3
    dsimp only [M_tot]; omega
  have hsum_missQ : ∑ y ∈ Pᶜ, miss y = M_tot := by
    have h1 : ∑ y ∈ Pᶜ, (G.neighborFinset y ∩ P).card = C := by
      rw [← card_crossEdgeFinset G hPQ.symm, crossEdgeFinset_comm]
    have h2 : ∀ y ∈ Pᶜ, (G.neighborFinset y ∩ P).card ≤ P.card :=
      fun y _ => Finset.card_le_card Finset.inter_subset_right
    have h3 : ∑ y ∈ Pᶜ, miss y + ∑ y ∈ Pᶜ, (G.neighborFinset y ∩ P).card = ∑ _y ∈ Pᶜ, P.card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y hy
      have hyP : y ∉ P := Finset.mem_compl.mp hy
      simp only [miss, hyP, ↓reduceIte]
      have := h2 y hy; omega
    simp only [Finset.sum_const, smul_eq_mul] at h3
    dsimp only [M_tot]; rw [mul_comm] at h3; omega
  let M_typ : ℕ := Nat.floor (α * (n : ℝ))
  set P_typ : Finset (Fin n) := P.filter (fun x => miss x ≤ M_typ) with hPtyp_def
  set Q_typ : Finset (Fin n) := Pᶜ.filter (fun y => miss y ≤ M_typ) with hQtyp_def
  have hM_typ_ge : α * (n : ℝ) - 1 < (M_typ : ℝ) := Nat.sub_one_lt_floor _
  have hM_typ_le : (M_typ : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hM_typ_pos : (α / 2) * (n : ℝ) ≤ (M_typ : ℝ) := by linarith
  have hα2 : α ^ 2 ≤ α / 1000 := by nlinarith only [hα_pos, hα_le1]
  have hα3 : α ^ 3 ≤ α ^ 2 / 1000 := by
    have : α ^ 3 = α ^ 2 * α := by ring
    rw [this]; nlinarith only [hα_pos, hα_le1, sq_nonneg α]
  have hα4 : α ^ 4 ≤ α ^ 2 / 1000000 := by
    have : α ^ 4 = α ^ 3 * α := by ring
    rw [this]; nlinarith only [hα_pos, hα_le1, hα3]
  have hαn_le : α * (n : ℝ) ≤ (n : ℝ) / 1000 := by nlinarith only [hα_le1, hn_pos]
  have hα2n_le : α ^ 2 * (n : ℝ) ≤ α * (n : ℝ) / 1000 := by nlinarith only [hα2, hn_pos]
  have hα3n_le : α ^ 3 * (n : ℝ) ≤ α ^ 2 * (n : ℝ) / 1000 := by nlinarith only [hα3, hn_pos]
  have hPatyp : ((P \ P_typ).card : ℝ) ≤ 2 * α ^ 3 * (n : ℝ) := by
    have hmark : (P \ P_typ).card * M_typ ≤ M_tot := by
      calc
        (P \ P_typ).card * M_typ = ∑ _x ∈ P \ P_typ, M_typ := by simp
        _ ≤ ∑ x ∈ P \ P_typ, miss x := Finset.sum_le_sum fun x hx => by
            rw [Finset.mem_sdiff, hPtyp_def, Finset.mem_filter] at hx
            have : ¬ miss x ≤ M_typ := fun h => hx.2 ⟨hx.1, h⟩
            omega
        _ ≤ ∑ x ∈ P, miss x := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = M_tot := hsum_missP
    have hmr : ((P \ P_typ).card : ℝ) * (M_typ : ℝ) ≤ α ^ 4 * (n : ℝ) ^ 2 :=
      le_trans (by exact_mod_cast hmark) hM_le_δ
    have h1 : ((P \ P_typ).card : ℝ) * ((α / 2) * (n : ℝ)) ≤ (2 * α ^ 3 * (n : ℝ)) * ((α / 2) * (n : ℝ)) := by
      have hid : (2 * α ^ 3 * (n : ℝ)) * ((α / 2) * (n : ℝ)) = α ^ 4 * (n : ℝ) ^ 2 := by ring
      rw [hid]
      exact le_trans (mul_le_mul_of_nonneg_left hM_typ_pos (Nat.cast_nonneg _)) hmr
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hQatyp : ((Pᶜ \ Q_typ).card : ℝ) ≤ 2 * α ^ 3 * (n : ℝ) := by
    have hmark : (Pᶜ \ Q_typ).card * M_typ ≤ M_tot := by
      calc
        (Pᶜ \ Q_typ).card * M_typ = ∑ _y ∈ Pᶜ \ Q_typ, M_typ := by simp
        _ ≤ ∑ y ∈ Pᶜ \ Q_typ, miss y := Finset.sum_le_sum fun y hy => by
            rw [Finset.mem_sdiff, hQtyp_def, Finset.mem_filter] at hy
            have : ¬ miss y ≤ M_typ := fun h => hy.2 ⟨hy.1, h⟩
            omega
        _ ≤ ∑ y ∈ Pᶜ, miss y := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = M_tot := hsum_missQ
    have hmr : ((Pᶜ \ Q_typ).card : ℝ) * (M_typ : ℝ) ≤ α ^ 4 * (n : ℝ) ^ 2 :=
      le_trans (by exact_mod_cast hmark) hM_le_δ
    have h1 : ((Pᶜ \ Q_typ).card : ℝ) * ((α / 2) * (n : ℝ)) ≤ (2 * α ^ 3 * (n : ℝ)) * ((α / 2) * (n : ℝ)) := by
      have hid : (2 * α ^ 3 * (n : ℝ)) * ((α / 2) * (n : ℝ)) = α ^ 4 * (n : ℝ) ^ 2 := by ring
      rw [hid]
      exact le_trans (mul_le_mul_of_nonneg_left hM_typ_pos (Nat.cast_nonneg _)) hmr
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hPt_card : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (P_typ.card : ℝ) := by
    have hsub : P_typ ⊆ P := Finset.filter_subset _ _
    have hs : P_typ.card + (P \ P_typ).card = P.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub; omega
    have hsr : (P_typ.card : ℝ) + ((P \ P_typ).card : ℝ) = (P.card : ℝ) := by exact_mod_cast hs
    have hPlo := (abs_le.mp hPQ_bal.1).1
    linarith
  have hQt_card : (1 / 2 - 2 * α ^ 2) * (n : ℝ) ≤ (Q_typ.card : ℝ) := by
    have hsub : Q_typ ⊆ Pᶜ := Finset.filter_subset _ _
    have hs : Q_typ.card + (Pᶜ \ Q_typ).card = Pᶜ.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub; omega
    have hsr : (Q_typ.card : ℝ) + ((Pᶜ \ Q_typ).card : ℝ) = (Pᶜ.card : ℝ) := by exact_mod_cast hs
    have hQlo := (abs_le.mp hPQ_bal.2).1
    linarith
  have hPtyp_deg : ∀ x ∈ P_typ, Q_typ.card ≤ (Q_typ.filter (G.Adj x)).card + M_typ := by
    intro x hx
    rw [hPtyp_def, Finset.mem_filter] at hx
    have hsub : Q_typ \ Q_typ.filter (G.Adj x) ⊆ Pᶜ \ (G.neighborFinset x ∩ Pᶜ) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hy1 : y ∈ Q_typ := hy.1
      have hy2 : y ∉ Q_typ.filter (G.Adj x) := hy.2
      rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨(Finset.mem_filter.mp (hQtyp_def ▸ hy1)).1,
        fun h => hy2 (Finset.mem_filter.mpr ⟨hy1, h.1⟩)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_sdiff_of_subset Finset.inter_subset_right] at hle
    have hxmiss : Pᶜ.card - (G.neighborFinset x ∩ Pᶜ).card ≤ M_typ := by
      simpa [miss, hx.1] using hx.2
    have h1 : (Q_typ.filter (G.Adj x)).card ≤ Q_typ.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hQtyp_deg : ∀ y ∈ Q_typ, P_typ.card ≤ (P_typ.filter (G.Adj y)).card + M_typ := by
    intro y hy
    rw [hQtyp_def, Finset.mem_filter] at hy
    have hsub : P_typ \ P_typ.filter (G.Adj y) ⊆ P \ (G.neighborFinset y ∩ P) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hx1 : x ∈ P_typ := hx.1
      have hx2 : x ∉ P_typ.filter (G.Adj y) := hx.2
      rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨(Finset.mem_filter.mp (hPtyp_def ▸ hx1)).1,
        fun h => hx2 (Finset.mem_filter.mpr ⟨hx1, h.1⟩)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_sdiff_of_subset Finset.inter_subset_right] at hle
    have hyP : y ∉ P := Finset.mem_compl.mp hy.1
    have hymiss : P.card - (G.neighborFinset y ∩ P).card ≤ M_typ := by
      simpa [miss, hyP] using hy.2
    have h1 : (P_typ.filter (G.Adj y)).card ≤ P_typ.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hsizeP : 2 * M_typ + ℓ + 6 < P_typ.card := by
    have : (2 * M_typ + ℓ + 6 : ℝ) < (P_typ.card : ℝ) := by
      have hℓ_r : (ℓ : ℝ) ≤ (1 / 100) * (n : ℝ) := hℓc₀
      have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2000
      linarith
    exact_mod_cast this
  have hsizeQ : 2 * M_typ + ℓ + 6 < Q_typ.card := by
    have : (2 * M_typ + ℓ + 6 : ℝ) < (Q_typ.card : ℝ) := by
      have hℓ_r : (ℓ : ℝ) ≤ (1 / 100) * (n : ℝ) := hℓc₀
      have hn_r : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2000
      linarith
    exact_mod_cast this
  by_cases hc1P : ∃ u ∈ P, ∃ v ∈ P, G.Adj u v ∧
      ((Pᶜ.card - (G.neighborFinset u ∩ Pᶜ).card : ℕ) : ℝ) < (n : ℝ) / 12 ∧
      ((Pᶜ.card - (G.neighborFinset v ∩ Pᶜ).card : ℕ) : ℝ) < (n : ℝ) / 12
  · exact nearly_bipartite_case1_bound G P Pᶜ P_typ Q_typ M_typ hα_pos hα_le1 hα_leη hαn hn2000
      hℓ7 hℓodd hM_typ_le hPQ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hPtyp_deg hQtyp_deg (by omega) (by omega) hPt_card hQt_card hc1P
  · by_cases hc1Q : ∃ u ∈ Pᶜ, ∃ v ∈ Pᶜ, G.Adj u v ∧
        ((P.card - (G.neighborFinset u ∩ P).card : ℕ) : ℝ) < (n : ℝ) / 12 ∧
        ((P.card - (G.neighborFinset v ∩ P).card : ℕ) : ℝ) < (n : ℝ) / 12
    · exact nearly_bipartite_case1_bound G Pᶜ P Q_typ P_typ M_typ hα_pos hα_le1 hα_leη hαn hn2000
        hℓ7 hℓodd hM_typ_le hPQ.symm (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hQtyp_deg hPtyp_deg (by omega) (by omega) hQt_card hPt_card hc1Q
    · -- Case 2: Every internal edge meets `X = {x | miss x ≥ n / 12}`!
      let X : Finset (Fin n) := Finset.univ.filter (fun x => (n : ℝ) / 12 ≤ (miss x : ℝ))
      let XP : Finset (Fin n) := X ∩ P
      let XQ : Finset (Fin n) := X ∩ Pᶜ
      have hX_part : X = XP ∪ XQ := by
        ext x; simp only [XP, XQ, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hx : x ∈ P <;> simp [hx]
      have hXP_le : (XP.card : ℝ) ≤ 12 * α ^ 4 * (n : ℝ) := by
        have hsum : (XP.card : ℝ) * ((n : ℝ) / 12) ≤ (M_tot : ℝ) := by
          calc
            (XP.card : ℝ) * ((n : ℝ) / 12) = ∑ _x ∈ XP, ((n : ℝ) / 12) := by simp
            _ ≤ ∑ x ∈ XP, (miss x : ℝ) := Finset.sum_le_sum fun x hx =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
            _ ≤ ∑ x ∈ P, (miss x : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  (fun _ _ _ => Nat.cast_nonneg _)
            _ = (M_tot : ℝ) := by exact_mod_cast hsum_missP
        have hmul : (XP.card : ℝ) * (n : ℝ) ≤ (12 * α ^ 4 * (n : ℝ)) * (n : ℝ) := by
          dsimp only [δ] at hM_le_δ; linarith
        exact le_of_mul_le_mul_right hmul hn_pos
      have hXQ_le : (XQ.card : ℝ) ≤ 12 * α ^ 4 * (n : ℝ) := by
        have hsum : (XQ.card : ℝ) * ((n : ℝ) / 12) ≤ (M_tot : ℝ) := by
          calc
            (XQ.card : ℝ) * ((n : ℝ) / 12) = ∑ _y ∈ XQ, ((n : ℝ) / 12) := by simp
            _ ≤ ∑ y ∈ XQ, (miss y : ℝ) := Finset.sum_le_sum fun y hy =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
            _ ≤ ∑ y ∈ Pᶜ, (miss y : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  (fun _ _ _ => Nat.cast_nonneg _)
            _ = (M_tot : ℝ) := by exact_mod_cast hsum_missQ
        have hmul : (XQ.card : ℝ) * (n : ℝ) ≤ (12 * α ^ 4 * (n : ℝ)) * (n : ℝ) := by
          dsimp only [δ] at hM_le_δ; linarith
        exact le_of_mul_le_mul_right hmul hn_pos
      have hX_le : (X.card : ℝ) ≤ 24 * α ^ 4 * (n : ℝ) := by
        have h1 : X.card ≤ XP.card + XQ.card := by rw [hX_part]; exact Finset.card_union_le _ _
        have h1r : (X.card : ℝ) ≤ (XP.card : ℝ) + (XQ.card : ℝ) := by exact_mod_cast h1
        linarith
      let din : Fin n → ℕ := fun x =>
        if x ∈ P then (G.neighborFinset x ∩ P).card else (G.neighborFinset x ∩ Pᶜ).card
      have hI_le_sum_din : I ≤ ∑ x ∈ X, din x := by
        have hEP : (inducedEdgeFinset G P).card ≤ ∑ x ∈ XP, (G.neighborFinset x ∩ P).card := by
          have hsub : inducedEdgeFinset G P ⊆
              XP.biUnion (fun x => (G.neighborFinset x ∩ P).image (fun v => s(x, v))) := by
            intro e he
            simp only [inducedEdgeFinset, Finset.mem_filter] at he
            induction e using Sym2.ind with
            | _ u v =>
                have huv := SimpleGraph.mem_edgeFinset.mp he.1
                have huP := he.2 u (Sym2.mem_mk_left u v)
                have hvP := he.2 v (Sym2.mem_mk_right u v)
                have hor : u ∈ X ∨ v ∈ X := by
                  by_contra hnor; push Not at hnor
                  apply hc1P
                  refine ⟨u, huP, v, hvP, huv, ?_, ?_⟩
                  · have huX : ¬ (n : ℝ) / 12 ≤ (miss u : ℝ) := fun h =>
                      hnor.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    simpa [miss, huP] using lt_of_not_ge huX
                  · have hvX : ¬ (n : ℝ) / 12 ≤ (miss v : ℝ) := fun h =>
                      hnor.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    simpa [miss, hvP] using lt_of_not_ge hvX
                rcases hor with huX | hvX
                · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huX, huP⟩,
                    Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv, hvP⟩, rfl⟩⟩
                · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_inter.mpr ⟨hvX, hvP⟩,
                    Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset G v u).mpr huv.symm, huP⟩, Sym2.eq_swap⟩⟩
          calc
            (inducedEdgeFinset G P).card ≤
                (XP.biUnion (fun x => (G.neighborFinset x ∩ P).image (fun v => s(x, v)))).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ x ∈ XP, ((G.neighborFinset x ∩ P).image (fun v => s(x, v))).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ x ∈ XP, (G.neighborFinset x ∩ P).card :=
              Finset.sum_le_sum fun x _ => Finset.card_image_le
        have hEQ : (inducedEdgeFinset G Pᶜ).card ≤ ∑ y ∈ XQ, (G.neighborFinset y ∩ Pᶜ).card := by
          have hsub : inducedEdgeFinset G Pᶜ ⊆
              XQ.biUnion (fun y => (G.neighborFinset y ∩ Pᶜ).image (fun v => s(y, v))) := by
            intro e he
            simp only [inducedEdgeFinset, Finset.mem_filter] at he
            induction e using Sym2.ind with
            | _ u v =>
                have huv := SimpleGraph.mem_edgeFinset.mp he.1
                have huQ := he.2 u (Sym2.mem_mk_left u v)
                have hvQ := he.2 v (Sym2.mem_mk_right u v)
                have huP : u ∉ P := Finset.mem_compl.mp huQ
                have hvP : v ∉ P := Finset.mem_compl.mp hvQ
                have hor : u ∈ X ∨ v ∈ X := by
                  by_contra hnor; push Not at hnor
                  apply hc1Q
                  refine ⟨u, huQ, v, hvQ, huv, ?_, ?_⟩
                  · have huX : ¬ (n : ℝ) / 12 ≤ (miss u : ℝ) := fun h =>
                      hnor.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    simpa [miss, huP] using lt_of_not_ge huX
                  · have hvX : ¬ (n : ℝ) / 12 ≤ (miss v : ℝ) := fun h =>
                      hnor.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    simpa [miss, hvP] using lt_of_not_ge hvX
                rcases hor with huX | hvX
                · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huX, huQ⟩,
                    Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset G u v).mpr huv, hvQ⟩, rfl⟩⟩
                · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_inter.mpr ⟨hvX, hvQ⟩,
                    Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset G v u).mpr huv.symm, huQ⟩, Sym2.eq_swap⟩⟩
          calc
            (inducedEdgeFinset G Pᶜ).card ≤
                (XQ.biUnion (fun y => (G.neighborFinset y ∩ Pᶜ).image (fun v => s(y, v)))).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ y ∈ XQ, ((G.neighborFinset y ∩ Pᶜ).image (fun v => s(y, v))).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ y ∈ XQ, (G.neighborFinset y ∩ Pᶜ).card :=
              Finset.sum_le_sum fun y _ => Finset.card_image_le
        have hdisj_X : Disjoint XP XQ := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [hX_part, Finset.sum_union hdisj_X]
        have sP : ∑ x ∈ XP, din x = ∑ x ∈ XP, (G.neighborFinset x ∩ P).card :=
          Finset.sum_congr rfl fun x hx => by simp only [din, (Finset.mem_inter.mp hx).2, ↓reduceIte]
        have sQ : ∑ y ∈ XQ, din y = ∑ y ∈ XQ, (G.neighborFinset y ∩ Pᶜ).card :=
          Finset.sum_congr rfl fun y hy => by
            have hyP : y ∉ P := Finset.mem_compl.mp (Finset.mem_inter.mp hy).2
            simp only [din, hyP, ↓reduceIte]
        rw [sP, sQ]; dsimp only [I]; omega
      have hsum_miss_X : ∑ x ∈ X, miss x ≤ M_tot + X.card * X.card := by
        let MissPairs : Finset (Fin n × Fin n) :=
          (P ×ˢ Pᶜ).filter (fun p => ¬ G.Adj p.1 p.2)
        have hMP_card : MissPairs.card = M_tot := by
          have hdisj_p : Disjoint MissPairs ((P ×ˢ Pᶜ).filter (fun p => G.Adj p.1 p.2)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hunion_p : MissPairs ∪ ((P ×ˢ Pᶜ).filter (fun p => G.Adj p.1 p.2)) = P ×ˢ Pᶜ := by
            ext p; simp only [MissPairs, Finset.mem_union, Finset.mem_filter]; tauto
          have hadj_card : ((P ×ˢ Pᶜ).filter (fun p => G.Adj p.1 p.2)).card = C := by
            rw [show C = ∑ a ∈ P, (G.neighborFinset a ∩ Pᶜ).card from card_crossEdgeFinset G hPQ]
            have hbi : (P.biUnion fun a => (G.neighborFinset a ∩ Pᶜ).image (fun b => (a, b))) =
                (P ×ˢ Pᶜ).filter (fun p => G.Adj p.1 p.2) := by
              ext ⟨a, b⟩
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
                SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
              constructor
              · rintro ⟨a', ha', b', ⟨hab, hb'⟩, rfl, rfl⟩; exact ⟨⟨ha', hb'⟩, hab⟩
              · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨a, ha, b, ⟨hab, hb⟩, rfl, rfl⟩
            rw [← hbi, Finset.card_biUnion]
            · apply Finset.sum_congr rfl; intro a _
              exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
            · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
              exact hne (congrArg Prod.fst h2').symm
          have htot := Finset.card_union_of_disjoint hdisj_p
          rw [hunion_p, Finset.card_product, hadj_card] at htot
          dsimp only [M_tot]; omega
        let MP_P := MissPairs.filter (fun p => p.1 ∈ XP)
        let MP_Q := MissPairs.filter (fun p => p.2 ∈ XQ)
        have hMP_P_card : MP_P.card = ∑ x ∈ XP, miss x := by
          have hbi : XP.biUnion (fun x => (Pᶜ \ (G.neighborFinset x ∩ Pᶜ)).image (fun y => (x, y))) = MP_P := by
            ext ⟨x, y⟩
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset, MP_P, MissPairs, Finset.mem_filter, Finset.mem_product,
              Prod.mk.injEq]
            constructor
            · rintro ⟨x', hx', y', ⟨hy', hnot⟩, rfl, rfl⟩
              exact ⟨⟨⟨(Finset.mem_inter.mp hx').2, hy'⟩, fun h => hnot ⟨h, hy'⟩⟩, hx'⟩
            · rintro ⟨⟨⟨hxP, hyQ⟩, hnot⟩, hxXP⟩
              exact ⟨x, hxXP, y, ⟨hyQ, fun h => hnot h.1⟩, rfl, rfl⟩
          rw [← hbi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl; intro x hx
            rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
              Finset.card_sdiff_of_subset Finset.inter_subset_right]
            simp only [miss, (Finset.mem_inter.mp hx).2, ↓reduceIte]
          · intro x₁ _ x₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
            exact hne (congrArg Prod.fst h2').symm
        have hMP_Q_card : MP_Q.card = ∑ y ∈ XQ, miss y := by
          have hbi : XQ.biUnion (fun y => (P \ (G.neighborFinset y ∩ P)).image (fun x => (x, y))) = MP_Q := by
            ext ⟨x, y⟩
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset, MP_Q, MissPairs, Finset.mem_filter, Finset.mem_product,
              Prod.mk.injEq]
            constructor
            · rintro ⟨y', hy', x', ⟨hx', hnot⟩, rfl, rfl⟩
              exact ⟨⟨⟨hx', (Finset.mem_inter.mp hy').2⟩, fun h => hnot ⟨h.symm, hx'⟩⟩, hy'⟩
            · rintro ⟨⟨⟨hxP, hyQ⟩, hnot⟩, hyXQ⟩
              exact ⟨y, hyXQ, x, ⟨hxP, fun h => hnot h.1.symm⟩, rfl, rfl⟩
          rw [← hbi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl; intro y hy
            rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
              Finset.card_sdiff_of_subset Finset.inter_subset_right]
            have hyP : y ∉ P := Finset.mem_compl.mp (Finset.mem_inter.mp hy).2
            simp only [miss, hyP, ↓reduceIte]
          · intro y₁ _ y₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
            exact hne (congrArg Prod.snd h2').symm
        have hdisj_X : Disjoint XP XQ := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
        have hsum_X_eq : ∑ x ∈ X, miss x = MP_P.card + MP_Q.card := by
          rw [hX_part, Finset.sum_union hdisj_X, ← hMP_P_card, ← hMP_Q_card]
        rw [hsum_X_eq]
        have hu := Finset.card_union_add_card_inter MP_P MP_Q
        have hU_le : (MP_P ∪ MP_Q).card ≤ MissPairs.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hI_sub : MP_P ∩ MP_Q ⊆ XP ×ˢ XQ := by
          intro p hp; rw [Finset.mem_inter] at hp
          exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp.1).2, (Finset.mem_filter.mp hp.2).2⟩
        have hI_le : (MP_P ∩ MP_Q).card ≤ X.card * X.card := by
          calc
            (MP_P ∩ MP_Q).card ≤ (XP ×ˢ XQ).card := Finset.card_le_card hI_sub
            _ = XP.card * XQ.card := Finset.card_product _ _
            _ ≤ X.card * X.card := Nat.mul_le_mul (Finset.card_le_card Finset.inter_subset_left)
                (Finset.card_le_card Finset.inter_subset_left)
        omega
      have hex_x : ∃ x ∈ X, miss x ≤ din x + X.card := by
        by_contra hnone; push Not at hnone
        have hsum_gt : ∑ x ∈ X, (din x + X.card) < ∑ x ∈ X, miss x := by
          have hXne : X.Nonempty := by
            by_contra hXe
            rw [Finset.not_nonempty_iff_eq_empty] at hXe
            rw [hXe, Finset.sum_empty] at hI_le_sum_din
            omega
          exact Finset.sum_lt_sum_of_nonempty hXne hnone
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_gt
        omega
      obtain ⟨x, hxX, hx_ineq⟩ := hex_x
      by_cases hxP : x ∈ P
      · have hxmiss : (n : ℝ) / 12 ≤ ((Pᶜ.card - (G.neighborFinset x ∩ Pᶜ).card : ℕ) : ℝ) := by
          have h := (Finset.mem_filter.mp hxX).2
          simpa [miss, hxP] using h
        have hxdin : Pᶜ.card - (G.neighborFinset x ∩ Pᶜ).card ≤ (G.neighborFinset x ∩ P).card + X.card := by
          simpa [miss, din, hxP] using hx_ineq
        exact nearly_bipartite_case2_bound G P Pᶜ P_typ Q_typ M_typ X.card hα_pos hα_le1 hη hαn
          hn2000 hℓ7 hℓodd hM_typ_le hX_le hPQ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          hPtyp_deg hQtyp_deg hsizeP hsizeQ hPt_card hQt_card hPatyp hQatyp hxP (hPloc x hxP)
          hxmiss hxdin (by linarith [(abs_le.mp hPQ_bal.2).1])
      · have hxQ : x ∈ Pᶜ := Finset.mem_compl.mpr hxP
        have hxmiss : (n : ℝ) / 12 ≤ ((P.card - (G.neighborFinset x ∩ P).card : ℕ) : ℝ) := by
          have h := (Finset.mem_filter.mp hxX).2
          simpa [miss, hxP] using h
        have hxdin : P.card - (G.neighborFinset x ∩ P).card ≤ (G.neighborFinset x ∩ Pᶜ).card + X.card := by
          simpa [miss, din, hxP] using hx_ineq
        exact nearly_bipartite_case2_bound G Pᶜ P Q_typ P_typ M_typ X.card hα_pos hα_le1 hη hαn
          hn2000 hℓ7 hℓodd hM_typ_le hX_le hPQ.symm (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          hQtyp_deg hPtyp_deg hsizeQ hsizeP hQt_card hPt_card hQatyp hPatyp hxQ (hQloc x hxQ)
          hxmiss hxdin (by linarith [(abs_le.mp hPQ_bal.1).1])

end NearlyBipartite

end RainbowSevenCycle
