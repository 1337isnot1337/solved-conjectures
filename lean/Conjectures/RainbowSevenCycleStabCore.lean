import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleBipartite
import Conjectures.RainbowSevenCycleQualStab
import Conjectures.RainbowSevenCycleStabCorePaths
import Conjectures.RainbowSevenCycleStabPaths
import Conjectures.RainbowSevenCycleStabCharge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reassignment edit-distance upper bound and linear stability core contradiction (`PROOF.md` §§3–5)
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section ReassignmentBound

/-- Placing each `x ∈ R` into the core (`A` or `B`) where it has more neighbors produces a
partition `(A', (A')ᶜ)` with `editDistToTwoCliques G A' ≤ H + X + n ∑_{x ∈ R} Δ(a_x, b_x) + 2 r (d + r) + r²`. -/
private lemma editDist_reassignment_le {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {d : ℝ} (hd : 0 ≤ d)
    (hA_bal : |(A.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ))
    (hB_bal : |(B.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ)) :
    let R := (A ∪ B)ᶜ
    let H : ℝ := ((A.card.choose 2 - (inducedEdgeFinset G A).card : ℕ) : ℝ) +
      ((B.card.choose 2 - (inducedEdgeFinset G B).card : ℕ) : ℝ)
    let X : ℝ := ((crossEdgeFinset G A B).card : ℝ)
    let ax : Fin n → ℝ := fun x => min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    let bx : Fin n → ℝ := fun x => min (1 / 2) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    (twoCliqueEditDist G : ℝ) ≤
      H + X + (n : ℝ) * ∑ x ∈ R, chargeDelta (ax x) (bx x) +
      2 * (R.card : ℝ) * (d + (R.card : ℝ)) + (R.card : ℝ) ^ 2 := by
  intro R H X ax bx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let RA := R.filter (fun x => (B.filter (G.Adj x)).card ≤ (A.filter (G.Adj x)).card)
  let RB := R \ RA
  let A' := A ∪ RA
  have hRA_sub : RA ⊆ R := Finset.filter_subset _ _
  have hRB_sub : RB ⊆ R := Finset.sdiff_subset
  have hRA_RB : Disjoint RA RB := Finset.disjoint_sdiff
  have hRA_A : Disjoint A RA :=
    (disjoint_compl_right.mono_left Finset.subset_union_left).mono_right hRA_sub
  have hRB_B : Disjoint B RB :=
    (disjoint_compl_right.mono_left Finset.subset_union_right).mono_right hRB_sub
  have hA'_compl : A'ᶜ = B ∪ RB := by
    ext x
    simp only [A', RB, R, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
      simp [hxA, hxB]
    · by_cases hxB : x ∈ B
      · have hxR : x ∉ (A ∪ B)ᶜ := fun h => Finset.mem_compl.mp h (Finset.mem_union_right A hxB)
        have hxRA : x ∉ RA := fun h => hxR (hRA_sub h)
        simp [hxA, hxB, hxRA]
      · by_cases hxRA : x ∈ RA <;> simp [hxA, hxB, hxRA]
  -- Helper: missing edges inside `S ∪ T` (`Disjoint S T`)
  have hmiss_union : ∀ (S T : Finset (Fin n)), Disjoint S T →
      ((S ∪ T).card.choose 2 - (inducedEdgeFinset G (S ∪ T)).card) ≤
        (S.card.choose 2 - (inducedEdgeFinset G S).card) +
        (∑ x ∈ T, (S.card - (S.filter (G.Adj x)).card)) + T.card.choose 2 := by
    intro S T hST
    have hch : (S ∪ T).card.choose 2 = S.card.choose 2 + S.card * T.card + T.card.choose 2 := by
      rw [Finset.card_union_of_disjoint hST]
      have h2 : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := by
        intro k; rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self k with ⟨m, hm⟩; omega
      have h2eq : 2 * (S.card + T.card).choose 2 =
          2 * (S.card.choose 2 + S.card * T.card + T.card.choose 2) := by
        rw [h2, mul_add, mul_add, h2, h2]
        cases hS : S.card with
        | zero => simp
        | succ s =>
          cases hT : T.card with
          | zero => simp
          | succ t => simp; ring
      omega
    have hind : (inducedEdgeFinset G S).card + (crossEdgeFinset G T S).card ≤
        (inducedEdgeFinset G (S ∪ T)).card := by
      have hsub : inducedEdgeFinset G S ∪ crossEdgeFinset G T S ⊆ inducedEdgeFinset G (S ∪ T) := by
        intro e he; rw [Finset.mem_union] at he
        rcases he with hS | hTS
        · exact inducedEdgeFinset_mono Finset.subset_union_left hS
        · simp only [crossEdgeFinset, Finset.mem_filter] at hTS
          rcases hTS.2 with ⟨t, ht, s, hs, rfl⟩
          simp only [inducedEdgeFinset, Finset.mem_filter]
          exact ⟨hTS.1, fun w hw => by
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_union_right S ht
            · exact Finset.mem_union_left T hs⟩
      have hd : Disjoint (inducedEdgeFinset G S) (crossEdgeFinset G T S) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [inducedEdgeFinset, crossEdgeFinset, Finset.mem_filter] at h1 h2
        rcases h2.2 with ⟨t, ht, _, _, rfl⟩
        exact Finset.disjoint_left.mp hST (h1.2 t (Sym2.mem_mk_left _ _)) ht
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card hsub
    have hsum_cr : (crossEdgeFinset G T S).card + ∑ x ∈ T, (S.card - (S.filter (G.Adj x)).card) =
        S.card * T.card := by
      rw [card_crossEdgeFinset G hST.symm, ← Finset.sum_add_distrib]
      have hpt : ∀ x ∈ T, (G.neighborFinset x ∩ S).card + (S.card - (S.filter (G.Adj x)).card) = S.card := by
        intro x _
        have heq : (G.neighborFinset x ∩ S).card = (S.filter (G.Adj x)).card := by
          congr 1; ext s; simp [SimpleGraph.mem_neighborFinset, and_comm]
        have hle : (S.filter (G.Adj x)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      rw [Finset.sum_congr rfl hpt]; simp [mul_comm]
    have hleS := card_inducedEdgeFinset_le_choose G S
    omega
  -- Cross edges between `A' = A ∪ RA` and `A'ᶜ = B ∪ RB`
  have hcross_A' : (crossEdgeFinset G A' A'ᶜ).card ≤
      (crossEdgeFinset G A B).card +
      (∑ x ∈ RA, (B.filter (G.Adj x)).card) +
      (∑ x ∈ RB, (A.filter (G.Adj x)).card) + RA.card * RB.card := by
    rw [hA'_compl]
    have hsub : crossEdgeFinset G (A ∪ RA) (B ∪ RB) ⊆
        (crossEdgeFinset G A B ∪ crossEdgeFinset G RA B) ∪
        (crossEdgeFinset G RB A ∪ crossEdgeFinset G RA RB) := by
      intro e he
      simp only [crossEdgeFinset, Finset.mem_filter] at he
      rcases he with ⟨heG, u, hu, v, hv, rfl⟩
      simp only [Finset.mem_union, crossEdgeFinset, Finset.mem_filter]
      rcases Finset.mem_union.mp hu with huA | huRA <;> rcases Finset.mem_union.mp hv with hvB | hvRB
      · exact Or.inl (Or.inl ⟨heG, u, huA, v, hvB, rfl⟩)
      · exact Or.inr (Or.inl ⟨heG, v, hvRB, u, huA, Sym2.eq_swap⟩)
      · exact Or.inl (Or.inr ⟨heG, u, huRA, v, hvB, rfl⟩)
      · exact Or.inr (Or.inr ⟨heG, u, huRA, v, hvRB, rfl⟩)
    have hcRA_B : (crossEdgeFinset G RA B).card = ∑ x ∈ RA, (B.filter (G.Adj x)).card := by
      rw [card_crossEdgeFinset G ((disjoint_compl_left.mono_right Finset.subset_union_right).mono_left hRA_sub)]
      exact Finset.sum_congr rfl fun x _ => by congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hcRB_A : (crossEdgeFinset G RB A).card = ∑ x ∈ RB, (A.filter (G.Adj x)).card := by
      rw [card_crossEdgeFinset G ((disjoint_compl_left.mono_right Finset.subset_union_left).mono_left hRB_sub)]
      exact Finset.sum_congr rfl fun x _ => by congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hcRA_RB := card_crossEdgeFinset_le G hRA_RB
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (crossEdgeFinset G A B) (crossEdgeFinset G RA B)
    have h3 := Finset.card_union_le (crossEdgeFinset G RB A) (crossEdgeFinset G RA RB)
    dsimp only [A']
    omega
  -- Combine into `editDistToTwoCliques G A'`!
  have hed_nat : twoCliqueEditDist G ≤
      (A.card.choose 2 - (inducedEdgeFinset G A).card) +
      (B.card.choose 2 - (inducedEdgeFinset G B).card) +
      (crossEdgeFinset G A B).card +
      (∑ x ∈ RA, (A.card - (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card)) +
      (∑ x ∈ RB, (B.card - (B.filter (G.Adj x)).card + (A.filter (G.Adj x)).card)) +
      (RA.card.choose 2 + RB.card.choose 2 + RA.card * RB.card) := by
    have h1 := twoCliqueEditDist_le G A'
    rw [stab_editDistToTwoCliques_eq G A'] at h1
    have hmA := hmiss_union A RA hRA_A
    change A'.card.choose 2 - (inducedEdgeFinset G A').card ≤
      (A.card.choose 2 - (inducedEdgeFinset G A).card) +
      (∑ x ∈ RA, (A.card - (A.filter (G.Adj x)).card)) + RA.card.choose 2 at hmA
    have hmB := hmiss_union B RB hRB_B
    rw [← hA'_compl] at hmB
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  have hr_sq : RA.card.choose 2 + RB.card.choose 2 + RA.card * RB.card ≤ R.card ^ 2 := by
    have hsum : RA.card + RB.card = R.card := by
      rw [← Finset.card_union_of_disjoint hRA_RB, Finset.union_sdiff_of_subset hRA_sub]
    have h1 : RA.card.choose 2 ≤ RA.card * RA.card := by
      rw [Nat.choose_two_right]; exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : RB.card.choose 2 ≤ RB.card * RB.card := by
      rw [Nat.choose_two_right]; exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    nlinarith
  -- Cast to `ℝ` and bound the `RA` and `RB` sums by `n * chargeDelta (ax x) (bx x) + 2 * (d + r)`!
  have hRA_pt : ∀ x ∈ RA,
      ((A.card - (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card : ℕ) : ℝ) ≤
        (n : ℝ) * chargeDelta (ax x) (bx x) + 2 * (d + (R.card : ℝ)) := by
    intro x hxRA
    have hba : (B.filter (G.Adj x)).card ≤ (A.filter (G.Adj x)).card := (Finset.mem_filter.mp hxRA).2
    have hbx_le_ax : bx x ≤ ax x := by
      dsimp only [ax, bx]
      apply min_le_min_left
      exact div_le_div_of_nonneg_right (by exact_mod_cast hba) (le_of_lt hn_pos)
    have hdel : chargeDelta (ax x) (bx x) = 1 / 2 - ax x + bx x := by
      unfold chargeDelta; rw [max_eq_left hbx_le_ax, min_eq_right hbx_le_ax]
    rw [hdel]
    have hleA : (A.filter (G.Adj x)).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.cast_add, Nat.cast_sub hleA]
    have hA_hi := (abs_le.mp hA_bal).2
    have hB_hi := (abs_le.mp hB_bal).2
    have hna : (n : ℝ) * ax x ≤ ((A.filter (G.Adj x)).card : ℝ) := by
      calc
        (n : ℝ) * ax x ≤ (n : ℝ) * (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
        _ = ((A.filter (G.Adj x)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    have hdegB : ((B.filter (G.Adj x)).card : ℝ) ≤ (n : ℝ) * bx x + (d + (R.card : ℝ)) := by
      dsimp only [bx]
      rcases le_total (1 / 2 : ℝ) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ)) with hle | hge
      · rw [min_eq_left hle]
        have : ((B.filter (G.Adj x)).card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        linarith
      · rw [min_eq_right hge, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
        linarith [Nat.cast_nonneg (α := ℝ) R.card]
    linarith
  have hRB_pt : ∀ x ∈ RB,
      ((B.card - (B.filter (G.Adj x)).card + (A.filter (G.Adj x)).card : ℕ) : ℝ) ≤
        (n : ℝ) * chargeDelta (ax x) (bx x) + 2 * (d + (R.card : ℝ)) := by
    intro x hxRB
    rw [Finset.mem_sdiff, Finset.mem_filter] at hxRB
    have hab : (A.filter (G.Adj x)).card < (B.filter (G.Adj x)).card := by
      by_contra hge; push Not at hge; exact hxRB.2 ⟨hxRB.1, hge⟩
    have hax_le_bx : ax x ≤ bx x := by
      dsimp only [ax, bx]
      apply min_le_min_left
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hab) (le_of_lt hn_pos)
    have hdel : chargeDelta (ax x) (bx x) = 1 / 2 - bx x + ax x := by
      unfold chargeDelta; rw [max_eq_right hax_le_bx, min_eq_left hax_le_bx]
    rw [hdel]
    have hleB : (B.filter (G.Adj x)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.cast_add, Nat.cast_sub hleB]
    have hA_hi := (abs_le.mp hA_bal).2
    have hB_hi := (abs_le.mp hB_bal).2
    have hnb : (n : ℝ) * bx x ≤ ((B.filter (G.Adj x)).card : ℝ) := by
      calc
        (n : ℝ) * bx x ≤ (n : ℝ) * (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
        _ = ((B.filter (G.Adj x)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    have hdegA : ((A.filter (G.Adj x)).card : ℝ) ≤ (n : ℝ) * ax x + (d + (R.card : ℝ)) := by
      dsimp only [ax]
      rcases le_total (1 / 2 : ℝ) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ)) with hle | hge
      · rw [min_eq_left hle]
        have : ((A.filter (G.Adj x)).card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        linarith
      · rw [min_eq_right hge, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
        linarith [Nat.cast_nonneg (α := ℝ) R.card]
    linarith
  have hed_r : (twoCliqueEditDist G : ℝ) ≤
      H + X +
      (∑ x ∈ RA, ((A.card - (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card : ℕ) : ℝ)) +
      (∑ x ∈ RB, ((B.card - (B.filter (G.Adj x)).card + (A.filter (G.Adj x)).card : ℕ) : ℝ)) +
      (R.card : ℝ) ^ 2 := by
    have hnat : twoCliqueEditDist G ≤
        (A.card.choose 2 - (inducedEdgeFinset G A).card) +
        (B.card.choose 2 - (inducedEdgeFinset G B).card) +
        (crossEdgeFinset G A B).card +
        (∑ x ∈ RA, (A.card - (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card)) +
        (∑ x ∈ RB, (B.card - (B.filter (G.Adj x)).card + (A.filter (G.Adj x)).card)) +
        R.card ^ 2 := by omega
    have hr : (twoCliqueEditDist G : ℝ) ≤
        ((A.card.choose 2 - (inducedEdgeFinset G A).card : ℕ) : ℝ) +
        ((B.card.choose 2 - (inducedEdgeFinset G B).card : ℕ) : ℝ) +
        ((crossEdgeFinset G A B).card : ℝ) +
        ((∑ x ∈ RA, (A.card - (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card) : ℕ) : ℝ) +
        ((∑ x ∈ RB, (B.card - (B.filter (G.Adj x)).card + (A.filter (G.Adj x)).card) : ℕ) : ℝ) +
        (R.card : ℝ) ^ 2 := by exact_mod_cast hnat
    simpa [H, X] using hr
  have hsum_R :
      (∑ x ∈ RA, ((A.card - (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card : ℕ) : ℝ)) +
      (∑ x ∈ RB, ((B.card - (B.filter (G.Adj x)).card + (A.filter (G.Adj x)).card : ℕ) : ℝ)) ≤
      (n : ℝ) * ∑ x ∈ R, chargeDelta (ax x) (bx x) + 2 * (R.card : ℝ) * (d + (R.card : ℝ)) := by
    have h1 := Finset.sum_le_sum hRA_pt
    have h2 := Finset.sum_le_sum hRB_pt
    have hun : ∑ x ∈ RA, ((n : ℝ) * chargeDelta (ax x) (bx x) + 2 * (d + (R.card : ℝ))) +
        ∑ x ∈ RB, ((n : ℝ) * chargeDelta (ax x) (bx x) + 2 * (d + (R.card : ℝ))) =
        ∑ x ∈ R, ((n : ℝ) * chargeDelta (ax x) (bx x) + 2 * (d + (R.card : ℝ))) := by
      rw [← Finset.sum_union hRA_RB, Finset.union_sdiff_of_subset hRA_sub]
    have hun_rhs : ∑ x ∈ R, ((n : ℝ) * chargeDelta (ax x) (bx x) + 2 * (d + (R.card : ℝ))) =
        (n : ℝ) * ∑ x ∈ R, chargeDelta (ax x) (bx x) + 2 * (R.card : ℝ) * (d + (R.card : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    linarith [h1, h2, hun, hun_rhs]
  linarith

/-- Core contradiction step (`PROOF.md` §§3–5 + `EXACT.md` §2.4):
combines edge count, omitted-edge bound, Kőnig matching, charging on `L` and `P`,
and reassignment edit-distance bound to derive a linear upper bound on `D` that contradicts
the dyadic/small-`z` hypotheses. -/
theorem linear_stab_core_contradiction {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (A₀ : Finset (Fin n)) (hA₀ : editDistToTwoCliques G A₀ = twoCliqueEditDist G)
    (hn : 400 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + 1)
    {c C τ : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 100) (hC : 200000 ≤ C)
    (hk_lt : (maxCompatible G ℓ : ℝ) < (n : ℝ) ^ 2 / 8 + c * (twoCliqueEditDist G : ℝ) - C * (n : ℝ))
    (hD_small : (twoCliqueEditDist G : ℝ) ≤ (n : ℝ) ^ 2 / 10000)
    (hτ_lo : 10 ≤ τ * (n : ℝ)) (hτ_hi : τ ≤ 1 / 100)
    (hK_bound :
      let missOwn : Fin n → ℕ := fun x =>
        if x ∈ A₀ then A₀.card - 1 - (G.neighborFinset x ∩ A₀).card
        else A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card
      let R : Finset (Fin n) := Finset.univ.filter (fun x => τ * (n : ℝ) < (missOwn x : ℝ))
      (R.card : ℝ) * τ * (n : ℝ) ≤ (4 / 2080 : ℝ) * (twoCliqueEditDist G : ℝ))
    (hd_sq : 22 * ((A₀.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (1 / 10 : ℝ) * (twoCliqueEditDist G : ℝ))
    (hr_sq :
      let missOwn : Fin n → ℕ := fun x =>
        if x ∈ A₀ then A₀.card - 1 - (G.neighborFinset x ∩ A₀).card
        else A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card
      let R : Finset (Fin n) := Finset.univ.filter (fun x => τ * (n : ℝ) < (missOwn x : ℝ))
      62 * (R.card : ℝ) ^ 2 ≤ (1 / 10 : ℝ) * (twoCliqueEditDist G : ℝ))
    (hr_small :
      let missOwn : Fin n → ℕ := fun x =>
        if x ∈ A₀ then A₀.card - 1 - (G.neighborFinset x ∩ A₀).card
        else A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card
      let R : Finset (Fin n) := Finset.univ.filter (fun x => τ * (n : ℝ) < (missOwn x : ℝ))
      (R.card : ℝ) ≤ (n : ℝ) / 20)
    (hd_small : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 20) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let D : ℝ := (twoCliqueEditDist G : ℝ)
  let d : ℝ := |(A₀.card : ℝ) - (n : ℝ) / 2|
  have hd_nn : 0 ≤ d := abs_nonneg _
  -- Step 1: Larger-part bound forces `0 < D` and `400 * n ≤ (1/10) * D`!
  have hLP := larger_part_compatible_bound G A₀ hn hℓ7 (by linarith) (by rwa [hA₀])
  rw [hA₀] at hLP
  have hD_pos : 0 < D := by
    have h1 : (C - 2) * (n : ℝ) < (42 + c) * D := by nlinarith only [hLP, hk_lt, hn_pos, hd_nn]
    nlinarith only [h1, hC, hc, hn_pos, hc0]
  have h400n : 400 * (n : ℝ) ≤ (1 / 10 : ℝ) * D := by
    have h1 : (C - 2) * (n : ℝ) < (42 + c) * D := by nlinarith only [hLP, hk_lt, hn_pos, hd_nn]
    nlinarith only [h1, hC, hc, hn_pos, hD_pos]
  -- Step 2: Define `R, A, B, Δ, S_min, FA, FB, T`!
  let missOwn : Fin n → ℕ := fun x =>
    if x ∈ A₀ then A₀.card - 1 - (G.neighborFinset x ∩ A₀).card
    else A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card
  let R : Finset (Fin n) := Finset.univ.filter (fun x => τ * (n : ℝ) < (missOwn x : ℝ))
  let A : Finset (Fin n) := A₀ \ R
  let B : Finset (Fin n) := A₀ᶜ \ R
  have hAB : Disjoint A B := disjoint_compl_right.mono Finset.sdiff_subset Finset.sdiff_subset
  have hR_eq : (A ∪ B)ᶜ = R := by
    ext x
    simp only [A, B, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxA : x ∈ A₀ <;> by_cases hxR : x ∈ R <;> simp [hxA, hxR]
  let Δ : ℕ := Nat.floor (τ * (n : ℝ))
  let S_min : ℕ := Nat.ceil (4 * τ * (n : ℝ))
  have hΔ_le : (Δ : ℝ) ≤ τ * (n : ℝ) := Nat.floor_le (by linarith)
  have hSmin_ge : 4 * τ * (n : ℝ) ≤ (S_min : ℝ) := Nat.le_ceil _
  have hSmin_le : (S_min : ℝ) ≤ 4 * τ * (n : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (a := 4 * τ * (n : ℝ)) (by linarith); linarith
  have hSmin_gap : Δ + 25 ≤ S_min := by
    have : ((Δ + 25 : ℕ) : ℝ) ≤ (S_min : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hSmin_small : 4 * S_min ≤ n := by
    have hn_r : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : ((4 * S_min : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith only [hSmin_le, hτ_hi, hn_r, hn_pos]
    exact_mod_cast this
  -- Density of `A` and `B`
  have hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1 := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    have hzR : z ∉ R := hz.2
    have hnot_lt : (missOwn z : ℝ) ≤ τ * (n : ℝ) := by
      by_contra hgt; push Not at hgt
      exact hzR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hmiss_le_Δ : missOwn z ≤ Δ := Nat.le_floor hnot_lt
    simp only [missOwn, hz.1, ↓reduceIte] at hmiss_le_Δ
    have hsub : A \ A.filter (G.Adj z) ⊆ A₀ \ (G.neighborFinset z ∩ A₀) := by
      intro w hw; rw [Finset.mem_sdiff, Finset.mem_filter] at hw
      rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨Finset.sdiff_subset hw.1, fun h => hw.2 ⟨hw.1, h.1⟩⟩
    have hle := Finset.card_le_card hsub
    have hcs1 : (A \ A.filter (G.Adj z)).card = A.card - (A.filter (G.Adj z)).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hcs2 : (A₀ \ (G.neighborFinset z ∩ A₀)).card = A₀.card - (G.neighborFinset z ∩ A₀).card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_right
    have h1 : (A.filter (G.Adj z)).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (G.neighborFinset z ∩ A₀).card ≤ A₀.card := Finset.card_le_card Finset.inter_subset_right
    have h3 : 1 ≤ A₀.card := Finset.card_pos.mpr ⟨z, hz.1⟩
    omega
  have hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1 := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    have hzR : z ∉ R := hz.2
    have hnot_lt : (missOwn z : ℝ) ≤ τ * (n : ℝ) := by
      by_contra hgt; push Not at hgt
      exact hzR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hmiss_le_Δ : missOwn z ≤ Δ := Nat.le_floor hnot_lt
    have hzA₀ : z ∉ A₀ := Finset.mem_compl.mp hz.1
    simp only [missOwn, hzA₀, ↓reduceIte] at hmiss_le_Δ
    have hsub : B \ B.filter (G.Adj z) ⊆ A₀ᶜ \ (G.neighborFinset z ∩ A₀ᶜ) := by
      intro w hw; rw [Finset.mem_sdiff, Finset.mem_filter] at hw
      rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨Finset.sdiff_subset hw.1, fun h => hw.2 ⟨hw.1, h.1⟩⟩
    have hle := Finset.card_le_card hsub
    have hcs1 : (B \ B.filter (G.Adj z)).card = B.card - (B.filter (G.Adj z)).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hcs2 : (A₀ᶜ \ (G.neighborFinset z ∩ A₀ᶜ)).card = A₀ᶜ.card - (G.neighborFinset z ∩ A₀ᶜ).card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_right
    have h1 : (B.filter (G.Adj z)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (G.neighborFinset z ∩ A₀ᶜ).card ≤ A₀ᶜ.card := Finset.card_le_card Finset.inter_subset_right
    have h3 : 1 ≤ A₀ᶜ.card := Finset.card_pos.mpr ⟨z, hz.1⟩
    omega
  -- Part-size balance of `A` and `B`
  have hA_bal : |(A.card : ℝ) - (n : ℝ) / 2| ≤ d + (R.card : ℝ) := by
    have hle : A.card ≤ A₀.card := Finset.card_le_card Finset.sdiff_subset
    have hge : A₀.card ≤ A.card + R.card := by
      have h1 : A.card + (A₀ ∩ R).card = A₀.card := Finset.card_sdiff_add_card_inter A₀ R
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₀) (s₂ := R))
      omega
    have hler : (A.card : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast hle
    have hger : (A₀.card : ℝ) ≤ (A.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hge
    rw [abs_le]
    have hd1 := abs_le.mp (le_refl d)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hB_bal : |(B.card : ℝ) - (n : ℝ) / 2| ≤ d + (R.card : ℝ) := by
    have hle : B.card ≤ A₀ᶜ.card := Finset.card_le_card Finset.sdiff_subset
    have hge : A₀ᶜ.card ≤ B.card + R.card := by
      have h1 : B.card + (A₀ᶜ ∩ R).card = A₀ᶜ.card := Finset.card_sdiff_add_card_inter A₀ᶜ R
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₀ᶜ) (s₂ := R))
      omega
    have hler : (B.card : ℝ) ≤ (A₀ᶜ.card : ℝ) := by exact_mod_cast hle
    have hger : (A₀ᶜ.card : ℝ) ≤ (B.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hge
    have hsum_A₀ : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by
      have : A₀.card + A₀ᶜ.card = n := by
        rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl,
          Finset.card_univ, Fintype.card_fin]
      exact_mod_cast this
    rw [abs_le]
    have hd1 := abs_le.mp (le_refl d)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hr_small' : (R.card : ℝ) ≤ (n : ℝ) / 20 := hr_small
  have hAsize : 2 * Δ + ℓ + 25 < A.card := by
    have hn_r : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hAlo := (abs_le.mp hA_bal).1
    have : ((2 * Δ + ℓ + 25 : ℕ) : ℝ) < (A.card : ℝ) := by
      push_cast; nlinarith only [hAlo, hΔ_le, hτ_hi, hℓn, hd_small, hr_small', hn_r, hn_pos]
    exact_mod_cast this
  have hBsize : 2 * Δ + ℓ + 25 < B.card := by
    have hn_r : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hBlo := (abs_le.mp hB_bal).1
    have : ((2 * Δ + ℓ + 25 : ℕ) : ℝ) < (B.card : ℝ) := by
      push_cast; nlinarith only [hBlo, hΔ_le, hτ_hi, hℓn, hd_small, hr_small', hn_r, hn_pos]
    exact_mod_cast this
  have hSmin_le_A : S_min + Δ + 1 ≤ A.card := by
    have hn_r : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hAlo := (abs_le.mp hA_bal).1
    have : ((S_min + Δ + 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
      push_cast; nlinarith only [hAlo, hSmin_le, hΔ_le, hτ_hi, hd_small, hr_small', hn_r, hn_pos]
    exact_mod_cast this
  have hSmin_le_B : S_min + Δ + 1 ≤ B.card := by
    have hn_r : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hBlo := (abs_le.mp hB_bal).1
    have : ((S_min + Δ + 1 : ℕ) : ℝ) ≤ (B.card : ℝ) := by
      push_cast; nlinarith only [hBlo, hSmin_le, hΔ_le, hτ_hi, hd_small, hr_small', hn_r, hn_pos]
    exact_mod_cast this
  -- Step 3: Compatibility of `FA, FB, T` + Kőnig matching `M`!
  let FA := retainedSide G A B S_min
  let FB := retainedSide G B A S_min
  let T := retainedCross G A B
  have hFA_compat := isCompatibleFamily_retainedSide G A B Δ S_min ℓ hAB hℓ7 hdenseA hSmin_gap hSmin_le_A hAsize
  have hFB_compat := isCompatibleFamily_retainedSide G B A Δ S_min ℓ hAB.symm hℓ7 hdenseB hSmin_gap hSmin_le_B hBsize
  have hT_compat := isCompatibleFamily_retainedCross G A B Δ ℓ hAB hℓ7 hdenseA hdenseB hAsize hBsize
  have hTA := compatible_retainedCross_side G A B Δ S_min ℓ hAB hℓ7 hdenseA hSmin_gap hSmin_le_A hAsize
  have hTB : ∀ t ∈ T, ∀ b ∈ FB, Compatible G ℓ t b := fun t ht b hb =>
    compatible_retainedCross_side G B A Δ S_min ℓ hAB.symm hℓ7 hdenseB hSmin_gap hSmin_le_B hBsize
      t (by dsimp only [T] at ht; rwa [retainedCross_comm]) b hb
  obtain ⟨hdisj_FA_FB, hdisj_FA_T, hdisj_FB_T, hX_le_T, hom_nat⟩ :=
    retained_disjoint_and_omitted G hAB S_min
  rw [hR_eq] at hom_nat
  obtain ⟨M, hM, hKonig⟩ := exists_incompat_matching_bound G ℓ FA FB T
    hFA_compat hFB_compat hT_compat hdisj_FA_FB hdisj_FA_T hdisj_FB_T hTA hTB
  -- Step 4: Bound `s := FA.card + FB.card + T.card - 2 * M.card` and `X`!
  let s : ℝ := (FA.card : ℝ) + (FB.card : ℝ) + (T.card : ℝ) - 2 * (M.card : ℝ)
  have hG_ge : (n : ℝ) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    rw [hedge]
    have hnat : n ^ 2 < 4 * (n ^ 2 / 4 + 1) := by omega
    have hr : ((n ^ 2 : ℕ) : ℝ) < ((4 * (n ^ 2 / 4 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢; linarith
  have hs_le : s ≤ 2 * c * D + (R.card : ℝ) ^ 2 + 2 * (R.card : ℝ) * (S_min : ℝ) + 20 * (n : ℝ) := by
    have hKr : (FA.card : ℝ) + (FB.card : ℝ) + (T.card : ℝ) ≤ (maxCompatible G ℓ : ℝ) + (M.card : ℝ) := by
      exact_mod_cast hKonig
    have homr : (G.edgeFinset.card : ℝ) ≤ (FA.card : ℝ) + (FB.card : ℝ) + (T.card : ℝ) +
        (R.card : ℝ) ^ 2 + 2 * (R.card : ℝ) * (S_min : ℝ) + 20 * (n : ℝ) := by
      exact_mod_cast hom_nat
    have hCn_nn : (0 : ℝ) ≤ C * (n : ℝ) := mul_nonneg (by linarith only [hC]) (le_of_lt hn_pos)
    dsimp only [s, D] at *; linarith
  have hT_le_s : (T.card : ℝ) ≤ s := by
    have hM_le_FA : M.card ≤ FA.card := by
      rw [← Finset.card_image_of_injOn hM.2.1]
      exact Finset.card_le_card fun e he => by
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM.1 p hp).1
    have hM_le_FB : M.card ≤ FB.card := by
      rw [← Finset.card_image_of_injOn hM.2.2]
      exact Finset.card_le_card fun e he => by
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM.1 p hp).2.1
    have h1 : (M.card : ℝ) ≤ (FA.card : ℝ) := by exact_mod_cast hM_le_FA
    have h2 : (M.card : ℝ) ≤ (FB.card : ℝ) := by exact_mod_cast hM_le_FB
    dsimp only [s]; linarith
  let X : ℝ := ((crossEdgeFinset G A B).card : ℝ)
  have hX_le : X ≤ s + 10 * (n : ℝ) := by
    have h1 : ((crossEdgeFinset G A B).card : ℝ) ≤ ((retainedCross G A B).card : ℝ) + 10 * (n : ℝ) := by
      exact_mod_cast hX_le_T
    change X ≤ (T.card : ℝ) + 10 * (n : ℝ) at h1
    linarith
  -- Step 5: Assemble edge count, full charging, and reassignment!
  let L := strongBothSet G A B S_min
  let P := R \ L
  let H : ℝ := ((A.card.choose 2 - (inducedEdgeFinset G A).card : ℕ) : ℝ) +
    ((B.card.choose 2 - (inducedEdgeFinset G B).card : ℕ) : ℝ)
  let ax : Fin n → ℝ := fun x => min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
  let bx : Fin n → ℝ := fun x => min (1 / 2) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ))
  have hedge_ct := core_edge_count_ineq G (by omega) hAB hedge hd_nn (by rwa [hR_eq]) (by rwa [hR_eq])
  dsimp only at hedge_ct
  rw [hR_eq] at hedge_ct
  change H + (n : ℝ) * ∑ x ∈ R, (1 / 2 - ax x - bx x) ≤
    X + 3 * d ^ 2 + 6 * (R.card : ℝ) ^ 2 + (R.card : ℝ) at hedge_ct
  have hcharge := full_charging_ineq G (by omega) hAB Δ S_min hℓ7 hdenseA hdenseB hSmin_gap hSmin_small
    hAsize hBsize hd_nn (by rwa [hR_eq]) (by rwa [hR_eq]) hM
  dsimp only at hcharge
  rw [hR_eq] at hcharge
  change 4 * (n : ℝ) * ∑ x ∈ L, ax x * bx x ≤
    (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) + s +
    (R.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) + 10 * (n : ℝ) at hcharge
  have hreass := editDist_reassignment_le G (by omega) hAB hd_nn (by rwa [hR_eq]) (by rwa [hR_eq])
  dsimp only at hreass
  rw [hR_eq] at hreass
  change D ≤ H + X + (n : ℝ) * ∑ x ∈ R, chargeDelta (ax x) (bx x) +
    2 * (R.card : ℝ) * (d + (R.card : ℝ)) + (R.card : ℝ) ^ 2 at hreass
  -- Split `∑ x ∈ R` into `∑ x ∈ L + ∑ y ∈ P`!
  have hL_sub_R : L ⊆ R := by rw [← hR_eq]; exact Finset.filter_subset _ _
  have hsum_R_split : ∀ f : Fin n → ℝ, ∑ x ∈ R, f x = (∑ x ∈ L, f x) + (∑ y ∈ P, f y) := fun f => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL_sub_R]
  -- Bound `H + (1/2) * n * ∑ x ∈ L, Δ(ax, bx) ≤ B_err` via `charge_quadratic_ge_half_delta`!
  have hax_bdd : ∀ x, 0 ≤ ax x ∧ ax x ≤ 1 / 2 := fun x => ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
  have hbx_bdd : ∀ x, 0 ≤ bx x ∧ bx x ≤ 1 / 2 := fun x => ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
  have hquad_L : (1 / 2 : ℝ) * ((n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x)) ≤
      (n : ℝ) * ∑ x ∈ L, (4 * ax x * bx x - ax x - bx x + 1 / 2) := by
    have h1 : ∑ x ∈ L, (1 / 2 : ℝ) * chargeDelta (ax x) (bx x) ≤
        ∑ x ∈ L, (4 * ax x * bx x - ax x - bx x + 1 / 2) :=
      Finset.sum_le_sum fun x _ =>
        charge_quadratic_ge_half_delta (hax_bdd x).1 (hax_bdd x).2 (hbx_bdd x).1 (hbx_bdd x).2
    rw [← Finset.mul_sum] at h1
    nlinarith only [h1, hn_pos]
  have hL_rew : (n : ℝ) * ∑ x ∈ L, (4 * ax x * bx x - ax x - bx x + 1 / 2) =
      4 * (n : ℝ) * ∑ x ∈ L, ax x * bx x + (n : ℝ) * ∑ x ∈ L, (1 / 2 - ax x - bx x) := by
    have hpt : ∀ x ∈ L, 4 * ax x * bx x - ax x - bx x + 1 / 2 =
        4 * (ax x * bx x) + (1 / 2 - ax x - bx x) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  let Err_edge : ℝ := 3 * d ^ 2 + 6 * (R.card : ℝ) ^ 2 + (R.card : ℝ)
  let Err_ch : ℝ := s + (R.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) + 10 * (n : ℝ)
  let B_err : ℝ := X + Err_edge + Err_ch
  have hedge_ct' : H + (n : ℝ) * ∑ x ∈ R, (1 / 2 - ax x - bx x) ≤ X + Err_edge := by
    dsimp only [Err_edge]; linarith only [hedge_ct]
  have hcharge' : 4 * (n : ℝ) * ∑ x ∈ L, ax x * bx x ≤ (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) + Err_ch := by
    dsimp only [Err_ch]; linarith only [hcharge]
  have hsp_lin : (n : ℝ) * ∑ x ∈ R, (1 / 2 - ax x - bx x) =
      (n : ℝ) * ∑ x ∈ L, (1 / 2 - ax x - bx x) + (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) := by
    rw [hsum_R_split, mul_add]
  have hH_L : H + (1 / 2 : ℝ) * ((n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x)) ≤ B_err := by
    change H + (1 / 2 : ℝ) * ((n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x)) ≤ X + Err_edge + Err_ch
    linarith only [hquad_L, hL_rew, hcharge', hedge_ct', hsp_lin]
  -- Bound `n * ∑ y ∈ P, Δ(ax y, bx y)` via `abs_half_sub_add_le_chargeDelta` and `min(a_y, b_y) ≤ S_min / n`!
  have hL_abs : -(n : ℝ) * ∑ x ∈ L, (1 / 2 - ax x - bx x) ≤ (n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x) := by
    have h1 : ∑ x ∈ L, (-(1 / 2 - ax x - bx x)) ≤ ∑ x ∈ L, chargeDelta (ax x) (bx x) :=
      Finset.sum_le_sum fun x _ =>
        le_trans (neg_le_abs _) (abs_half_sub_add_le_chargeDelta (hax_bdd x).1 (hax_bdd x).2 (hbx_bdd x).1 (hbx_bdd x).2)
    rw [Finset.sum_neg_distrib] at h1
    nlinarith only [h1, hn_pos]
  have hP_lin : (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) ≤
      X + Err_edge + (n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x) := by
    have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
    linarith only [hedge_ct', hsp_lin, hL_abs, hH_nn]
  have hP_del : (n : ℝ) * ∑ y ∈ P, chargeDelta (ax y) (bx y) ≤
      (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) + 2 * (R.card : ℝ) * (S_min : ℝ) := by
    have hpt : ∀ y ∈ P, (n : ℝ) * chargeDelta (ax y) (bx y) ≤
        (n : ℝ) * (1 / 2 - ax y - bx y) + 2 * (S_min : ℝ) := by
      intro y hyP
      have hid : chargeDelta (ax y) (bx y) = (1 / 2 - ax y - bx y) + 2 * min (ax y) (bx y) := by
        unfold chargeDelta
        rcases le_total (ax y) (bx y) with h | h
        · rw [max_eq_right h, min_eq_left h]; ring
        · rw [max_eq_left h, min_eq_right h]; ring
      rw [hid, mul_add]
      have hyR : y ∈ R := (Finset.mem_sdiff.mp hyP).1
      have hy_not_L : y ∉ L := (Finset.mem_sdiff.mp hyP).2
      have hweak : (A.filter (G.Adj y)).card < S_min ∨ (B.filter (G.Adj y)).card < S_min := by
        by_contra hnor; push Not at hnor
        exact hy_not_L (Finset.mem_filter.mpr ⟨by rwa [hR_eq], hnor.1, hnor.2⟩)
      have hmin_le : (n : ℝ) * min (ax y) (bx y) ≤ (S_min : ℝ) := by
        rcases hweak with hltA | hltB
        · calc
            (n : ℝ) * min (ax y) (bx y) ≤ (n : ℝ) * ax y :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hn_pos)
            _ ≤ (n : ℝ) * (((A.filter (G.Adj y)).card : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
            _ = ((A.filter (G.Adj y)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
            _ ≤ (S_min : ℝ) := by exact_mod_cast le_of_lt hltA
        · calc
            (n : ℝ) * min (ax y) (bx y) ≤ (n : ℝ) * bx y :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
            _ ≤ (n : ℝ) * (((B.filter (G.Adj y)).card : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
            _ = ((B.filter (G.Adj y)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
            _ ≤ (S_min : ℝ) := by exact_mod_cast le_of_lt hltB
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hPle : (P.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    nlinarith only [hsum1, hPle, Nat.cast_nonneg (α := ℝ) S_min]
  -- Step 6: Plug into `hreass` and derive `D < D`!
  have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
  have hΔL_nn : 0 ≤ (n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x) :=
    mul_nonneg (le_of_lt hn_pos) (Finset.sum_nonneg fun x _ =>
      chargeDelta_nonneg (hax_bdd x).1 (hax_bdd x).2 (hbx_bdd x).1 (hbx_bdd x).2)
  have hD_le_lin : D ≤ 6 * X + 5 * Err_edge + 4 * Err_ch +
      2 * (R.card : ℝ) * (S_min : ℝ) + 2 * (R.card : ℝ) * (d + (R.card : ℝ)) + (R.card : ℝ) ^ 2 := by
    have hsp_del : (n : ℝ) * ∑ x ∈ R, chargeDelta (ax x) (bx x) =
        (n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x) + (n : ℝ) * ∑ y ∈ P, chargeDelta (ax y) (bx y) := by
      rw [hsum_R_split, mul_add]
    change H + (1 / 2 : ℝ) * ((n : ℝ) * ∑ x ∈ L, chargeDelta (ax x) (bx x)) ≤ X + Err_edge + Err_ch at hH_L
    linarith only [hreass, hsp_del, hP_del, hP_lin, hH_L, hH_nn, hΔL_nn]
  -- Eliminate `r * d`, `r ≤ n`, `S_min ≤ 4 τ n + 1`, `X ≤ s + 10 n`, `s ≤ ...`!
  have hR_le_n : (R.card : ℝ) ≤ (n : ℝ) := by
    have : R.card ≤ n := by
      calc R.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast this
  have hR_nn : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg _
  have hrd : 2 * (R.card : ℝ) * d ≤ d ^ 2 + (R.card : ℝ) ^ 2 := by
    nlinarith only [sq_nonneg (d - (R.card : ℝ))]
  have hRS_le : (R.card : ℝ) * (S_min : ℝ) ≤ 4 * ((R.card : ℝ) * τ * (n : ℝ)) + (n : ℝ) := by
    nlinarith only [hSmin_le, hR_nn, hR_le_n]
  have hD_final : D ≤ 20 * c * D + 104 * ((R.card : ℝ) * τ * (n : ℝ)) +
      22 * d ^ 2 + 62 * (R.card : ℝ) ^ 2 + 400 * (n : ℝ) := by
    dsimp only [Err_edge, Err_ch] at hD_le_lin
    linarith only [hD_le_lin, hX_le, hs_le, hR_le_n, hrd, hRS_le, hn_pos, hR_nn]
  have hd_sq' : 22 * d ^ 2 ≤ (1 / 10 : ℝ) * D := by simpa [d, sq_abs] using hd_sq
  have h104 : 104 * ((R.card : ℝ) * τ * (n : ℝ)) ≤ (1 / 5 : ℝ) * D := by
    have hK' : (R.card : ℝ) * τ * (n : ℝ) ≤ (4 / 2080 : ℝ) * D := hK_bound
    linarith only [hK']
  have hr_sq' : 62 * (R.card : ℝ) ^ 2 ≤ (1 / 10 : ℝ) * D := hr_sq
  have h20c : 20 * c * D ≤ (1 / 5 : ℝ) * D := by nlinarith only [hc, hD_pos]
  linarith only [hD_final, h20c, h104, hd_sq', hr_sq', h400n, hD_pos]

end ReassignmentBound

end RainbowSevenCycle
