import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleExactHelpers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edit-distance balance, iterative vertex removal, and Kőnig matching (`EXACT.md` §§2–3)

Provides the first half of the removal pipeline consumed by `RainbowSevenCycleExactRemoval`:
1. `editDist_bound_of_stability` and `part_balance_of_editDist` (`EXACT.md` §2 (1)).
2. Iterative vertex removal (`RemovalProcess`, `exists_removalProcess`, score/telescoping lemmas).
3. Kőnig matching on `F_A, F_B` (`exists_konig_matching_for_removal`) and internal-mate deficit
   bound (`internal_matching_deficit_bound`).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. `EXACT.md` §2 edit-distance and part-balance bounds (1) -/

/-- `EXACT.md` §2 first part of (1): `D(G) ≤ ((K + C₁)/c₁ + 1) n s` under `e(G) ≤ ⌊n²/4⌋ + n s`. -/
theorem editDist_bound_of_stability {c₀ c₁ C₁ K s : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hs : 1 ≤ s)
    (hstab : ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
      7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
      G.edgeFinset.card = n ^ 2 / 4 + 1 →
      (n : ℝ) ^ 2 / 8 + c₁ * (twoCliqueEditDist G : ℝ) - C₁ * (n : ℝ) ≤
        (maxCompatible G ℓ : ℝ))
    {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hℓ7 : 7 ≤ ℓ) (hℓodd : Odd ℓ) (hℓc : (ℓ : ℝ) ≤ c₀ * (n : ℝ))
    (he_gt : n ^ 2 / 4 < G.edgeFinset.card)
    (he_le : (G.edgeFinset.card : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) + (n : ℝ) * s)
    (hk : (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + K * (n : ℝ) * s) :
    (twoCliqueEditDist G : ℝ) ≤ ((K + C₁) / c₁ + 1) * (n : ℝ) * s := by
  have he1 : n ^ 2 / 4 + 1 ≤ G.edgeFinset.card := he_gt
  obtain ⟨H, hHG, hHcard⟩ := exists_spanning_subgraph_of_card_le G he1
  have hkH : (maxCompatible H ℓ : ℝ) ≤ (maxCompatible G ℓ : ℝ) :=
    Nat.cast_le.mpr (maxCompatible_mono hHG ℓ)
  have hst := hstab n ℓ H hℓ7 hℓodd hℓc hHcard
  have hCn : C₁ * (n : ℝ) ≤ C₁ * (n : ℝ) * s := by
    have : (0 : ℝ) ≤ C₁ * (n : ℝ) := by positivity
    nlinarith
  have hDH : (twoCliqueEditDist H : ℝ) ≤ (K + C₁) / c₁ * (n : ℝ) * s := by
    have h1 : c₁ * (twoCliqueEditDist H : ℝ) ≤ (K + C₁) * (n : ℝ) * s := by linarith
    have h2 : (twoCliqueEditDist H : ℝ) ≤ ((K + C₁) * (n : ℝ) * s) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by linarith)
    calc (twoCliqueEditDist H : ℝ) ≤ ((K + C₁) * (n : ℝ) * s) / c₁ := h2
      _ = (K + C₁) / c₁ * (n : ℝ) * s := by ring
  have hDG := twoCliqueEditDist_le_add_sdiff hHG
  have hDG_r : (twoCliqueEditDist G : ℝ) ≤
      (twoCliqueEditDist H : ℝ) + ((G.edgeFinset.card - H.edgeFinset.card : ℕ) : ℝ) := by
    exact_mod_cast hDG
  have hsdiff : ((G.edgeFinset.card - H.edgeFinset.card : ℕ) : ℝ) ≤ (n : ℝ) * s := by
    have hsub : H.edgeFinset.card ≤ G.edgeFinset.card := by omega
    rw [Nat.cast_sub hsub, hHcard]
    push_cast
    linarith
  linarith

/-- `EXACT.md` §2 second part of (1) (`PROOF.md` §3 larger-part bound):
if `editDistToTwoCliques G A₀ ≤ C_D n s`, then `||A₀| - n/2| ≤ (82 C_D + 2 K + 2) s`. -/
theorem part_balance_of_editDist {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {s C_D K : ℝ} (hs : 1 ≤ s) (_hCD : 1 ≤ C_D)
    (hn : 1000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 20)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hsmall : C_D * s ≤ (n : ℝ) / 1000)
    (hk : (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + K * (n : ℝ) * s) :
    |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ (82 * C_D + 2 * K + 2) * s := by
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  let P : Finset (Fin n) := if A₀ᶜ.card ≤ A₀.card then A₀ else A₀ᶜ
  have hP_ge : (n : ℝ) / 2 ≤ (P.card : ℝ) := by
    dsimp only [P]
    split_ifs with h
    · have : (n : ℝ) ≤ 2 * (A₀.card : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * A₀.card)
      linarith
    · have : (n : ℝ) ≤ 2 * (A₀ᶜ.card : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * A₀ᶜ.card)
      linarith
  have habs_eq : |(A₀.card : ℝ) - (n : ℝ) / 2| = (P.card : ℝ) - (n : ℝ) / 2 := by
    dsimp only [P]
    have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
    split_ifs with h
    · have : (n : ℝ) / 2 ≤ (A₀.card : ℝ) := by
        have : (A₀ᶜ.card : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast h
        linarith
      rw [abs_of_nonneg (by linarith)]
    · have : (A₀.card : ℝ) ≤ (n : ℝ) / 2 := by
        have : (A₀.card : ℝ) ≤ (A₀ᶜ.card : ℝ) := by exact_mod_cast (by omega : A₀.card ≤ A₀ᶜ.card)
        linarith
      rw [abs_of_nonpos (by linarith)]; linarith
  set d : ℝ := (P.card : ℝ) - (n : ℝ) / 2
  have hd_nn : 0 ≤ d := by dsimp only [d]; linarith
  rw [habs_eq]
  have hHP_le : (missingOn G P).edgeFinset.card ≤ editDistToTwoCliques G A₀ := by
    rw [editDistToTwoCliques_eq]
    have hcard_eq : ∀ S₁ S₂ : Finset (Fin n), S₁ = S₂ →
        (missingOn G S₁).edgeFinset.card = (missingOn G S₂).edgeFinset.card := fun S₁ S₂ h =>
      congrArg Finset.card (by ext e; induction e using Sym2.ind with | _ u v =>
        rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset, h])
    by_cases h : A₀ᶜ.card ≤ A₀.card
    · rw [hcard_eq P A₀ (by dsimp only [P]; simp [h])]; omega
    · rw [hcard_eq P A₀ᶜ (by dsimp only [P]; simp [h])]; omega
  let Δp : ℕ := n / 20
  let Bad : Finset (Fin n) := P.filter (fun v => Δp < missingDeg G P v)
  have hBad_mul : Bad.card * (Δp + 1) ≤ 2 * editDistToTwoCliques G A₀ := by
    calc
      Bad.card * (Δp + 1) = ∑ _v ∈ Bad, (Δp + 1) := by simp
      _ ≤ ∑ v ∈ Bad, missingDeg G P v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ P, missingDeg G P v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * (missingOn G P).edgeFinset.card := sum_missingDeg G P
      _ ≤ 2 * editDistToTwoCliques G A₀ := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hΔp_r : (n : ℝ) / 20 ≤ ((Δp + 1 : ℕ) : ℝ) := by
    have : n ≤ 20 * (Δp + 1) := by omega
    have : (n : ℝ) ≤ 20 * ((Δp + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hBad_r : (Bad.card : ℝ) * (n : ℝ) ≤ 40 * (editDistToTwoCliques G A₀ : ℝ) := by
    have hm : (Bad.card : ℝ) * ((Δp + 1 : ℕ) : ℝ) ≤ 2 * (editDistToTwoCliques G A₀ : ℝ) := by
      exact_mod_cast hBad_mul
    have h1 : (Bad.card : ℝ) * ((n : ℝ) / 20) ≤ (Bad.card : ℝ) * ((Δp + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hΔp_r (Nat.cast_nonneg _)
    linarith
  have hBad_small : (Bad.card : ℝ) ≤ (n : ℝ) / 25 := by
    have h1 : (Bad.card : ℝ) * (n : ℝ) ≤ 40 * (C_D * (n : ℝ) * s) := by linarith only [hBad_r, hD]
    have h2 : (Bad.card : ℝ) ≤ 40 * C_D * s := by nlinarith only [h1, hn_pos]
    linarith only [h2, hsmall]
  let S : Finset (Fin n) := P \ Bad
  have hBad_sub : Bad ⊆ P := Finset.filter_subset _ _
  have hS_card : S.card = P.card - Bad.card := Finset.card_sdiff_of_subset hBad_sub
  have hS_dense : ∀ z ∈ S, S.card ≤ (S.filter (G.Adj z)).card + Δp + 1 := by
    intro z hz
    have hzP : z ∈ P := (Finset.mem_sdiff.mp hz).1
    have hzNB : z ∉ Bad := (Finset.mem_sdiff.mp hz).2
    have hmP : missingDeg G P z ≤ Δp := by
      by_contra hgt; exact hzNB (Finset.mem_filter.mpr ⟨hzP, by omega⟩)
    have hmS : missingDeg G S z ≤ missingDeg G P z := missingDeg_mono G Finset.sdiff_subset z
    have hadd := missingDeg_add_deg_eq G S hz
    omega
  have hS_size : 2 * Δp + ℓ + 12 < S.card := by
    have hS_r : (n : ℝ) / 2 - (n : ℝ) / 25 ≤ (S.card : ℝ) := by
      have hle : Bad.card ≤ P.card := Finset.card_le_card hBad_sub
      rw [hS_card, Nat.cast_sub hle]; linarith
    have hΔp_le : (Δp : ℝ) ≤ (n : ℝ) / 20 := by
      have : 20 * Δp ≤ n := Nat.mul_div_le n 20
      have : 20 * (Δp : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt_r : ((2 * Δp + ℓ + 12 : ℕ) : ℝ) < (S.card : ℝ) := by
      push_cast; linarith only [hΔp_le, hℓn, hS_r, hn_r]
    exact_mod_cast hlt_r
  have hS_compat : IsCompatibleFamily G ℓ (inducedOn G S).edgeFinset :=
    compatible_of_dense_core G S Δp ℓ hℓ7 hS_dense hS_size
  have hS_le_k : (inducedOn G S).edgeFinset.card ≤ maxCompatible G ℓ :=
    card_le_maxCompatible hS_compat
  have hdiff_le : (inducedOn G P).edgeFinset.card ≤ (inducedOn G S).edgeFinset.card + Bad.card * n := by
    have hsub : (inducedOn G P).edgeFinset \ (inducedOn G S).edgeFinset ⊆
        Bad.biUnion (fun b => P.image (fun p => s(b, p))) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      induction e using Sym2.ind with
      | _ u v =>
          rw [mem_inducedOn_edgeFinset, mem_inducedOn_edgeFinset] at he
          simp only [S, Finset.mem_sdiff] at he
          by_cases huB : u ∈ Bad
          · exact Finset.mem_biUnion.mpr ⟨u, huB, Finset.mem_image.mpr ⟨v, he.1.2.2, rfl⟩⟩
          · by_cases hvB : v ∈ Bad
            · exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_image.mpr ⟨u, he.1.2.1, Sym2.eq_swap⟩⟩
            · exact absurd ⟨he.1.1, ⟨he.1.2.1, huB⟩, ⟨he.1.2.2, hvB⟩⟩ he.2
    have hcard_u : (Bad.biUnion (fun b => P.image (fun p => s(b, p)))).card ≤ Bad.card * P.card := by
      calc
        (Bad.biUnion (fun b => P.image (fun p => s(b, p)))).card
            ≤ ∑ b ∈ Bad, (P.image (fun p => s(b, p))).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Bad, P.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Bad.card * P.card := by simp
    have hP_le_n : P.card ≤ n := by
      calc P.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hSsubP : (inducedOn G S).edgeFinset ⊆ (inducedOn G P).edgeFinset := by
      intro e he; induction e using Sym2.ind with | _ u v =>
        rw [mem_inducedOn_edgeFinset] at he ⊢
        exact ⟨he.1, (Finset.mem_sdiff.mp he.2.1).1, (Finset.mem_sdiff.mp he.2.2).1⟩
    have hsdiff_card := Finset.card_sdiff_of_subset hSsubP
    have h1 := (Finset.card_le_card hsub).trans (hcard_u.trans (Nat.mul_le_mul_left _ hP_le_n))
    have h2 : (inducedOn G S).edgeFinset.card ≤ (inducedOn G P).edgeFinset.card :=
      Finset.card_le_card hSsubP
    omega
  have hP_ch := missingOn_card_add_inducedOn G P
  have hch_real : (n : ℝ) ^ 2 / 8 + (n : ℝ) * d / 2 - (n : ℝ) / 2 ≤ (P.card.choose 2 : ℝ) := by
    have h2 : 2 * (P.card.choose 2 : ℝ) = (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have hnat : 2 * P.card.choose 2 = P.card * (P.card - 1) := by
        rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self P.card with ⟨r, hr⟩; omega
      cases hPc : P.card with
      | zero => simp
      | succ m =>
          rw [hPc] at hnat
          have : (2 * (m + 1).choose 2 : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this ⊢; linarith
    have hPeq : (P.card : ℝ) = (n : ℝ) / 2 + d := by dsimp only [d]; ring
    have hsq : 0 ≤ (d - 1 / 2) ^ 2 := sq_nonneg _
    have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [h2, hPeq, hsq, hn_r]
  have hchain : (n : ℝ) ^ 2 / 8 + (n : ℝ) * d / 2 - (n : ℝ) / 2 ≤
      (maxCompatible G ℓ : ℝ) + 41 * (editDistToTwoCliques G A₀ : ℝ) := by
    have h1 : (P.card.choose 2 : ℝ) ≤
        (inducedOn G S).edgeFinset.card + (Bad.card : ℝ) * (n : ℝ) +
          (editDistToTwoCliques G A₀ : ℝ) := by
      have hnat : P.card.choose 2 ≤
          (inducedOn G S).edgeFinset.card + Bad.card * n + editDistToTwoCliques G A₀ := by
        omega
      exact_mod_cast hnat
    have h2 : ((inducedOn G S).edgeFinset.card : ℝ) ≤ (maxCompatible G ℓ : ℝ) := by
      exact_mod_cast hS_le_k
    linarith only [hch_real, h1, h2, hBad_r]
  have hn_s : (n : ℝ) ≤ (n : ℝ) * s := by nlinarith only [hn_pos, hs]
  have hnd : (n : ℝ) * d / 2 ≤ (41 * C_D + K + 1) * (n : ℝ) * s := by
    linarith only [hchain, hk, hD, hn_s]
  nlinarith only [hnd, hn_pos]

/-! ## 2. Iterative vertex removal (`EXACT.md` §3) -/

section IterativeRemoval

variable {n : ℕ}

/-- Remaining missing internal pairs on `A₀ \ R` and `A₀ᶜ \ R`. -/
noncomputable def remH (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) : ℕ :=
  (missingOn G (A₀ \ R)).edgeFinset.card + (missingOn G (A₀ᶜ \ R)).edgeFinset.card

/-- Remaining crossing edges between `A₀ \ R` and `A₀ᶜ \ R`. -/
noncomputable def remX (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) : ℕ :=
  (crossOn G (A₀ \ R) (A₀ᶜ \ R)).edgeFinset.card

/-- Total remaining discrepancy `T = n + H + X`. -/
noncomputable def remT (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) : ℕ :=
  n + remH G A₀ R + remX G A₀ R

/-- Missing neighbors of `u` among other remaining vertices of its own part. -/
noncomputable def remOwnMiss (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) (u : Fin n) : ℕ :=
  if u ∈ A₀ then missingDeg G (A₀ \ R) u else missingDeg G (A₀ᶜ \ R) u

/-- Neighbors of `u` in the remaining opposite part. -/
noncomputable def remOppDeg (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) (u : Fin n) : ℕ :=
  if u ∈ A₀ then ((A₀ᶜ \ R).filter (G.Adj u)).card else ((A₀ \ R).filter (G.Adj u)).card

/-- Vertex removal score `max(h, b - √n)` (`EXACT.md` §3). -/
noncomputable def remScore (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) (u : Fin n) : ℝ :=
  max (remOwnMiss G A₀ R u : ℝ) ((remOppDeg G A₀ R u : ℝ) - Real.sqrt n)

lemma remScore_nonneg (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) (u : Fin n) :
    0 ≤ remScore G A₀ R u :=
  le_trans (Nat.cast_nonneg _) (le_max_left _ _)

lemma remOwnMiss_anti (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n)) {R₁ R₂ : Finset (Fin n)}
    (hR : R₁ ⊆ R₂) (u : Fin n) :
    remOwnMiss G A₀ R₂ u ≤ remOwnMiss G A₀ R₁ u := by
  unfold remOwnMiss
  split_ifs
  · exact missingDeg_mono G (Finset.sdiff_subset_sdiff subset_rfl hR) u
  · exact missingDeg_mono G (Finset.sdiff_subset_sdiff subset_rfl hR) u

lemma remOppDeg_anti (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n)) {R₁ R₂ : Finset (Fin n)}
    (hR : R₁ ⊆ R₂) (u : Fin n) :
    remOppDeg G A₀ R₂ u ≤ remOppDeg G A₀ R₁ u := by
  unfold remOppDeg
  split_ifs
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff subset_rfl hR))
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff subset_rfl hR))

lemma remScore_anti (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n)) {R₁ R₂ : Finset (Fin n)}
    (hR : R₁ ⊆ R₂) (u : Fin n) :
    remScore G A₀ R₂ u ≤ remScore G A₀ R₁ u := by
  unfold remScore
  have h1 : (remOwnMiss G A₀ R₂ u : ℝ) ≤ (remOwnMiss G A₀ R₁ u : ℝ) :=
    Nat.cast_le.mpr (remOwnMiss_anti G A₀ hR u)
  have h2 : (remOppDeg G A₀ R₂ u : ℝ) ≤ (remOppDeg G A₀ R₁ u : ℝ) :=
    Nat.cast_le.mpr (remOppDeg_anti G A₀ hR u)
  exact max_le_max h1 (by linarith)

lemma remT_empty (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n)) :
    remT G A₀ ∅ = n + editDistToTwoCliques G A₀ := by
  unfold remT remH remX
  rw [editDistToTwoCliques_eq]
  have h1 : (missingOn G (A₀ \ ∅)).edgeFinset.card = (missingOn G A₀).edgeFinset.card :=
    congrArg Finset.card (by ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]; simp)
  have h2 : (missingOn G (A₀ᶜ \ ∅)).edgeFinset.card = (missingOn G A₀ᶜ).edgeFinset.card :=
    congrArg Finset.card (by ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]; simp)
  have h3 : (crossOn G (A₀ \ ∅) (A₀ᶜ \ ∅)).edgeFinset.card = (crossOn G A₀ A₀ᶜ).edgeFinset.card :=
    congrArg Finset.card (by ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_crossOn_edgeFinset, mem_crossOn_edgeFinset]; simp)
  rw [h1, h2, h3]; omega

lemma remT_compl (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) :
    remT G A₀ᶜ R = remT G A₀ R := by
  unfold remT remH remX
  have hcross : (crossOn G (A₀ᶜ \ R) (A₀ᶜᶜ \ R)).edgeFinset =
      (crossOn G (A₀ \ R) (A₀ᶜ \ R)).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_crossOn_edgeFinset, mem_crossOn_edgeFinset, compl_compl]; tauto
  rw [hcross, compl_compl]; omega

/-- Removing a single vertex `u ∉ R` decreases `remT` by `remOwnMiss + remOppDeg`. -/
lemma remT_step_drop (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) {u : Fin n} (hu : u ∉ R) :
    remT G A₀ R = remT G A₀ (insert u R) + remOwnMiss G A₀ R u + remOppDeg G A₀ R u := by
  have hmiss_erase : ∀ (S : Finset (Fin n)) (x : Fin n), x ∈ S →
      (missingOn G S).edgeFinset.card =
        (missingOn G (S.erase x)).edgeFinset.card + missingDeg G S x := by
    intro S x hx
    let mkx : Fin n → Sym2 (Fin n) := fun w => s(x, w)
    have hmkx_inj : Function.Injective mkx := fun w₁ w₂ h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hdisj : Disjoint (missingOn G (S.erase x)).edgeFinset
        (((S.erase x).filter (fun w => ¬ G.Adj x w)).image mkx) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
      rw [mem_missingOn_edgeFinset] at h1
      exact (Finset.mem_erase.mp h1.2.1).1 rfl
    have hunion : (missingOn G (S.erase x)).edgeFinset ∪
        (((S.erase x).filter (fun w => ¬ G.Adj x w)).image mkx) = (missingOn G S).edgeFinset := by
      ext e; induction e using Sym2.ind with | _ a b =>
        rw [Finset.mem_union, mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, mkx]
        constructor
        · rintro (⟨hne, ⟨_, ha⟩, ⟨_, hb⟩, hna⟩ | ⟨w, ⟨⟨hwx, hwS⟩, hna⟩, heq⟩)
          · exact ⟨hne, ha, hb, hna⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hwx.symm, hx, hwS, hna⟩
            · exact ⟨hwx, hwS, hx, fun h => hna h.symm⟩
        · rintro ⟨hne, ha, hb, hna⟩
          by_cases hax : a = x
          · subst hax; exact Or.inr ⟨b, ⟨⟨hne.symm, hb⟩, hna⟩, rfl⟩
          · by_cases hbx : b = x
            · subst hbx; exact Or.inr ⟨a, ⟨⟨hne, ha⟩, fun h => hna h.symm⟩, Sym2.eq_swap⟩
            · exact Or.inl ⟨hne, ⟨hax, ha⟩, ⟨hbx, hb⟩, hna⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hmkx_inj]
    congr 1
  have hdisj_AB : ∀ T : Finset (Fin n), Disjoint (A₀ \ T) (A₀ᶜ \ T) := fun T =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  unfold remT remH remX remOwnMiss remOppDeg
  by_cases huA : u ∈ A₀
  · simp only [huA, ↓reduceIte]
    have hA_eq : A₀ \ insert u R = (A₀ \ R).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    have hB_eq : A₀ᶜ \ insert u R = A₀ᶜ \ R := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_or]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, fun h => h1 (h ▸ huA), h3⟩⟩
    have huAR : u ∈ A₀ \ R := Finset.mem_sdiff.mpr ⟨huA, hu⟩
    have hX_drop : (crossOn G (A₀ \ R) (A₀ᶜ \ R)).edgeFinset.card =
        (crossOn G ((A₀ \ R).erase u) (A₀ᶜ \ R)).edgeFinset.card +
        ((A₀ᶜ \ R).filter (G.Adj u)).card := by
      rw [← sum_crossDeg_left G (hdisj_AB R),
        ← sum_crossDeg_left G ((hdisj_AB R).mono_left (Finset.erase_subset u _)),
        Finset.sum_erase_add _ _ huAR]
    rw [hA_eq, hB_eq, hmiss_erase (A₀ \ R) u huAR, hX_drop]
    omega
  · simp only [huA, ↓reduceIte]
    have hA_eq : A₀ \ insert u R = A₀ \ R := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, fun h => huA (h ▸ h1), h3⟩⟩
    have hB_eq : A₀ᶜ \ insert u R = (A₀ᶜ \ R).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    have huBR : u ∈ A₀ᶜ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huA, hu⟩
    have hX_drop : (crossOn G (A₀ \ R) (A₀ᶜ \ R)).edgeFinset.card =
        (crossOn G (A₀ \ R) ((A₀ᶜ \ R).erase u)).edgeFinset.card +
        ((A₀ \ R).filter (G.Adj u)).card := by
      rw [← sum_crossDeg_right G (hdisj_AB R),
        ← sum_crossDeg_right G ((hdisj_AB R).mono_right (Finset.erase_subset u _)),
        Finset.sum_erase_add _ _ huBR]
    rw [hA_eq, hB_eq, hmiss_erase (A₀ᶜ \ R) u huBR, hX_drop]
    omega

lemma remT_step_drop_real (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) {u : Fin n} (hu : u ∉ R) :
    remScore G A₀ R u ≤ (remT G A₀ R : ℝ) - (remT G A₀ (insert u R) : ℝ) := by
  have h := remT_step_drop G A₀ R hu
  have h_r : (remT G A₀ R : ℝ) =
      (remT G A₀ (insert u R) : ℝ) + (remOwnMiss G A₀ R u : ℝ) + (remOppDeg G A₀ R u : ℝ) := by
    exact_mod_cast h
  unfold remScore
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h1 : (0 : ℝ) ≤ (remOwnMiss G A₀ R u : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (remOppDeg G A₀ R u : ℝ) := Nat.cast_nonneg _
  exact max_le (by linarith) (by linarith)

/-- Record of the greedy vertex removal process of `EXACT.md` §3 up to cap `rstar`. -/
structure RemovalProcess (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n))
    (ε s : ℝ) (rstar : ℕ) where
  r : ℕ
  hr : r ≤ rstar
  v : Fin r → Fin n
  R_at : Fin (r + 1) → Finset (Fin n)
  hR0 : R_at 0 = ∅
  hv_not_mem : ∀ k : Fin r, v k ∉ R_at k.castSucc
  hR_succ : ∀ k : Fin r, R_at k.succ = insert (v k) (R_at k.castSucc)
  hmax : ∀ k : Fin r, ∀ u ∉ R_at k.castSucc,
    remScore G A₀ (R_at k.castSucc) u ≤ remScore G A₀ (R_at k.castSucc) (v k)
  hgt : ∀ k : Fin r,
    ε * (remT G A₀ (R_at k.castSucc) : ℝ) < s * remScore G A₀ (R_at k.castSucc) (v k)
  hstop : r = rstar ∨ ∀ u ∉ R_at (Fin.last r),
    s * remScore G A₀ (R_at (Fin.last r)) u ≤ ε * (remT G A₀ (R_at (Fin.last r)) : ℝ)

lemma RemovalProcess.card_R_at {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (k : Fin (P.r + 1)) :
    (P.R_at k).card = k.val := by
  induction k using Fin.induction with
  | zero => simp [P.hR0]
  | succ j ih =>
      rw [P.hR_succ j, Finset.card_insert_of_notMem (P.hv_not_mem j), ih]
      simp

lemma RemovalProcess.R_at_mono {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar)
    {i j : Fin (P.r + 1)} (hij : i ≤ j) :
    P.R_at i ⊆ P.R_at j := by
  induction j using Fin.induction with
  | zero =>
      have : i = 0 := Fin.ext (by have := Fin.le_iff_val_le_val.mp hij; simp at this; omega)
      subst this; exact subset_rfl
  | succ m ih =>
      by_cases heq : i = m.succ
      · subst heq; exact subset_rfl
      · have hle : i ≤ m.castSucc := by
          rw [Fin.le_iff_val_le_val] at hij ⊢
          have hne : i.val ≠ m.val + 1 := fun h => heq (Fin.ext h)
          simp at hij ⊢; omega
        exact (ih hle).trans (by rw [P.hR_succ m]; exact Finset.subset_insert _ _)

lemma RemovalProcess.v_injective {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) :
    Function.Injective P.v := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val]; exact Nat.succ_le_of_lt hlt
    have hmem : P.v i ∈ P.R_at j.castSucc :=
      P.R_at_mono hle (by rw [P.hR_succ i]; exact Finset.mem_insert_self _ _)
    exact P.hv_not_mem j (hij ▸ hmem)
  · have hle : j.succ ≤ i.castSucc := by
      rw [Fin.le_iff_val_le_val]; exact Nat.succ_le_of_lt hgt
    have hmem : P.v j ∈ P.R_at i.castSucc :=
      P.R_at_mono hle (by rw [P.hR_succ j]; exact Finset.mem_insert_self _ _)
    exact P.hv_not_mem i (hij.symm ▸ hmem)

lemma RemovalProcess.R_at_eq_image {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) :
    P.R_at (Fin.last P.r) = Finset.univ.image P.v := by
  have hsub : ∀ k : Fin (P.r + 1),
      P.R_at k = (Finset.univ.filter (fun j : Fin P.r => j.val < k.val)).image P.v := by
    intro k
    induction k using Fin.induction with
    | zero => simp [P.hR0]
    | succ m ih =>
        rw [P.hR_succ m, ih]
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨m, by omega, rfl⟩
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          by_cases hjm : j.val = m.val
          · left; exact congrArg P.v (Fin.ext hjm)
          · right; exact ⟨j, by omega, rfl⟩
  rw [hsub (Fin.last P.r)]
  congr 1; ext j; simp

/-- Existence of the greedy removal process for any cap `rstar < n` and `s > 0`. -/
theorem exists_removalProcess (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n))
    {ε s : ℝ} (hs : 0 < s) (rstar : ℕ) (hcap : rstar < n) :
    Nonempty (RemovalProcess G A₀ ε s rstar) := by
  induction rstar with
  | zero =>
      exact ⟨{
        r := 0
        hr := le_rfl
        v := Fin.elim0
        R_at := fun _ => ∅
        hR0 := rfl
        hv_not_mem := fun k => Fin.elim0 k
        hR_succ := fun k => Fin.elim0 k
        hmax := fun k => Fin.elim0 k
        hgt := fun k => Fin.elim0 k
        hstop := Or.inl rfl
      }⟩
  | succ m ih =>
      obtain ⟨P⟩ := ih (by omega)
      by_cases hrm : P.r < m
      · rcases P.hstop with hEq | hstopped
        · omega
        · exact ⟨{ P with hr := by omega, hstop := Or.inr hstopped }⟩
      · have hreq : P.r = m := by have := P.hr; omega
        by_cases hdone : ∀ u ∉ P.R_at (Fin.last P.r),
            s * remScore G A₀ (P.R_at (Fin.last P.r)) u ≤
              ε * (remT G A₀ (P.R_at (Fin.last P.r)) : ℝ)
        · exact ⟨{ P with hr := by omega, hstop := Or.inr hdone }⟩
        · push Not at hdone
          obtain ⟨u₀, hu₀_not, hu₀_gt⟩ := hdone
          let Rem := (Finset.univ : Finset (Fin n)) \ P.R_at (Fin.last P.r)
          have hRem_ne : Rem.Nonempty := ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_not⟩⟩
          obtain ⟨w, hwRem, hwMax⟩ := Finset.exists_max_image Rem
            (remScore G A₀ (P.R_at (Fin.last P.r))) hRem_ne
          have hw_not : w ∉ P.R_at (Fin.last P.r) := (Finset.mem_sdiff.mp hwRem).2
          have hw_gt : ε * (remT G A₀ (P.R_at (Fin.last P.r)) : ℝ) <
              s * remScore G A₀ (P.R_at (Fin.last P.r)) w := by
            have hle := hwMax u₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀_not⟩)
            nlinarith
          let v' : Fin (P.r + 1) → Fin n := Fin.snoc P.v w
          let R' : Fin (P.r + 2) → Finset (Fin n) :=
            Fin.snoc P.R_at (insert w (P.R_at (Fin.last P.r)))
          refine ⟨{
            r := P.r + 1
            hr := by omega
            v := v'
            R_at := R'
            hR0 := by
              have : (0 : Fin (P.r + 2)) = (0 : Fin (P.r + 1)).castSucc := rfl
              rw [this]; simp [R', P.hR0]
            hv_not_mem := fun k => by
              refine Fin.lastCases ?_ (fun j => ?_) k
              · simp [v', R', hw_not]
              · simp [v', R', P.hv_not_mem j]
            hR_succ := fun k => by
              refine Fin.lastCases ?_ (fun j => ?_) k
              · simp [v', R']
              · have h1 : j.castSucc.succ = j.succ.castSucc := rfl
                rw [h1]; simp only [v', R', Fin.snoc_castSucc]; exact P.hR_succ j
            hmax := fun k => by
              refine Fin.lastCases (fun u hu => ?_) (fun j u hu => ?_) k
              · simp only [v', R', Fin.snoc_last, Fin.snoc_castSucc] at hu ⊢
                exact hwMax u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
              · simp only [v', R', Fin.snoc_castSucc] at hu ⊢
                exact P.hmax j u hu
            hgt := fun k => by
              refine Fin.lastCases ?_ (fun j => ?_) k
              · simp only [v', R', Fin.snoc_last, Fin.snoc_castSucc]
                exact hw_gt
              · simp only [v', R', Fin.snoc_castSucc]
                exact P.hgt j
            hstop := Or.inl (by omega)
          }⟩

/-- Score at step `k` of a removal process. -/
noncomputable def RemovalProcess.t {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (k : Fin P.r) : ℝ :=
  remScore G A₀ (P.R_at k.castSucc) (P.v k)

lemma RemovalProcess.t_anti {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar)
    {i j : Fin P.r} (hij : i ≤ j) : P.t j ≤ P.t i := by
  have hsub : P.R_at i.castSucc ⊆ P.R_at j.castSucc :=
    P.R_at_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hnot : P.v j ∉ P.R_at i.castSucc := fun h => P.hv_not_mem j (hsub h)
  exact (remScore_anti G A₀ hsub (P.v j)).trans (P.hmax i (P.v j) hnot)

/-- Telescoping bound along any range `[a, b)` of removal steps. -/
lemma RemovalProcess.telescope_le {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.r) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.r => a ≤ k.val ∧ k.val < b), P.t k ≤
      (remT G A₀ (P.R_at ⟨a, by omega⟩) : ℝ) - (remT G A₀ (P.R_at ⟨b, by omega⟩) : ℝ) := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | succ m ih =>
      by_cases ham : a ≤ m
      · have ih' := ih ham (by omega)
        let jm : Fin P.r := ⟨m, by omega⟩
        have hstep : P.t jm ≤
            (remT G A₀ (P.R_at jm.castSucc) : ℝ) - (remT G A₀ (P.R_at jm.succ) : ℝ) := by
          rw [P.hR_succ jm]; exact remT_step_drop_real G A₀ _ (P.hv_not_mem jm)
        have hfilt : Finset.univ.filter (fun k : Fin P.r => a ≤ k.val ∧ k.val < m + 1) =
            insert jm (Finset.univ.filter (fun k : Fin P.r => a ≤ k.val ∧ k.val < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jm]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hkm : k.val = m
            · exact Or.inl (Fin.ext hkm)
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨ham, Nat.lt_succ_self m⟩
            · exact ⟨h1, by omega⟩
        have hnot : jm ∉ Finset.univ.filter (fun k : Fin P.r => a ≤ k.val ∧ k.val < m) := by
          simp [jm]
        rw [hfilt, Finset.sum_insert hnot]
        have hcast1 : jm.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        have hcast2 : jm.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
        rw [hcast1, hcast2] at hstep
        linarith
      · have haeq : a = m + 1 := by omega
        subst haeq
        have hemp : Finset.univ.filter (fun k : Fin P.r => m + 1 ≤ k.val ∧ k.val < m + 1) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hemp, Finset.sum_empty, sub_self]

lemma RemovalProcess.remT_anti {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar)
    {i j : Fin (P.r + 1)} (hij : i ≤ j) :
    remT G A₀ (P.R_at j) ≤ remT G A₀ (P.R_at i) := by
  have h := P.telescope_le (a := i.val) (b := j.val) hij (by omega)
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin P.r => i.val ≤ k.val ∧ k.val < j.val), P.t k :=
    Finset.sum_nonneg fun k _ => remScore_nonneg _ _ _ _
  have hi : (⟨i.val, by omega⟩ : Fin (P.r + 1)) = i := Fin.ext rfl
  have hj : (⟨j.val, by omega⟩ : Fin (P.r + 1)) = j := Fin.ext rfl
  rw [hi, hj] at h
  have hle_r : (remT G A₀ (P.R_at j) : ℝ) ≤ (remT G A₀ (P.R_at i) : ℝ) := by linarith
  exact_mod_cast hle_r

/-- Maximum remaining score `Δ` after the removal process finishes (when `rstar < n`). -/
noncomputable def RemovalProcess.Delta {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n) : ℝ :=
  let Rem := (Finset.univ : Finset (Fin n)) \ P.R_at (Fin.last P.r)
  have hne : Rem.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ P.R_at (Fin.last P.r) :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, P.card_R_at] at hcard
    have := P.hr; simp at hcard; omega
  Rem.sup' hne (remScore G A₀ (P.R_at (Fin.last P.r)))

lemma RemovalProcess.le_Delta {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n)
    {u : Fin n} (hu : u ∉ P.R_at (Fin.last P.r)) :
    remScore G A₀ (P.R_at (Fin.last P.r)) u ≤ P.Delta hcap := by
  unfold RemovalProcess.Delta
  exact Finset.le_sup' (remScore G A₀ (P.R_at (Fin.last P.r)))
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)

lemma RemovalProcess.Delta_nonneg {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n) :
    0 ≤ P.Delta hcap := by
  have hne : ((Finset.univ : Finset (Fin n)) \ P.R_at (Fin.last P.r)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, Fintype.card_fin, P.card_R_at] at hcard
    have := P.hr; simp at hcard; omega
  obtain ⟨u, hu⟩ := hne
  exact (remScore_nonneg G A₀ _ u).trans (P.le_Delta hcap (Finset.mem_sdiff.mp hu).2)

lemma RemovalProcess.Delta_le_t {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n)
    (k : Fin P.r) : P.Delta hcap ≤ P.t k := by
  unfold RemovalProcess.Delta
  apply Finset.sup'_le
  intro u hu
  have hu_not : u ∉ P.R_at (Fin.last P.r) := (Finset.mem_sdiff.mp hu).2
  have hsub : P.R_at k.castSucc ⊆ P.R_at (Fin.last P.r) :=
    P.R_at_mono (Fin.le_last _)
  have hu_not_k : u ∉ P.R_at k.castSucc := fun h => hu_not (hsub h)
  exact (remScore_anti G A₀ hsub u).trans (P.hmax k u hu_not_k)

lemma RemovalProcess.r_mul_Delta_le_D {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n) :
    (P.r : ℝ) * P.Delta hcap ≤ (editDistToTwoCliques G A₀ : ℝ) := by
  have htel := P.telescope_le (a := 0) (b := P.r) (Nat.zero_le _) le_rfl
  have hfilt : Finset.univ.filter (fun k : Fin P.r => 0 ≤ k.val ∧ k.val < P.r) = Finset.univ := by
    ext k; simp
  rw [hfilt] at htel
  have hsum_ge : (P.r : ℝ) * P.Delta hcap ≤ ∑ k : Fin P.r, P.t k := by
    calc (P.r : ℝ) * P.Delta hcap = ∑ _k : Fin P.r, P.Delta hcap := by simp
      _ ≤ ∑ k : Fin P.r, P.t k := Finset.sum_le_sum fun k _ => P.Delta_le_t hcap k
  have h0 : (⟨0, by omega⟩ : Fin (P.r + 1)) = 0 := Fin.ext rfl
  have hr : (⟨P.r, by omega⟩ : Fin (P.r + 1)) = Fin.last P.r := Fin.ext rfl
  rw [h0, hr, P.hR0, remT_empty] at htel
  have hTr : (n : ℝ) ≤ (remT G A₀ (P.R_at (Fin.last P.r)) : ℝ) := by
    unfold remT; exact_mod_cast (by omega : n ≤ n + remH G A₀ _ + remX G A₀ _)
  push_cast at htel
  linarith

lemma RemovalProcess.Delta_le_of_lt_rstar {G : SimpleGraph (Fin n)} {A₀ : Finset (Fin n)}
    {ε s : ℝ} {rstar : ℕ} (P : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n)
    (hs : 0 < s) (hlt : P.r < rstar) :
    s * P.Delta hcap ≤ ε * (remT G A₀ (P.R_at (Fin.last P.r)) : ℝ) := by
  rcases P.hstop with hEq | hstopped
  · omega
  · have hle : P.Delta hcap ≤ ε * (remT G A₀ (P.R_at (Fin.last P.r)) : ℝ) / s := by
      unfold RemovalProcess.Delta
      apply Finset.sup'_le
      intro u hu
      have hu_not := (Finset.mem_sdiff.mp hu).2
      exact (le_div_iff₀' hs).mpr (hstopped u hu_not)
    exact (le_div_iff₀' hs).mp hle

/-! ## 3. Kőnig matching on `F_A, F_B` and internal-mate deficit (`EXACT.md` §3) -/

/-- Lower bound on the cardinality of one side `Fam` of the Kőnig matching (`EXACT.md` §3). -/
private lemma konig_family_card_lower_bound {G : SimpleGraph (Fin n)}
    {A₀ S₀ R : Finset (Fin n)} {s ε C_D C_d Δ : ℝ} {Δn : ℕ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCd : 1 ≤ C_d) (hε_le : ε ≤ 1 / 1000)
    (hn_r : (1000000000 : ℝ) ≤ (n : ℝ)) (hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ))
    (hεsqn : ε * Real.sqrt n ≤ (n : ℝ) / 1000)
    (hCds_le : C_d * s ≤ ε * Real.sqrt n) (hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hrΔ : (R.card : ℝ) * Δ ≤ (editDistToTwoCliques G A₀ : ℝ))
    (hΔn_le : (Δn : ℝ) ≤ Δ)
    (hS₀_lo : (n : ℝ) / 2 - C_d * s ≤ (S₀.card : ℝ))
    (hmiss_le : (missingOn G S₀).edgeFinset.card ≤ editDistToTwoCliques G A₀) :
    let Core := S₀ \ R
    let Strong := Core ∪ (R ∩ S₀).filter (fun u => Δn + 11 ≤ (Core.filter (G.Adj u)).card)
    let Fam := G.edgeFinset.filter (fun e => ∃ u ∈ Strong, ∃ a ∈ Core, e = s(u, a))
    (n : ℝ) ^ 2 / 8 - (2 * C_D + C_d + 4) * (n : ℝ) * s ≤ (Fam.card : ℝ) := by
  intro Core Strong Fam
  have hFam_sub : Fam ⊆ (inducedOn G S₀).edgeFinset := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, u, huS, a, haC, rfl⟩
    have ha₀ : a ∈ S₀ := (Finset.mem_sdiff.mp haC).1
    have hu₀ : u ∈ S₀ := by
      rcases Finset.mem_union.mp huS with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
    exact (mem_inducedOn_edgeFinset G S₀ u a).mpr ⟨SimpleGraph.mem_edgeFinset.mp heG, hu₀, ha₀⟩
  let Weak := (R ∩ S₀).filter (fun u => (Core.filter (G.Adj u)).card < Δn + 11)
  have hdiff_sub : (inducedOn G S₀).edgeFinset \ Fam ⊆
      (completeOn R).edgeFinset ∪ Weak.biUnion (fun u => (Core.filter (G.Adj u)).image (fun a => s(u, a))) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    induction e using Sym2.ind with
    | _ x y =>
        have hxy : G.Adj x y ∧ x ∈ S₀ ∧ y ∈ S₀ := (mem_inducedOn_edgeFinset G S₀ x y).mp he.1
        have heG : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy.1
        by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
        · exact Finset.mem_union_left _ ((mem_completeOn_edgeFinset R x y).mpr ⟨hxy.1.ne, hxR, hyR⟩)
        · have hyC : y ∈ Core := Finset.mem_sdiff.mpr ⟨hxy.2.2, hyR⟩
          by_cases hdeg : Δn + 11 ≤ (Core.filter (G.Adj x)).card
          · exfalso
            exact he.2 (Finset.mem_filter.mpr ⟨heG, x,
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxR, hxy.2.1⟩, hdeg⟩),
              y, hyC, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,
              Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxR, hxy.2.1⟩, by omega⟩,
              Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyC, hxy.1⟩, rfl⟩⟩)
        · have hxC : x ∈ Core := Finset.mem_sdiff.mpr ⟨hxy.2.1, hxR⟩
          by_cases hdeg : Δn + 11 ≤ (Core.filter (G.Adj y)).card
          · exfalso
            exact he.2 (Finset.mem_filter.mpr ⟨heG, y,
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hyR, hxy.2.2⟩, hdeg⟩),
              x, hxC, Sym2.eq_swap⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,
              Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hyR, hxy.2.2⟩, by omega⟩,
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxC, hxy.1.symm⟩, Sym2.eq_swap⟩⟩)
        · exfalso
          have hxC : x ∈ Core := Finset.mem_sdiff.mpr ⟨hxy.2.1, hxR⟩
          have hyC : y ∈ Core := Finset.mem_sdiff.mpr ⟨hxy.2.2, hyR⟩
          exact he.2 (Finset.mem_filter.mpr ⟨heG, x, Finset.mem_union_left _ hxC, y, hyC, rfl⟩)
  have hweak_card : (Weak.biUnion (fun u => (Core.filter (G.Adj u)).image (fun a => s(u, a)))).card ≤
      R.card * (Δn + 10) := by
    have hW_le_R : Weak.card ≤ R.card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
    calc
      (Weak.biUnion (fun u => (Core.filter (G.Adj u)).image (fun a => s(u, a)))).card
          ≤ ∑ u ∈ Weak, ((Core.filter (G.Adj u)).image (fun a => s(u, a))).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Weak, (Core.filter (G.Adj u)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _u ∈ Weak, (Δn + 10) :=
          Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
      _ = Weak.card * (Δn + 10) := by simp
      _ ≤ R.card * (Δn + 10) := Nat.mul_le_mul_right _ hW_le_R
  have hRch_le : (completeOn R).edgeFinset.card ≤ R.card * R.card := by
    rw [completeOn_card_edgeFinset, Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hdiff_card : (inducedOn G S₀).edgeFinset.card - Fam.card ≤
      R.card * R.card + R.card * (Δn + 10) := by
    rw [← Finset.card_sdiff_of_subset hFam_sub]
    exact (Finset.card_le_card hdiff_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hbal_ind := missingOn_card_add_inducedOn G S₀
  have hFam_nat : S₀.card.choose 2 ≤
      Fam.card + editDistToTwoCliques G A₀ + R.card * R.card + R.card * (Δn + 10) := by
    have hle : Fam.card ≤ (inducedOn G S₀).edgeFinset.card := Finset.card_le_card hFam_sub
    omega
  have hch_lo : (n : ℝ) ^ 2 / 8 - (C_d + 1) * (n : ℝ) * s ≤ (S₀.card.choose 2 : ℝ) := by
    have h2 : 2 * (S₀.card.choose 2 : ℝ) = (S₀.card : ℝ) * ((S₀.card : ℝ) - 1) := by
      have hnat : 2 * S₀.card.choose 2 = S₀.card * (S₀.card - 1) := by
        rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self S₀.card with ⟨r, hr⟩; omega
      cases hSc : S₀.card with
      | zero => simp
      | succ m =>
          rw [hSc] at hnat
          have : (2 * (m + 1).choose 2 : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this ⊢; linarith only [this]
    have hS₀_nn : (1 : ℝ) ≤ (n : ℝ) / 2 - C_d * s := by linarith only [hCds_le, hεsqn, hn_r]
    have hprod : ((n : ℝ) / 2 - C_d * s) * ((n : ℝ) / 2 - C_d * s - 1) ≤
        (S₀.card : ℝ) * ((S₀.card : ℝ) - 1) := by nlinarith only [hS₀_lo, hS₀_nn]
    have hsq_nn : 0 ≤ (C_d * s) ^ 2 := sq_nonneg _
    have hCds_nn : 0 ≤ C_d * s := by nlinarith only [hCd, hs]
    have hns_ge : (n : ℝ) ≤ (n : ℝ) * s := by nlinarith only [hn_r, hs]
    have hC_ns_nn : 0 ≤ C_d * (n : ℝ) * s := by nlinarith only [hCds_nn, hn_r]
    nlinarith only [h2, hprod, hsq_nn, hCds_nn, hns_ge, hC_ns_nn]
  have hR2_le : (R.card : ℝ) * (R.card : ℝ) ≤ (n : ℝ) * s := by
    have hsq : (R.card : ℝ) ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
      calc (R.card : ℝ) ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
        _ = ε ^ 2 * (Real.sqrt n ^ 2) := by ring
        _ = ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
    have hε2 : ε ^ 2 ≤ s := by nlinarith only [hε_le, hε_pos, hs]
    nlinarith only [hsq, hε2, hn_r]
  have hR10_le : 10 * (R.card : ℝ) ≤ (n : ℝ) * s := by
    have h1 : 10 * (R.card : ℝ) ≤ 10 * (ε * Real.sqrt n) := by linarith only [hr_le]
    have h2 : (n : ℝ) ≤ (n : ℝ) * s := by nlinarith only [hn_r, hs]
    linarith only [h1, hεsqn, h2]
  have hRΔ_le : (R.card : ℝ) * (Δn : ℝ) ≤ C_D * (n : ℝ) * s := by
    have : (R.card : ℝ) * (Δn : ℝ) ≤ (R.card : ℝ) * Δ :=
      mul_le_mul_of_nonneg_left hΔn_le (Nat.cast_nonneg _)
    linarith only [this, hrΔ, hD]
  have hFam_r : (S₀.card.choose 2 : ℝ) ≤
      (Fam.card : ℝ) + (editDistToTwoCliques G A₀ : ℝ) +
        (R.card : ℝ) * (R.card : ℝ) + (R.card : ℝ) * ((Δn : ℝ) + 10) := by
    exact_mod_cast hFam_nat
  have hexp : (R.card : ℝ) * ((Δn : ℝ) + 10) = (R.card : ℝ) * (Δn : ℝ) + 10 * (R.card : ℝ) := by ring
  linarith only [hch_lo, hFam_r, hexp, hD, hR2_le, hR10_le, hRΔ_le]

/-- Building `F_A, F_B` and the Kőnig matching `M` for a completed removal (`EXACT.md` §3). -/
theorem exists_konig_matching_for_removal {ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ R : Finset (Fin n)} {s ε C_D C_d K Δ : ℝ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hK : 0 < K)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_D + C_d + K + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s)
    (hk : (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + K * (n : ℝ) * s)
    (hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n)
    (hΔ_nn : 0 ≤ Δ) (hΔ_le_n : Δ ≤ (1 + 2 * C_D) * ε * (n : ℝ))
    (hrΔ : (R.card : ℝ) * Δ ≤ (editDistToTwoCliques G A₀ : ℝ))
    (hmiss_A : ∀ a ∈ A₀ \ R, (missingDeg G (A₀ \ R) a : ℝ) ≤ Δ)
    (hmiss_B : ∀ b ∈ A₀ᶜ \ R, (missingDeg G (A₀ᶜ \ R) b : ℝ) ≤ Δ) :
    let A := A₀ \ R
    let B := A₀ᶜ \ R
    let Δn := Nat.floor Δ
    let SA := A ∪ (R ∩ A₀).filter (fun u => Δn + 11 ≤ (A.filter (G.Adj u)).card)
    let SB := B ∪ (R ∩ A₀ᶜ).filter (fun u => Δn + 11 ≤ (B.filter (G.Adj u)).card)
    let FA := G.edgeFinset.filter (fun e => ∃ u ∈ SA, ∃ a ∈ A, e = s(u, a))
    let FB := G.edgeFinset.filter (fun e => ∃ u ∈ SB, ∃ b ∈ B, e = s(u, b))
    let C_unm := K + 2 * C_D + C_d + 4
    ∃ M : Finset (Sym2 (Fin n) × Sym2 (Fin n)),
      IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M ∧
      (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s ∧
      (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s := by
  intro A B Δn SA SB FA FB C_unm
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  have hsqn_ge : (30000 : ℝ) ≤ Real.sqrt n := by
    have : (30000 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hn_r]
    nlinarith only [this, hsqn_sq, hsqn_pos]
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith only [this]
  have hε_le : ε ≤ 1 / 1000 := by nlinarith only [hε_small, hCD, hCd, hK, hε_pos]
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have h1 : C_d * ε ≤ 1 / 1000 := by nlinarith only [hε_small, hCD, hCd, hK, hε_pos]
    have h2 : C_d * ε ^ 3 ≤ ε := by nlinarith only [h1, hε_le, hε_pos, sq_nonneg ε]
    rw [hs_eq]; nlinarith only [h2, hsqn_pos]
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hA₀_lo : (n : ℝ) / 2 - C_d * s ≤ (A₀.card : ℝ) := by linarith only [(abs_le.mp hbal).1]
  have hB₀_lo : (n : ℝ) / 2 - C_d * s ≤ (A₀ᶜ.card : ℝ) := by linarith only [(abs_le.mp hbal).2, hsum_r]
  have hA_lo : (n : ℝ) / 2 - 2 * ε * Real.sqrt n ≤ (A.card : ℝ) := by
    have hsub : (A₀.card : ℝ) - (R.card : ℝ) ≤ (A.card : ℝ) := by
      have : A₀.card ≤ A.card + R.card := by
        have h1 : A₀ ⊆ A ∪ R := fun x hx => by
          by_cases hxR : x ∈ R
          · exact Finset.mem_union_right _ hxR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have : (A₀.card : ℝ) ≤ (A.card : ℝ) + (R.card : ℝ) := by exact_mod_cast this
      linarith only [this]
    linarith only [hsub, hA₀_lo, hCds_le, hr_le]
  have hB_lo : (n : ℝ) / 2 - 2 * ε * Real.sqrt n ≤ (B.card : ℝ) := by
    have hsub : (A₀ᶜ.card : ℝ) - (R.card : ℝ) ≤ (B.card : ℝ) := by
      have : A₀ᶜ.card ≤ B.card + R.card := by
        have h1 : A₀ᶜ ⊆ B ∪ R := fun x hx => by
          by_cases hxR : x ∈ R
          · exact Finset.mem_union_right _ hxR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have : (A₀ᶜ.card : ℝ) ≤ (B.card : ℝ) + (R.card : ℝ) := by exact_mod_cast this
      linarith only [this]
    linarith only [hsub, hB₀_lo, hCds_le, hr_le]
  have hΔn_le : (Δn : ℝ) ≤ Δ := Nat.floor_le hΔ_nn
  have hΔ_small : Δ ≤ (n : ℝ) / 100 := by
    have h1 : (1 + 2 * C_D) * ε ≤ 1 / 100 := by
      nlinarith only [hε_small, hCD, hCd, hK, hε_pos]
    nlinarith only [hΔ_le_n, h1, hn_r]
  have hA_dense : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have hm : missingDeg G A z ≤ Δn := Nat.le_floor (hmiss_A z hz)
    have hadd := missingDeg_add_deg_eq G A hz; omega
  have hB_dense : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have hm : missingDeg G B z ≤ Δn := Nat.le_floor (hmiss_B z hz)
    have hadd := missingDeg_add_deg_eq G B hz; omega
  have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hsqn_ge]
  have hεsqn : ε * Real.sqrt n ≤ (n : ℝ) / 1000 := by nlinarith only [hε_le, hsqn_le_n, hsqn_pos, hε_pos]
  have hA_sz : 2 * Δn + ℓ + 12 < A.card := by
    have h1 : ((2 * Δn + ℓ + 12 : ℕ) : ℝ) < (A.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hA_lo, hεsqn, hn_r]
    exact_mod_cast h1
  have hB_sz : 2 * Δn + ℓ + 12 < B.card := by
    have h1 : ((2 * Δn + ℓ + 12 : ℕ) : ℝ) < (B.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hB_lo, hεsqn, hn_r]
    exact_mod_cast h1
  have hFA_compat : IsCompatibleFamily G ℓ FA := by
    refine compatible_family_of_core_and_strong G A SA Δn ℓ hℓ7 hA_dense ?_ hA_sz FA
      (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2)
    intro u hu
    rcases Finset.mem_union.mp hu with huA | huR
    · have := hA_dense u huA; omega
    · exact (Finset.mem_filter.mp huR).2
  have hFB_compat : IsCompatibleFamily G ℓ FB := by
    refine compatible_family_of_core_and_strong G B SB Δn ℓ hℓ7 hB_dense ?_ hB_sz FB
      (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2)
    intro u hu
    rcases Finset.mem_union.mp hu with huB | huR
    · have := hB_dense u huB; omega
    · exact (Finset.mem_filter.mp huR).2
  have hdisj_FAB : Disjoint FA FB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨u₁, _, a₁, ha₁, rfl⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨u₂, hu₂, b₂, hb₂, heq⟩
    have ha₁A : a₁ ∈ A₀ := (Finset.mem_sdiff.mp ha₁).1
    have hb₂B : b₂ ∉ A₀ := Finset.mem_compl.mp (Finset.mem_sdiff.mp hb₂).1
    have hu₂B : u₂ ∉ A₀ := by
      rcases Finset.mem_union.mp hu₂ with h | h
      · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1
      · exact Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact hb₂B (h ▸ ha₁A)
    · exact hu₂B (h ▸ ha₁A)
  obtain ⟨M, hM, hM_bound⟩ := exists_incompat_matching_bound G ℓ FA FB ∅
    hFA_compat hFB_compat (IsCompatibleFamily.empty G ℓ) hdisj_FAB
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
  have hFA_lo : (n : ℝ) ^ 2 / 8 - (2 * C_D + C_d + 4) * (n : ℝ) * s ≤ (FA.card : ℝ) :=
    konig_family_card_lower_bound hs hε_pos hCd hε_le hn_r hsqn_sq hεsqn hCds_le hr_le
      hD hrΔ hΔn_le hA₀_lo (by rw [editDistToTwoCliques_eq]; omega)
  have hFB_lo : (n : ℝ) ^ 2 / 8 - (2 * C_D + C_d + 4) * (n : ℝ) * s ≤ (FB.card : ℝ) :=
    konig_family_card_lower_bound hs hε_pos hCd hε_le hn_r hsqn_sq hεsqn hCds_le hr_le
      hD hrΔ hΔn_le hB₀_lo (by rw [editDistToTwoCliques_eq]; omega)
  have hM_r : (FA.card : ℝ) + (FB.card : ℝ) ≤ (maxCompatible G ℓ : ℝ) + (M.card : ℝ) := by
    simp only [Finset.card_empty, add_zero] at hM_bound
    exact_mod_cast hM_bound
  refine ⟨M, hM, ?_, ?_⟩ <;> dsimp only [C_unm] <;> linarith only [hFA_lo, hFB_lo, hM_r, hk]

/-- Deficit bound for internal-to-internal matched pairs `Mint`:
the number of pairs inside `A` (resp. `B`) not matched to an internal edge of the opposite core
is at most `(C_D + C_unm) * n * s + R.card * n`. -/
theorem internal_matching_deficit_bound {ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ R : Finset (Fin n)} {FA FB : Finset (Sym2 (Fin n))}
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))} {s C_D C_unm : ℝ}
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hEA_sub_FA : (inducedOn G (A₀ \ R)).edgeFinset ⊆ FA)
    (hEB_sub_FB : (inducedOn G (A₀ᶜ \ R)).edgeFinset ⊆ FB)
    (hFA_sub_G : FA ⊆ G.edgeFinset) (hFB_sub_G : FB ⊆ G.edgeFinset)
    (hFA_end : ∀ e ∈ FA, ∃ a ∈ A₀ \ R, ∃ u ∈ A₀, e = s(a, u) ∧ (u ∈ A₀ \ R ∨ u ∈ R ∩ A₀))
    (hFB_end : ∀ e ∈ FB, ∃ b ∈ A₀ᶜ \ R, ∃ u ∈ A₀ᶜ, e = s(b, u) ∧ (u ∈ A₀ᶜ \ R ∨ u ∈ R ∩ A₀ᶜ))
    (hM_match : IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M)
    (hFA_unm : (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    (hFB_unm : (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s) :
    let A := A₀ \ R
    let B := A₀ᶜ \ R
    let Mint := M.filter (fun p =>
      p.1 ∈ (inducedOn G A).edgeFinset ∧ p.2 ∈ (inducedOn G B).edgeFinset)
    (((completeOn A).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      (C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ)) ∧
    (((completeOn B).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      (C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ)) ∧
    (((inducedOn G A).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      C_unm * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ)) ∧
    (((inducedOn G B).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      C_unm * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ)) := by
  intro A B Mint
  have hFB_R : (FB \ (inducedOn G B).edgeFinset).card ≤ R.card * n := by
    have hsub : FB \ (inducedOn G B).edgeFinset ⊆
        R.biUnion (fun u => B.image (fun b => s(b, u))) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      obtain ⟨b, hbB, u, _, rfl, hu_cases⟩ := hFB_end e he.1
      rcases hu_cases with huB | huR
      · exfalso
        exact he.2 ((mem_inducedOn_edgeFinset G B b u).mpr
          ⟨SimpleGraph.mem_edgeFinset.mp (hFB_sub_G he.1), hbB, huB⟩)
      · exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp huR).1,
          Finset.mem_image.mpr ⟨b, hbB, rfl⟩⟩
    have hB_le : B.card ≤ n := by
      calc B.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    calc (FB \ (inducedOn G B).edgeFinset).card
        ≤ (R.biUnion (fun u => B.image (fun b => s(b, u)))).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ R, (B.image (fun b => s(b, u))).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ R, B.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = R.card * B.card := by simp
      _ ≤ R.card * n := Nat.mul_le_mul_left _ hB_le
  have hFA_R : (FA \ (inducedOn G A).edgeFinset).card ≤ R.card * n := by
    have hsub : FA \ (inducedOn G A).edgeFinset ⊆
        R.biUnion (fun u => A.image (fun a => s(a, u))) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      obtain ⟨a, haA, u, _, rfl, hu_cases⟩ := hFA_end e he.1
      rcases hu_cases with huA | huR
      · exfalso
        exact he.2 ((mem_inducedOn_edgeFinset G A a u).mpr
          ⟨SimpleGraph.mem_edgeFinset.mp (hFA_sub_G he.1), haA, huA⟩)
      · exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp huR).1,
          Finset.mem_image.mpr ⟨a, haA, rfl⟩⟩
    have hA_le : A.card ≤ n := by
      calc A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    calc (FA \ (inducedOn G A).edgeFinset).card
        ≤ (R.biUnion (fun u => A.image (fun a => s(a, u)))).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ R, (A.image (fun a => s(a, u))).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ R, A.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = R.card * A.card := by simp
      _ ≤ R.card * n := Nat.mul_le_mul_left _ hA_le
  have hEA_def : (inducedOn G A).edgeFinset.card ≤ Mint.card + (FA.card - M.card) + R.card * n := by
    let EA := (inducedOn G A).edgeFinset
    let MA := Mint.image Prod.fst
    have hMA_sub : MA ⊆ EA := by
      intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2.1
    have hMA_card : MA.card = Mint.card :=
      Finset.card_image_of_injOn (hM_match.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    let UnmA := FA \ M.image Prod.fst
    let HitRB := (M.filter (fun p => p.2 ∉ (inducedOn G B).edgeFinset)).image Prod.fst
    have hcov : EA \ MA ⊆ UnmA ∪ HitRB := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases hm : e ∈ M.image Prod.fst
      · rcases Finset.mem_image.mp hm with ⟨p, hpM, rfl⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨hpM, fun hp2 => he.2 ?_⟩
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpM, he.1, hp2⟩, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hEA_sub_FA he.1, hm⟩)
    have hUnmA_card : UnmA.card = FA.card - M.card := by
      have hsub : M.image Prod.fst ⊆ FA := by
        intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM_match.1 p hp).1
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn hM_match.2.1]
    have hHitRB_card : HitRB.card ≤ R.card * n := by
      have h1 : HitRB.card ≤ (M.filter (fun p => p.2 ∉ (inducedOn G B).edgeFinset)).card :=
        Finset.card_image_le
      have h2 : (M.filter (fun p => p.2 ∉ (inducedOn G B).edgeFinset)).card ≤
          (FB \ (inducedOn G B).edgeFinset).card := by
        rw [← Finset.card_image_of_injOn
          (hM_match.2.2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
        apply Finset.card_le_card
        intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        exact Finset.mem_sdiff.mpr ⟨(hM_match.1 p hp.1).2.1, hp.2⟩
      exact h1.trans (h2.trans hFB_R)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hMA_sub, hMA_card, hUnmA_card] at hcard
    have hle : Mint.card ≤ EA.card := hMA_card ▸ Finset.card_le_card hMA_sub
    dsimp only [EA] at hcard hle
    omega
  have hEB_def : (inducedOn G B).edgeFinset.card ≤ Mint.card + (FB.card - M.card) + R.card * n := by
    let EB := (inducedOn G B).edgeFinset
    let MB := Mint.image Prod.snd
    have hMB_sub : MB ⊆ EB := by
      intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2.2
    have hMB_card : MB.card = Mint.card :=
      Finset.card_image_of_injOn (hM_match.2.2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    let UnmB := FB \ M.image Prod.snd
    let HitRA := (M.filter (fun p => p.1 ∉ (inducedOn G A).edgeFinset)).image Prod.snd
    have hcov : EB \ MB ⊆ UnmB ∪ HitRA := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases hm : e ∈ M.image Prod.snd
      · rcases Finset.mem_image.mp hm with ⟨p, hpM, rfl⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, rfl⟩)
        refine Finset.mem_filter.mpr ⟨hpM, fun hp1 => he.2 ?_⟩
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpM, hp1, he.1⟩, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hEB_sub_FB he.1, hm⟩)
    have hUnmB_card : UnmB.card = FB.card - M.card := by
      have hsub : M.image Prod.snd ⊆ FB := by
        intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM_match.1 p hp).2.1
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn hM_match.2.2]
    have hHitRA_card : HitRA.card ≤ R.card * n := by
      have h1 : HitRA.card ≤ (M.filter (fun p => p.1 ∉ (inducedOn G A).edgeFinset)).card :=
        Finset.card_image_le
      have h2 : (M.filter (fun p => p.1 ∉ (inducedOn G A).edgeFinset)).card ≤
          (FA \ (inducedOn G A).edgeFinset).card := by
        rw [← Finset.card_image_of_injOn
          (hM_match.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
        apply Finset.card_le_card
        intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        exact Finset.mem_sdiff.mpr ⟨(hM_match.1 p hp.1).1, hp.2⟩
      exact h1.trans (h2.trans hFA_R)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hMB_sub, hMB_card, hUnmB_card] at hcard
    have hle : Mint.card ≤ EB.card := hMB_card ▸ Finset.card_le_card hMB_sub
    dsimp only [EB] at hcard hle
    omega
  have hM_le_FA : M.card ≤ FA.card := by
    rw [← Finset.card_image_of_injOn hM_match.2.1]
    exact Finset.card_le_card fun e he => by
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM_match.1 p hp).1
  have hM_le_FB : M.card ≤ FB.card := by
    rw [← Finset.card_image_of_injOn hM_match.2.2]
    exact Finset.card_le_card fun e he => by
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM_match.1 p hp).2.1
  have hEA_r : ((inducedOn G A).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      C_unm * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) := by
    have h1 : ((inducedOn G A).edgeFinset.card : ℝ) ≤
        (Mint.card : ℝ) + ((FA.card - M.card : ℕ) : ℝ) + (R.card : ℝ) * (n : ℝ) := by
      exact_mod_cast hEA_def
    rw [Nat.cast_sub hM_le_FA] at h1; linarith
  have hEB_r : ((inducedOn G B).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      C_unm * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) := by
    have h1 : ((inducedOn G B).edgeFinset.card : ℝ) ≤
        (Mint.card : ℝ) + ((FB.card - M.card : ℕ) : ℝ) + (R.card : ℝ) * (n : ℝ) := by
      exact_mod_cast hEB_def
    rw [Nat.cast_sub hM_le_FB] at h1; linarith
  have hHA_le_D : (missingOn G A).edgeFinset.card ≤ editDistToTwoCliques G A₀ := by
    rw [editDistToTwoCliques_eq]
    have hsub : (missingOn G A).edgeFinset ⊆ (missingOn G A₀).edgeFinset := by
      intro e he; induction e using Sym2.ind with | _ u v =>
        rw [mem_missingOn_edgeFinset] at he ⊢
        exact ⟨he.1, (Finset.mem_sdiff.mp he.2.1).1, (Finset.mem_sdiff.mp he.2.2.1).1, he.2.2.2⟩
    have := Finset.card_le_card hsub; omega
  have hHB_le_D : (missingOn G B).edgeFinset.card ≤ editDistToTwoCliques G A₀ := by
    rw [editDistToTwoCliques_eq]
    have hsub : (missingOn G B).edgeFinset ⊆ (missingOn G A₀ᶜ).edgeFinset := by
      intro e he; induction e using Sym2.ind with | _ u v =>
        rw [mem_missingOn_edgeFinset] at he ⊢
        exact ⟨he.1, (Finset.mem_sdiff.mp he.2.1).1, (Finset.mem_sdiff.mp he.2.2.1).1, he.2.2.2⟩
    have := Finset.card_le_card hsub; omega
  have hCA_r : ((completeOn A).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      (C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) := by
    rw [completeOn_card_edgeFinset]
    have hbal := missingOn_card_add_inducedOn G A
    have hbal_r : ((missingOn G A).edgeFinset.card : ℝ) + ((inducedOn G A).edgeFinset.card : ℝ) =
        (A.card.choose 2 : ℝ) := by exact_mod_cast hbal
    have hD_r : ((missingOn G A).edgeFinset.card : ℝ) ≤ C_D * (n : ℝ) * s :=
      (Nat.cast_le.mpr hHA_le_D).trans hD
    linarith
  have hCB_r : ((completeOn B).edgeFinset.card : ℝ) - (Mint.card : ℝ) ≤
      (C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) := by
    rw [completeOn_card_edgeFinset]
    have hbal := missingOn_card_add_inducedOn G B
    have hbal_r : ((missingOn G B).edgeFinset.card : ℝ) + ((inducedOn G B).edgeFinset.card : ℝ) =
        (B.card.choose 2 : ℝ) := by exact_mod_cast hbal
    have hD_r : ((missingOn G B).edgeFinset.card : ℝ) ≤ C_D * (n : ℝ) * s :=
      (Nat.cast_le.mpr hHB_le_D).trans hD
    linarith
  exact ⟨hCA_r, hCB_r, hEA_r, hEB_r⟩

end IterativeRemoval

end RainbowSevenCycle
