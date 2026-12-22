import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleExactHelpers
import Conjectures.RainbowSevenCycleExactSetup
import Conjectures.RainbowSevenCycleExactLabel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label-set bound, negative-contribution bound, and cap exclusion (`EXACT.md` §§3–4)

Exports:
- `UnifiedLinearStabilityProp`: stability hypothesis interface discharged by `RainbowSevenCycleStability`.
- `ExactCoreData` (and `ExactCoreData.symm`): bundled core/exceptional sets and all estimates (1)–(7).
- `exact_removal_structure`: derives `ExactCoreData` (including label-set bound (4), negative-contribution
  and `|P₀| Δ` bound (6), and 3-interval cap-exclusion (7)) from `UnifiedLinearStabilityProp`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-- Linear stability interface matching `RainbowSevenCycleStability` (`PROOF.md` / `EXACT.md` §2). -/
def UnifiedLinearStabilityProp : Prop :=
  ∃ (c₀ c C : ℝ), 0 < c₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
      7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
      G.edgeFinset.card = n ^ 2 / 4 + 1 →
      (n : ℝ) ^ 2 / 8 + c * (twoCliqueEditDist G : ℝ) - C * (n : ℝ) ≤
        (maxCompatible G ℓ : ℝ)

/-- Exact core data produced by `EXACT.md` §§2–4 and consumed symmetrically in §§5–6. -/
structure ExactCoreData {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ)
    (s ε C_D C_d C_unm : ℝ) where
  A₀ : Finset (Fin n)
  R : Finset (Fin n)
  L : Finset (Fin n)
  P : Finset (Fin n)
  P₀ : Finset (Fin n)
  Δ : ℝ
  FA : Finset (Sym2 (Fin n))
  FB : Finset (Sym2 (Fin n))
  M : Finset (Sym2 (Fin n) × Sym2 (Fin n))
  hL_sub : L ⊆ R
  hP_eq : P = R \ L
  hP₀_eq : P₀ = P.filter (fun z =>
    (if z ∈ A₀ then ((A₀ᶜ \ R).filter (G.Adj z)).card else ((A₀ \ R).filter (G.Adj z)).card) ≤ 2)
  hΔ_nn : 0 ≤ Δ
  hD_le : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s
  hmin : editDistToTwoCliques G A₀ = twoCliqueEditDist G
  hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s
  hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n
  hΔ_le_n : Δ ≤ (1 + 2 * C_D) * ε * (n : ℝ)
  hmiss_A : ∀ a ∈ A₀ \ R, (missingDeg G (A₀ \ R) a : ℝ) ≤ Δ
  hmiss_B : ∀ b ∈ A₀ᶜ \ R, (missingDeg G (A₀ᶜ \ R) b : ℝ) ≤ Δ
  hcross_A : ∀ a ∈ A₀ \ R, (((A₀ᶜ \ R).filter (G.Adj a)).card : ℝ) ≤ Δ + Real.sqrt n
  hcross_B : ∀ b ∈ A₀ᶜ \ R, (((A₀ \ R).filter (G.Adj b)).card : ℝ) ≤ Δ + Real.sqrt n
  hL_degA : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ \ R).filter (G.Adj u)).card
  hL_degB : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ᶜ \ R).filter (G.Adj u)).card
  hP_eta : ∀ z ∈ P, (etaVal G A₀ z : ℝ) ≤ Real.sqrt n + (R.card : ℝ)
  hP_cross : ∀ z ∈ P,
    ((if z ∈ A₀ then (A₀ᶜ.filter (G.Adj z)).card else (A₀.filter (G.Adj z)).card : ℕ) : ℝ) ≤
      Δ + Real.sqrt n + (R.card : ℝ)
  hP₀_eta : ∀ z ∈ P₀, (etaVal G A₀ z : ℝ) ≤ -Δ + (R.card : ℝ) + 2
  hEA_sub_FA : (inducedOn G (A₀ \ R)).edgeFinset ⊆ FA
  hEB_sub_FB : (inducedOn G (A₀ᶜ \ R)).edgeFinset ⊆ FB
  hFA_sub_G : FA ⊆ G.edgeFinset
  hFB_sub_G : FB ⊆ G.edgeFinset
  hFA_end : ∀ e ∈ FA, ∃ a ∈ A₀ \ R, ∃ u ∈ A₀, e = s(a, u) ∧ (u ∈ A₀ \ R ∨ u ∈ R ∩ A₀)
  hFB_end : ∀ e ∈ FB, ∃ b ∈ A₀ᶜ \ R, ∃ u ∈ A₀ᶜ, e = s(b, u) ∧ (u ∈ A₀ᶜ \ R ∨ u ∈ R ∩ A₀ᶜ)
  hM_match : IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M
  hFA_unm : (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s
  hFB_unm : (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s
  hlabel_bound : ∀ U ⊆ L,
    (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
      (n : ℝ) / 4 * max 0 (3 - (U.card : ℝ)) + 30 * ε ^ 2 * (n : ℝ)
  hneg_eta : ∑ z ∈ R, max (-(etaVal G A₀ z : ℝ)) 0 ≤ 4 * (remT G A₀ R : ℝ)
  hP₀_Delta : (P₀.card : ℝ) * Δ ≤ 5 * (remT G A₀ R : ℝ)
  hcap_excl : s * (Δ + Real.sqrt n) ≤ 2 * ε * (remT G A₀ R : ℝ)

/-- Symmetry of `ExactCoreData`: exchanging `A₀` and `A₀ᶜ` preserves every property. -/
noncomputable def ExactCoreData.symm {n : ℕ} {G : SimpleGraph (Fin n)} {ℓ : ℕ}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm) :
    ExactCoreData G ℓ s ε C_D C_d C_unm := by
  have hdist_eq : editDistToTwoCliques G D.A₀ᶜ = editDistToTwoCliques G D.A₀ := by
    unfold editDistToTwoCliques; congr 1; ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_symmDiff]
      rw [mem_twoCliqueGraph_edgeFinset, mem_twoCliqueGraph_edgeFinset]
      simp only [Finset.mem_compl]; tauto
  have heta_eq : ∀ z, etaVal G D.A₀ᶜ z = etaVal G D.A₀ z := by
    intro z; unfold etaVal; simp only [Finset.mem_compl, compl_compl]
    by_cases hz : z ∈ D.A₀ <;> simp [hz]
  have hbal' : |(D.A₀ᶜ.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s := by
    have hsum : D.A₀.card + D.A₀ᶜ.card = n := by
      simp [Fintype.card_fin]
    have hsum_r : (D.A₀.card : ℝ) + (D.A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum
    have : (D.A₀ᶜ.card : ℝ) - (n : ℝ) / 2 = -((D.A₀.card : ℝ) - (n : ℝ) / 2) := by linarith
    rw [this, abs_neg]; exact D.hbal
  let M' : Finset (Sym2 (Fin n) × Sym2 (Fin n)) := D.M.image Prod.swap
  have hM'_card : M'.card = D.M.card :=
    Finset.card_image_of_injective D.M Prod.swap_injective
  have hM'_match : IsBipartiteMatching D.FB D.FA (fun a b => ¬ Compatible G ℓ a b) M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hm := D.hM_match.1 q hq
      exact ⟨hm.2.1, hm.1, fun hc => hm.2.2 hc.symm⟩
    · intro p₁ h1 p₂ h2 hfst
      rcases Finset.mem_image.mp h1 with ⟨q₁, hq1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, hq2, rfl⟩
      exact congrArg Prod.swap (D.hM_match.2.2 hq1 hq2 hfst)
    · intro p₁ h1 p₂ h2 hsnd
      rcases Finset.mem_image.mp h1 with ⟨q₁, hq1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, hq2, rfl⟩
      exact congrArg Prod.swap (D.hM_match.2.1 hq1 hq2 hsnd)
  exact {
    A₀ := D.A₀ᶜ
    R := D.R
    L := D.L
    P := D.P
    P₀ := D.P₀
    Δ := D.Δ
    FA := D.FB
    FB := D.FA
    M := M'
    hL_sub := D.hL_sub
    hP_eq := D.hP_eq
    hP₀_eq := by
      rw [D.hP₀_eq]; congr 1; ext z
      simp only [Finset.mem_compl, compl_compl]
      by_cases hz : z ∈ D.A₀ <;> simp [hz]
    hΔ_nn := D.hΔ_nn
    hD_le := hdist_eq ▸ D.hD_le
    hmin := hdist_eq.trans D.hmin
    hbal := hbal'
    hr_le := D.hr_le
    hΔ_le_n := D.hΔ_le_n
    hmiss_A := D.hmiss_B
    hmiss_B := by simpa only [compl_compl] using D.hmiss_A
    hcross_A := by simpa only [compl_compl] using D.hcross_B
    hcross_B := by simpa only [compl_compl] using D.hcross_A
    hL_degA := D.hL_degB
    hL_degB := by simpa only [compl_compl] using D.hL_degA
    hP_eta := fun z hz => by rw [heta_eq]; exact D.hP_eta z hz
    hP_cross := fun z hz => by
      have h := D.hP_cross z hz
      simp only [Finset.mem_compl, compl_compl]
      by_cases hzA : z ∈ D.A₀ <;> simpa [hzA] using h
    hP₀_eta := fun z hz => by rw [heta_eq]; exact D.hP₀_eta z hz
    hEA_sub_FA := D.hEB_sub_FB
    hEB_sub_FB := fun e he => D.hEA_sub_FA (by
      induction e using Sym2.ind with | _ u v =>
        rw [mem_inducedOn_edgeFinset] at he ⊢
        simpa only [compl_compl] using he)
    hFA_sub_G := D.hFB_sub_G
    hFB_sub_G := D.hFA_sub_G
    hFA_end := D.hFB_end
    hFB_end := by simpa only [compl_compl] using D.hFA_end
    hM_match := hM'_match
    hFA_unm := by rw [hM'_card]; exact D.hFB_unm
    hFB_unm := by rw [hM'_card]; exact D.hFA_unm
    hlabel_bound := fun U hU => by simp_rw [heta_eq]; exact D.hlabel_bound U hU
    hneg_eta := by simp_rw [heta_eq, remT_compl]; exact D.hneg_eta
    hP₀_Delta := by rw [remT_compl]; exact D.hP₀_Delta
    hcap_excl := by rw [remT_compl]; exact D.hcap_excl
  }

/-- `EXACT.md` §4 three-interval cap exclusion: `RP.r < rstar`. -/
private lemma removal_cap_excluded {n ℓ rstar : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ : Finset (Fin n)} {s ε C_D C_d C_unm : ℝ}
    (RP : RemovalProcess G A₀ ε s rstar) (hcap : rstar < n)
    {L P : Finset (Fin n)} {FA FB : Finset (Sym2 (Fin n))}
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hrstar_lo : ε * Real.sqrt n / 2 ≤ (rstar : ℝ))
    (hrstar_hi : (rstar : ℝ) ≤ ε * Real.sqrt n)
    (hL_sub : L ⊆ RP.R_at (Fin.last RP.r)) (hP_eq : P = RP.R_at (Fin.last RP.r) \ L)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s)
    (hΔ_le_n : RP.Delta hcap ≤ (1 + 2 * C_D) * ε * (n : ℝ))
    (hmiss_A : ∀ a ∈ A₀ \ RP.R_at (Fin.last RP.r), (missingDeg G (A₀ \ RP.R_at (Fin.last RP.r)) a : ℝ) ≤ RP.Delta hcap)
    (hmiss_B : ∀ b ∈ A₀ᶜ \ RP.R_at (Fin.last RP.r), (missingDeg G (A₀ᶜ \ RP.R_at (Fin.last RP.r)) b : ℝ) ≤ RP.Delta hcap)
    (hL_degA : ∀ u ∈ L, Nat.floor (RP.Delta hcap) + 11 ≤ ((A₀ \ RP.R_at (Fin.last RP.r)).filter (G.Adj u)).card)
    (hL_degB : ∀ u ∈ L, Nat.floor (RP.Delta hcap) + 11 ≤ ((A₀ᶜ \ RP.R_at (Fin.last RP.r)).filter (G.Adj u)).card)
    (hP_idx : ∀ z ∈ P, ∃ k : Fin RP.r, RP.v k = z ∧
      (remOppDeg G A₀ (RP.R_at k.castSucc) z : ℝ) < RP.Delta hcap + Real.sqrt n ∧
      RP.t k = (remOwnMiss G A₀ (RP.R_at k.castSucc) z : ℝ))
    (hP_cross : ∀ z ∈ P,
      ((if z ∈ A₀ then (A₀ᶜ.filter (G.Adj z)).card else (A₀.filter (G.Adj z)).card : ℕ) : ℝ) ≤
        RP.Delta hcap + Real.sqrt n + ((RP.R_at (Fin.last RP.r)).card : ℝ))
    (hEA_sub_FA : (inducedOn G (A₀ \ RP.R_at (Fin.last RP.r))).edgeFinset ⊆ FA)
    (hEB_sub_FB : (inducedOn G (A₀ᶜ \ RP.R_at (Fin.last RP.r))).edgeFinset ⊆ FB)
    (hFA_sub_G : FA ⊆ G.edgeFinset) (hFB_sub_G : FB ⊆ G.edgeFinset)
    (hFA_end : ∀ e ∈ FA, ∃ a ∈ A₀ \ RP.R_at (Fin.last RP.r), ∃ u ∈ A₀, e = s(a, u) ∧
      (u ∈ A₀ \ RP.R_at (Fin.last RP.r) ∨ u ∈ RP.R_at (Fin.last RP.r) ∩ A₀))
    (hFB_end : ∀ e ∈ FB, ∃ b ∈ A₀ᶜ \ RP.R_at (Fin.last RP.r), ∃ u ∈ A₀ᶜ, e = s(b, u) ∧
      (u ∈ A₀ᶜ \ RP.R_at (Fin.last RP.r) ∨ u ∈ RP.R_at (Fin.last RP.r) ∩ A₀ᶜ))
    (hM_match : IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M)
    (hFA_unm : (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    (hFB_unm : (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    (hneg_eta : ∑ z ∈ RP.R_at (Fin.last RP.r), max (-(etaVal G A₀ z : ℝ)) 0 ≤
      4 * (remT G A₀ (RP.R_at (Fin.last RP.r)) : ℝ)) :
    RP.r < rstar := by
  let R := RP.R_at (Fin.last RP.r)
  let A := A₀ \ R
  let B := A₀ᶜ \ R
  let Δ := RP.Delta hcap
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  obtain ⟨hε_le, hεsqn_ge, _, _, _, _, _, hs_eq, _, hCDε⟩ :=
    scale_bounds_of_eps hs hε_pos hCD hCd hCunm hε_eq hε_small hn
  have hR_card : R.card = RP.r := by simpa using RP.card_R_at (Fin.last RP.r)
  have hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n := by
    rw [hR_card]; exact (Nat.cast_le.mpr RP.hr).trans hrstar_hi
  have hΔ_nn : 0 ≤ Δ := RP.Delta_nonneg hcap
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  by_contra hnotlt
  have hr_eq : RP.r = rstar := le_antisymm RP.hr (by omega)
  have hr_ge : 500 ≤ RP.r := by
    have : (500 : ℝ) ≤ (RP.r : ℝ) := by rw [hr_eq]; linarith
    exact_mod_cast this
  let BadIdx := Finset.univ.filter (fun k : Fin RP.r =>
    (etaVal G A₀ (RP.v k) : ℝ) < -RP.t k / 2)
  have hBad_card : (BadIdx.card : ℝ) ≤ 8 * ε ^ 2 * Real.sqrt n := by
    have hT_pos : (0 : ℝ) < (remT G A₀ R : ℝ) := by
      unfold remT; have : (n : ℝ) ≤ (n + remH G A₀ R + remX G A₀ R : ℕ) := by
        exact_mod_cast (by omega : n ≤ n + remH G A₀ R + remX G A₀ R)
      linarith
    have hpw : ∀ k ∈ BadIdx, ε / (2 * s) * (remT G A₀ R : ℝ) ≤
        max (-(etaVal G A₀ (RP.v k) : ℝ)) 0 := by
      intro k hk
      have hlt := (Finset.mem_filter.mp hk).2
      have hgt := RP.hgt k
      have hTle : (remT G A₀ R : ℝ) ≤ (remT G A₀ (RP.R_at k.castSucc) : ℝ) :=
        Nat.cast_le.mpr (RP.remT_anti (Fin.le_last _))
      have htk : ε / s * (remT G A₀ R : ℝ) ≤ RP.t k := by
        dsimp only [RemovalProcess.t]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hs])]
        nlinarith only [hgt, hTle, hε_pos]
      have h1 : ε / (2 * s) * (remT G A₀ R : ℝ) ≤ -(etaVal G A₀ (RP.v k) : ℝ) := by
        have : ε / (2 * s) * (remT G A₀ R : ℝ) = (ε / s * (remT G A₀ R : ℝ)) / 2 := by ring
        linarith only [this, htk, hlt]
      exact h1.trans (le_max_left _ _)
    have hsum_le : (BadIdx.card : ℝ) * (ε / (2 * s) * (remT G A₀ R : ℝ)) ≤
        4 * (remT G A₀ R : ℝ) := by
      calc (BadIdx.card : ℝ) * (ε / (2 * s) * (remT G A₀ R : ℝ))
          = ∑ _k ∈ BadIdx, (ε / (2 * s) * (remT G A₀ R : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ BadIdx, max (-(etaVal G A₀ (RP.v k) : ℝ)) 0 := Finset.sum_le_sum hpw
        _ = ∑ z ∈ BadIdx.image RP.v, max (-(etaVal G A₀ z : ℝ)) 0 :=
            (Finset.sum_image (f := fun z => max (-(etaVal G A₀ z : ℝ)) 0)
              (fun i _ j _ h => RP.v_injective h)).symm
        _ ≤ ∑ z ∈ R, max (-(etaVal G A₀ z : ℝ)) 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · rw [show R = Finset.univ.image RP.v from RP.R_at_eq_image]
              exact Finset.image_subset_image (Finset.subset_univ _)
            · exact fun _ _ _ => le_max_right _ _
        _ ≤ 4 * (remT G A₀ R : ℝ) := hneg_eta
    have h1 : (BadIdx.card : ℝ) * (ε / (2 * s)) ≤ 4 := by
      have hmul : (BadIdx.card : ℝ) * (ε / (2 * s)) * (remT G A₀ R : ℝ) ≤
          4 * (remT G A₀ R : ℝ) := by linarith only [hsum_le]
      exact le_of_mul_le_mul_right hmul hT_pos
    have h2 : (BadIdx.card : ℝ) ≤ 8 * s / ε := by
      rw [le_div_iff₀ hε_pos]
      have hs_pos : (0 : ℝ) < 2 * s := by linarith only [hs]
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hs_pos)
      have hcancel : (BadIdx.card : ℝ) * (ε / (2 * s)) * (2 * s) = (BadIdx.card : ℝ) * ε := by
        calc (BadIdx.card : ℝ) * (ε / (2 * s)) * (2 * s)
            = (BadIdx.card : ℝ) * (ε / (2 * s) * (2 * s)) := by ring
          _ = (BadIdx.card : ℝ) * ε := by rw [div_mul_cancel₀ _ (ne_of_gt hs_pos)]
      linarith only [hmul, hcancel]
    have h3 : 8 * s / ε = 8 * ε ^ 2 * Real.sqrt n := by rw [hs_eq]; field_simp
    linarith only [h2, h3]
  have hpick : ∀ (a b : ℕ), b ≤ RP.r → RP.r / 8 + 1 ≤ b - a →
      ∃ k : Fin RP.r, a ≤ k.val ∧ k.val < b ∧ k ∉ BadIdx := by
    intro a b hb hlen
    let I := Finset.univ.filter (fun k : Fin RP.r => a ≤ k.val ∧ k.val < b)
    have hIcard : I.card = b - a := by
      have himg : I.image Fin.val = Finset.Ico a b := by
        ext m; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨k, hk, hkm⟩ => hkm ▸ hk, fun ⟨h1, h2⟩ => ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ico]
    have hlt_card : BadIdx.card < I.card := by
      have hIr : (RP.r : ℝ) / 8 ≤ (I.card : ℝ) := by
        rw [hIcard]
        have : RP.r ≤ 8 * (b - a) := by omega
        have : (RP.r : ℝ) ≤ 8 * ((b - a : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [this]
      have hrr : ε * Real.sqrt n / 2 ≤ (RP.r : ℝ) := by rw [hr_eq]; exact hrstar_lo
      have h8ε : 8 * ε ^ 2 * Real.sqrt n < ε * Real.sqrt n / 16 := by
        have h1 : 8 * ε < 1 / 16 := by linarith only [hε_le]
        have h2 : 0 < ε * Real.sqrt n := mul_pos hε_pos hsqn_pos
        nlinarith only [h1, h2]
      have hlt_r : (BadIdx.card : ℝ) < (I.card : ℝ) := by linarith only [hBad_card, h8ε, hIr, hrr]
      exact_mod_cast hlt_r
    have hne : (I \ BadIdx).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨k, hk⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_filter] at hk
    exact ⟨k, hk.1.2.1, hk.1.2.2, hk.2⟩
  obtain ⟨k1, hk1_lo, hk1_hi, hk1_good⟩ := hpick (RP.r / 7) (2 * RP.r / 7) (by omega) (by omega)
  obtain ⟨k2, hk2_lo, hk2_hi, hk2_good⟩ := hpick (3 * RP.r / 7) (4 * RP.r / 7) (by omega) (by omega)
  obtain ⟨k3, hk3_lo, hk3_hi, hk3_good⟩ := hpick (5 * RP.r / 7) (6 * RP.r / 7) (by omega) (by omega)
  have hgood_props : ∀ k : Fin RP.r, RP.r / 7 ≤ k.val → k.val < 6 * RP.r / 7 → k ∉ BadIdx →
      RP.v k ∈ L ∧ Real.sqrt n / ε ^ 2 ≤ RP.t k ∧ RP.t k ≤ (n : ℝ) / 50 ∧
      RP.t k / 3 ≤ ((if RP.v k ∈ A₀ then (B.filter (G.Adj (RP.v k))).card
        else (A.filter (G.Adj (RP.v k))).card : ℕ) : ℝ) ∧
      (((if RP.v k ∈ A₀ then (A.filter (fun a => ¬ G.Adj (RP.v k) a)).card
        else (B.filter (fun b => ¬ G.Adj (RP.v k) b)).card : ℕ) : ℝ) ≤ RP.t k) := by
    intro k hklo hkhi hkgood
    have heta_ge : -RP.t k / 2 ≤ (etaVal G A₀ (RP.v k) : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hkgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have htk_lo : Real.sqrt n / ε ^ 2 ≤ RP.t k := by
      have hgt := RP.hgt k
      have hTn : (n : ℝ) ≤ (remT G A₀ (RP.R_at k.castSucc) : ℝ) := by
        unfold remT; exact_mod_cast (by omega : n ≤ n + remH G A₀ _ + remX G A₀ _)
      have h1 : ε * (n : ℝ) ≤ s * RP.t k := by
        dsimp only [RemovalProcess.t]; nlinarith only [hgt, hTn, hε_pos]
      have h2 : ε * (n : ℝ) / s = Real.sqrt n / ε ^ 2 := by
        calc ε * (n : ℝ) / s
            = ε * (Real.sqrt n ^ 2) / (ε ^ 3 * Real.sqrt n) := by rw [hs_eq, hsqn_sq]
          _ = Real.sqrt n / ε ^ 2 := by field_simp
      rw [← h2, div_le_iff₀ (by linarith only [hs])]; linarith only [h1]
    have htk_hi : RP.t k ≤ (n : ℝ) / 50 := by
      have htel := RP.telescope_le (a := 0) (b := k.val + 1) (Nat.zero_le _) (by omega)
      have hsum_ge : ((k.val + 1 : ℕ) : ℝ) * RP.t k ≤
          ∑ m ∈ Finset.univ.filter (fun m : Fin RP.r => 0 ≤ m.val ∧ m.val < k.val + 1), RP.t m := by
        have hcard : (Finset.univ.filter (fun m : Fin RP.r => 0 ≤ m.val ∧ m.val < k.val + 1)).card =
            k.val + 1 := by
          have himg : (Finset.univ.filter (fun m : Fin RP.r => 0 ≤ m.val ∧ m.val < k.val + 1)).image Fin.val =
              Finset.range (k.val + 1) := by
            ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range, Nat.zero_le]
            exact ⟨fun ⟨j, hj, hjm⟩ => hjm ▸ hj, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        calc ((k.val + 1 : ℕ) : ℝ) * RP.t k
            = ∑ _m ∈ Finset.univ.filter (fun m : Fin RP.r => 0 ≤ m.val ∧ m.val < k.val + 1), RP.t k := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun m hm => RP.t_anti (Fin.le_iff_val_le_val.mpr (by
              have := (Finset.mem_filter.mp hm).2.2; omega))
      have h0 : (⟨0, by omega⟩ : Fin (RP.r + 1)) = 0 := Fin.ext rfl
      rw [h0, RP.hR0, remT_empty] at htel
      have hTn : (n : ℝ) ≤ (remT G A₀ (RP.R_at ⟨k.val + 1, by omega⟩) : ℝ) := by
        unfold remT; exact_mod_cast (by omega : n ≤ n + remH G A₀ _ + remX G A₀ _)
      have hkD : ((k.val + 1 : ℕ) : ℝ) * RP.t k ≤ C_D * (n : ℝ) * s := by
        push_cast at htel; linarith
      have hk_ge : ε * Real.sqrt n / 14 ≤ ((k.val + 1 : ℕ) : ℝ) := by
        have : RP.r ≤ 7 * (k.val + 1) := by omega
        have : (RP.r : ℝ) ≤ 7 * ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast this
        have hrr : ε * Real.sqrt n / 2 ≤ (RP.r : ℝ) := by rw [hr_eq]; exact hrstar_lo
        linarith
      have htk_nn : 0 ≤ RP.t k := remScore_nonneg _ _ _ _
      have h1 : (ε * Real.sqrt n / 14) * RP.t k ≤ C_D * (n : ℝ) * (ε ^ 3 * Real.sqrt n) := by
        rw [← hs_eq]; nlinarith only [hkD, hk_ge, htk_nn]
      have h2 : RP.t k ≤ 14 * C_D * ε ^ 2 * (n : ℝ) := by
        have hpos : 0 < ε * Real.sqrt n := mul_pos hε_pos hsqn_pos
        have hmul : RP.t k * (ε * Real.sqrt n) ≤ (14 * C_D * ε ^ 2 * (n : ℝ)) * (ε * Real.sqrt n) := by
          linarith only [h1]
        exact le_of_mul_le_mul_right hmul hpos
      have h14 : 14 * (C_D * ε) * ε ≤ 1 / 50 := by nlinarith only [hCDε, hε_le, hε_pos, hCD]
      nlinarith only [h2, h14, hn_r]
    have hΔ_lt : Δ ≤ RP.t k / 50 := by
      have htel := RP.telescope_le (a := k.val) (b := RP.r) (by omega) le_rfl
      have hsum_ge : ((RP.r - k.val : ℕ) : ℝ) * Δ ≤
          ∑ m ∈ Finset.univ.filter (fun m : Fin RP.r => k.val ≤ m.val ∧ m.val < RP.r), RP.t m := by
        have hcard : (Finset.univ.filter (fun m : Fin RP.r => k.val ≤ m.val ∧ m.val < RP.r)).card =
            RP.r - k.val := by
          have himg : (Finset.univ.filter (fun m : Fin RP.r => k.val ≤ m.val ∧ m.val < RP.r)).image Fin.val =
              Finset.Ico k.val RP.r := by
            ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            exact ⟨fun ⟨j, hj, hjm⟩ => hjm ▸ hj, fun ⟨h1, h2⟩ => ⟨⟨m, h2⟩, ⟨h1, h2⟩, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
        calc ((RP.r - k.val : ℕ) : ℝ) * Δ
            = ∑ _m ∈ Finset.univ.filter (fun m : Fin RP.r => k.val ≤ m.val ∧ m.val < RP.r), Δ := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun m _ => RP.Delta_le_t hcap m
      have hk_cast : (⟨k.val, by omega⟩ : Fin (RP.r + 1)) = k.castSucc := Fin.ext rfl
      rw [hk_cast] at htel
      have hTge : ((RP.r - k.val : ℕ) : ℝ) * Δ ≤ (remT G A₀ (RP.R_at k.castSucc) : ℝ) := by
        have : (0 : ℝ) ≤ (remT G A₀ (RP.R_at ⟨RP.r, by omega⟩) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgt := RP.hgt k
      have hrem_ge : ε * Real.sqrt n / 14 ≤ ((RP.r - k.val : ℕ) : ℝ) := by
        have : RP.r ≤ 7 * (RP.r - k.val) := by omega
        have : (RP.r : ℝ) ≤ 7 * ((RP.r - k.val : ℕ) : ℝ) := by exact_mod_cast this
        have hrr : ε * Real.sqrt n / 2 ≤ (RP.r : ℝ) := by rw [hr_eq]; exact hrstar_lo
        linarith
      have h1 : ε * ((ε * Real.sqrt n / 14) * Δ) ≤ (ε ^ 3 * Real.sqrt n) * RP.t k := by
        dsimp only [RemovalProcess.t]
        rw [← hs_eq]
        have hmul : (ε * Real.sqrt n / 14) * Δ ≤ (remT G A₀ (RP.R_at k.castSucc) : ℝ) := by
          nlinarith only [hTge, hrem_ge, hΔ_nn]
        nlinarith only [hgt, hmul, hε_pos]
      have hpos : 0 < ε ^ 2 * Real.sqrt n := mul_pos (pow_pos hε_pos 2) hsqn_pos
      have hmul2 : Δ * (ε ^ 2 * Real.sqrt n) ≤ (14 * ε * RP.t k) * (ε ^ 2 * Real.sqrt n) := by
        linarith only [h1]
      have hΔ_le14 : Δ ≤ 14 * ε * RP.t k := le_of_mul_le_mul_right hmul2 hpos
      have htk_nn : 0 ≤ RP.t k := remScore_nonneg _ _ _ _
      nlinarith only [hΔ_le14, hε_le, htk_nn]
    have hvkL : RP.v k ∈ L := by
      by_contra hNL
      have hvkP : RP.v k ∈ P := by
        rw [hP_eq]; refine Finset.mem_sdiff.mpr ⟨?_, hNL⟩
        rw [RP.R_at_eq_image]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      obtain ⟨k', hk'eq, _, hteq'⟩ := hP_idx (RP.v k) hvkP
      have hk'k : k' = k := RP.v_injective hk'eq
      subst k'
      have hcr := hP_cross (RP.v k) hvkP
      have hsqn_lt : Real.sqrt n ≤ RP.t k / 100 := by
        have hrew : Real.sqrt n = ε ^ 2 * (Real.sqrt n / ε ^ 2) := by field_simp
        have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε_le, hε_pos]
        have hpos : 0 ≤ Real.sqrt n / ε ^ 2 := div_nonneg (le_of_lt hsqn_pos) (sq_nonneg _)
        nlinarith only [hrew, hε2, hpos, htk_lo]
      have hR_lt : (R.card : ℝ) ≤ RP.t k / 100 := by
        have hR1 : (R.card : ℝ) ≤ Real.sqrt n := by nlinarith only [hr_le, hε_le, hsqn_pos]
        linarith only [hR1, hsqn_lt]
      unfold etaVal at heta_ge
      unfold remOwnMiss at hteq'
      have hΔ_lt' : RP.Delta hcap ≤ RP.t k / 50 := hΔ_lt
      have hR_lt' : ((RP.R_at (Fin.last RP.r)).card : ℝ) ≤ RP.t k / 100 := hR_lt
      by_cases hvA : RP.v k ∈ A₀
      · simp only [hvA, ↓reduceIte] at hteq' hcr heta_ge
        have hm : (missingDeg G (A₀ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
            (missingDeg G A₀ (RP.v k) : ℝ) :=
          Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
        push_cast at heta_ge
        linarith only [hteq', hcr, heta_ge, hm, hΔ_lt', hsqn_lt, hR_lt', hsqn_pos]
      · simp only [hvA, ↓reduceIte] at hteq' hcr heta_ge
        have hm : (missingDeg G (A₀ᶜ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
            (missingDeg G A₀ᶜ (RP.v k) : ℝ) :=
          Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
        push_cast at heta_ge
        linarith only [hteq', hcr, heta_ge, hm, hΔ_lt', hsqn_lt, hR_lt', hsqn_pos]
    have hR_lt : (R.card : ℝ) ≤ RP.t k / 10 := by
      have hrew : Real.sqrt n = ε ^ 2 * (Real.sqrt n / ε ^ 2) := by field_simp
      have hε2 : ε ^ 2 ≤ 1 / 10 := by nlinarith only [hε_le, hε_pos]
      have hpos : 0 ≤ Real.sqrt n / ε ^ 2 := div_nonneg (le_of_lt hsqn_pos) (sq_nonneg _)
      have hsqn_le_t : Real.sqrt n ≤ RP.t k / 10 := by nlinarith only [hrew, hε2, hpos, htk_lo]
      have hR1 : (R.card : ℝ) ≤ Real.sqrt n := by nlinarith only [hr_le, hε_le, hsqn_pos]
      linarith only [hR1, hsqn_le_t]
    have hdeg_opp : RP.t k / 3 ≤ ((if RP.v k ∈ A₀ then (B.filter (G.Adj (RP.v k))).card
        else (A.filter (G.Adj (RP.v k))).card : ℕ) : ℝ) := by
      have hRsub : ∀ S₀ : Finset (Fin n),
          (S₀.filter (G.Adj (RP.v k))).card ≤ ((S₀ \ R).filter (G.Adj (RP.v k))).card + R.card := fun S₀ => by
        have h1 : S₀.filter (G.Adj (RP.v k)) ⊆ (S₀ \ R).filter (G.Adj (RP.v k)) ∪ R := fun w hw => by
          rw [Finset.mem_filter] at hw
          by_cases hwR : w ∈ R; exact Finset.mem_union_right _ hwR
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rcases max_choice (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ)
          ((remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) - Real.sqrt n) with hmax | hmax
      · have htk_eq : RP.t k = (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) := hmax
        unfold etaVal at heta_ge
        unfold remOwnMiss at htk_eq
        by_cases hvA : RP.v k ∈ A₀
        · simp only [hvA, ↓reduceIte] at htk_eq heta_ge ⊢
          have hm : (missingDeg G (A₀ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
              (missingDeg G A₀ (RP.v k) : ℝ) :=
            Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
          have hs_r : ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) ≤
              ((B.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
            exact_mod_cast hRsub A₀ᶜ
          push_cast at heta_ge; linarith only [htk_eq, heta_ge, hm, hs_r, hR_lt]
        · simp only [hvA, ↓reduceIte] at htk_eq heta_ge ⊢
          have hm : (missingDeg G (A₀ᶜ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
              (missingDeg G A₀ᶜ (RP.v k) : ℝ) :=
            Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
          have hs_r : ((A₀.filter (G.Adj (RP.v k))).card : ℝ) ≤
              ((A.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
            exact_mod_cast hRsub A₀
          push_cast at heta_ge; linarith only [htk_eq, heta_ge, hm, hs_r, hR_lt]
      · have htk_eq : RP.t k = (remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) - Real.sqrt n := hmax
        unfold remOppDeg at htk_eq
        by_cases hvA : RP.v k ∈ A₀
        · simp only [hvA, ↓reduceIte] at htk_eq ⊢
          have h1 : ((A₀ᶜ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card ≤
              (A₀ᶜ.filter (G.Adj (RP.v k))).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have h1_r : (((A₀ᶜ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) ≤
              ((B.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
            exact_mod_cast h1.trans (hRsub A₀ᶜ)
          linarith only [htk_eq, h1_r, hR_lt, hsqn_pos]
        · simp only [hvA, ↓reduceIte] at htk_eq ⊢
          have h1 : ((A₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card ≤
              (A₀.filter (G.Adj (RP.v k))).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have h1_r : (((A₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) ≤
              ((A.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
            exact_mod_cast h1.trans (hRsub A₀)
          linarith only [htk_eq, h1_r, hR_lt, hsqn_pos]
    have hmiss_own : (((if RP.v k ∈ A₀ then (A.filter (fun a => ¬ G.Adj (RP.v k) a)).card
        else (B.filter (fun b => ¬ G.Adj (RP.v k) b)).card : ℕ) : ℝ) ≤ RP.t k) := by
      have hle : (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) ≤ RP.t k := le_max_left _ _
      have hRk_sub : RP.R_at k.castSucc ⊆ R := RP.R_at_mono (Fin.le_last _)
      have hvkR : RP.v k ∈ R := by
        rw [show R = Finset.univ.image RP.v from RP.R_at_eq_image]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      unfold remOwnMiss at hle
      by_cases hvA : RP.v k ∈ A₀
      · simp only [hvA, ↓reduceIte] at hle ⊢
        have hsub : A.filter (fun a => ¬ G.Adj (RP.v k) a) ⊆
            ((A₀ \ RP.R_at k.castSucc).erase (RP.v k)).filter (fun a => ¬ G.Adj (RP.v k) a) := by
          intro a ha; rw [Finset.mem_filter, Finset.mem_sdiff] at ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => ha.1.2 (heq ▸ hvkR),
            Finset.mem_sdiff.mpr ⟨ha.1.1, fun h => ha.1.2 (hRk_sub h)⟩⟩, ha.2⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hle
      · simp only [hvA, ↓reduceIte] at hle ⊢
        have hsub : B.filter (fun b => ¬ G.Adj (RP.v k) b) ⊆
            ((A₀ᶜ \ RP.R_at k.castSucc).erase (RP.v k)).filter (fun b => ¬ G.Adj (RP.v k) b) := by
          intro b hb; rw [Finset.mem_filter, Finset.mem_sdiff] at hb
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => hb.1.2 (heq ▸ hvkR),
            Finset.mem_sdiff.mpr ⟨hb.1.1, fun h => hb.1.2 (hRk_sub h)⟩⟩, hb.2⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hle
    exact ⟨hvkL, htk_lo, htk_hi, hdeg_opp, hmiss_own⟩
  have hgap_ratio : ∀ {ki kj : Fin RP.r}, ki.val + RP.r / 7 ≤ kj.val → RP.t kj ≤ RP.t ki / 50 := by
    intro ki kj hgap
    have htel := RP.telescope_le (a := ki.val) (b := kj.val) (by omega) (by omega)
    have hsum_ge : ((kj.val - ki.val : ℕ) : ℝ) * RP.t kj ≤
        ∑ m ∈ Finset.univ.filter (fun m : Fin RP.r => ki.val ≤ m.val ∧ m.val < kj.val), RP.t m := by
      have hcard : (Finset.univ.filter (fun m : Fin RP.r => ki.val ≤ m.val ∧ m.val < kj.val)).card =
          kj.val - ki.val := by
        have himg : (Finset.univ.filter (fun m : Fin RP.r => ki.val ≤ m.val ∧ m.val < kj.val)).image Fin.val =
            Finset.Ico ki.val kj.val := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨j, hj, hjm⟩ => hjm ▸ hj, fun ⟨h1, h2⟩ => ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      calc ((kj.val - ki.val : ℕ) : ℝ) * RP.t kj
          = ∑ _m ∈ Finset.univ.filter (fun m : Fin RP.r => ki.val ≤ m.val ∧ m.val < kj.val), RP.t kj := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun m hm => RP.t_anti (Fin.le_iff_val_le_val.mpr (by
            have := (Finset.mem_filter.mp hm).2.2; omega))
    have hki_c : (⟨ki.val, by omega⟩ : Fin (RP.r + 1)) = ki.castSucc := Fin.ext rfl
    rw [hki_c] at htel
    have hTge : ((kj.val - ki.val : ℕ) : ℝ) * RP.t kj ≤ (remT G A₀ (RP.R_at ki.castSucc) : ℝ) := by
      have : (0 : ℝ) ≤ (remT G A₀ (RP.R_at ⟨kj.val, by omega⟩) : ℝ) := Nat.cast_nonneg _
      linarith
    have hgt := RP.hgt ki
    have hgap_r : ε * Real.sqrt n / 16 ≤ ((kj.val - ki.val : ℕ) : ℝ) := by
      have : RP.r ≤ 8 * (kj.val - ki.val) := by omega
      have : (RP.r : ℝ) ≤ 8 * ((kj.val - ki.val : ℕ) : ℝ) := by exact_mod_cast this
      have hrr : ε * Real.sqrt n / 2 ≤ (RP.r : ℝ) := by rw [hr_eq]; exact hrstar_lo
      linarith only [this, hrr]
    have htkj_nn : 0 ≤ RP.t kj := remScore_nonneg _ _ _ _
    have h1 : ε * ((ε * Real.sqrt n / 16) * RP.t kj) ≤ (ε ^ 3 * Real.sqrt n) * RP.t ki := by
      have hmul : (ε * Real.sqrt n / 16) * RP.t kj ≤ (remT G A₀ (RP.R_at ki.castSucc) : ℝ) := by
        nlinarith only [hTge, hgap_r, htkj_nn]
      dsimp only [RemovalProcess.t] at hmul ⊢
      rw [← hs_eq]
      nlinarith only [hgt, hmul, hε_pos]
    have hpos : 0 < ε ^ 2 * Real.sqrt n := mul_pos (pow_pos hε_pos 2) hsqn_pos
    have hmul2 : RP.t kj * (ε ^ 2 * Real.sqrt n) ≤ (16 * ε * RP.t ki) * (ε ^ 2 * Real.sqrt n) := by
      linarith only [h1]
    have hle16 : RP.t kj ≤ 16 * ε * RP.t ki := le_of_mul_le_mul_right hmul2 hpos
    have htki_nn : 0 ≤ RP.t ki := remScore_nonneg _ _ _ _
    nlinarith only [hle16, hε_le, htki_nn]
  have hp1 := hgood_props k1 hk1_lo (by omega) hk1_good
  have hp2 := hgood_props k2 (by omega) (by omega) hk2_good
  have hp3 := hgood_props k3 (by omega) hk3_hi hk3_good
  have hcontra_A : ∀ {ki kj : Fin RP.r}, ki.val + RP.r / 7 ≤ kj.val →
      RP.v ki ∈ L → RP.v kj ∈ L →
      Real.sqrt n / ε ^ 2 ≤ RP.t ki → RP.t ki ≤ (n : ℝ) / 50 →
      RP.t ki / 3 ≤ ((B.filter (G.Adj (RP.v ki))).card : ℝ) →
      ((A.filter (fun a => ¬ G.Adj (RP.v ki) a)).card : ℝ) ≤ RP.t ki →
      ((A.filter (fun a => ¬ G.Adj (RP.v kj) a)).card : ℝ) ≤ RP.t kj → False := by
    intro ki kj hgap hxiL hyjL hlo hhi hBdeg hAm1 hAm2
    exact cap_contra_same_part hs hε_pos hCD hCd hCunm hε_eq hε_small hn hℓ7 hℓn
      hL_sub hD hbal hr_le hΔ_nn hΔ_le_n hmiss_A hmiss_B hL_degA hL_degB
      hEA_sub_FA hEB_sub_FB hFA_sub_G hFB_sub_G hFA_end hFB_end hM_match hFA_unm hFB_unm
      hxiL hyjL (fun h => by have := congrArg Fin.val (RP.v_injective h); omega)
      hlo hhi (hgap_ratio hgap) hBdeg hAm1 hAm2
  have hcontra_B : ∀ {ki kj : Fin RP.r}, ki.val + RP.r / 7 ≤ kj.val →
      RP.v ki ∈ L → RP.v kj ∈ L →
      Real.sqrt n / ε ^ 2 ≤ RP.t ki → RP.t ki ≤ (n : ℝ) / 50 →
      RP.t ki / 3 ≤ ((A.filter (G.Adj (RP.v ki))).card : ℝ) →
      ((B.filter (fun b => ¬ G.Adj (RP.v ki) b)).card : ℝ) ≤ RP.t ki →
      ((B.filter (fun b => ¬ G.Adj (RP.v kj) b)).card : ℝ) ≤ RP.t kj → False := by
    intro ki kj hgap hxiL hyjL hlo hhi hAdeg hBm1 hBm2
    exact cap_contra_same_part_B hs hε_pos hCD hCd hCunm hε_eq hε_small hn hℓ7 hℓn
      hL_sub hD hbal hr_le hΔ_nn hΔ_le_n hmiss_A hmiss_B hL_degA hL_degB
      hEA_sub_FA hEB_sub_FB hFA_sub_G hFB_sub_G hFA_end hFB_end hM_match hFA_unm hFB_unm
      hxiL hyjL (fun h => by have := congrArg Fin.val (RP.v_injective h); omega)
      hlo hhi (hgap_ratio hgap) hAdeg hBm1 hBm2
  by_cases h1A : RP.v k1 ∈ A₀ <;> by_cases h2A : RP.v k2 ∈ A₀ <;> by_cases h3A : RP.v k3 ∈ A₀
  · exact hcontra_A (by omega) hp1.1 hp2.1 hp1.2.1 hp1.2.2.1
      (by have h := hp1.2.2.2.1; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp1.2.2.2.2; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp2.2.2.2.2; simp only [h2A, ↓reduceIte] at h; exact h)
  · exact hcontra_A (by omega) hp1.1 hp2.1 hp1.2.1 hp1.2.2.1
      (by have h := hp1.2.2.2.1; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp1.2.2.2.2; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp2.2.2.2.2; simp only [h2A, ↓reduceIte] at h; exact h)
  · exact hcontra_A (by omega) hp1.1 hp3.1 hp1.2.1 hp1.2.2.1
      (by have h := hp1.2.2.2.1; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp1.2.2.2.2; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp3.2.2.2.2; simp only [h3A, ↓reduceIte] at h; exact h)
  · exact hcontra_B (by omega) hp2.1 hp3.1 hp2.2.1 hp2.2.2.1
      (by have h := hp2.2.2.2.1; simp only [h2A, ↓reduceIte] at h; exact h)
      (by have h := hp2.2.2.2.2; simp only [h2A, ↓reduceIte] at h; exact h)
      (by have h := hp3.2.2.2.2; simp only [h3A, ↓reduceIte] at h; exact h)
  · exact hcontra_A (by omega) hp2.1 hp3.1 hp2.2.1 hp2.2.2.1
      (by have h := hp2.2.2.2.1; simp only [h2A, ↓reduceIte] at h; exact h)
      (by have h := hp2.2.2.2.2; simp only [h2A, ↓reduceIte] at h; exact h)
      (by have h := hp3.2.2.2.2; simp only [h3A, ↓reduceIte] at h; exact h)
  · exact hcontra_B (by omega) hp1.1 hp3.1 hp1.2.1 hp1.2.2.1
      (by have h := hp1.2.2.2.1; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp1.2.2.2.2; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp3.2.2.2.2; simp only [h3A, ↓reduceIte] at h; exact h)
  · exact hcontra_B (by omega) hp1.1 hp2.1 hp1.2.1 hp1.2.2.1
      (by have h := hp1.2.2.2.1; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp1.2.2.2.2; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp2.2.2.2.2; simp only [h2A, ↓reduceIte] at h; exact h)
  · exact hcontra_B (by omega) hp1.1 hp2.1 hp1.2.1 hp1.2.2.1
      (by have h := hp1.2.2.2.1; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp1.2.2.2.2; simp only [h1A, ↓reduceIte] at h; exact h)
      (by have h := hp2.2.2.2.2; simp only [h2A, ↓reduceIte] at h; exact h)

/-- `EXACT.md` §§2–4 master theorem: given `UnifiedLinearStabilityProp`, for every `K > 0`
and every target small `ε₀ > 0`, there exist `δ > 0` and `n₀ : ℕ` (plus explicit constants
`C_D, C_d, C_unm ≥ 1`) such that every `n ≥ n₀`, odd `7 ≤ ℓ ≤ δ n`, `1 ≤ s ≤ δ √n`, and
graph `G` with `n²/4 < e(G) ≤ ⌊n²/4⌋ + n s` and `k_ℓ(G) ≤ n²/8 + K n s` admits an
`ExactCoreData` with `ε = (s / √n)^(1/3) ≤ ε₀`. -/
theorem exact_removal_structure (hstab : UnifiedLinearStabilityProp) (K ε₀ : ℝ)
    (hK : 0 < K) (hε₀ : 0 < ε₀) :
    ∃ (δ C_D C_d C_unm : ℝ) (n₀ : ℕ),
      0 < δ ∧ 1 ≤ C_D ∧ 1 ≤ C_d ∧ 1 ≤ C_unm ∧ 1000000000 ≤ n₀ ∧
      ∀ (n ℓ : ℕ) (s : ℝ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ δ * (n : ℝ) →
        1 ≤ s → s ≤ δ * Real.sqrt n →
        n ^ 2 / 4 < G.edgeFinset.card →
        (G.edgeFinset.card : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) + (n : ℝ) * s →
        (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + K * (n : ℝ) * s →
        let ε := Real.rpow (s / Real.sqrt n) (1 / 3 : ℝ)
        0 < ε ∧ ε ≤ ε₀ ∧ ε ^ 3 = s / Real.sqrt n ∧
        (C_D + C_d + C_unm + 1) * ε ≤ min (1 / 1000) ε₀ ∧
        Nonempty (ExactCoreData G ℓ s ε C_D C_d C_unm) := by
  rcases hstab with ⟨c₀, c₁, C₁, hc₀, hc₁, hC₁, hstab_all⟩
  let C_D : ℝ := (K + C₁) / c₁ + 1
  have hCD : 1 ≤ C_D := by
    have : 0 ≤ (K + C₁) / c₁ := by positivity
    dsimp only [C_D]; linarith
  let C_d : ℝ := 82 * C_D + 2 * K + 2
  have hCd : 1 ≤ C_d := by dsimp only [C_d]; linarith
  let C_unm : ℝ := K + 2 * C_D + C_d + 4
  have hCunm : 1 ≤ C_unm := by dsimp only [C_unm]; linarith
  let ε₁ : ℝ := min (1 / 1000) ε₀ / (C_D + C_d + C_unm + 1)
  have hε₁_pos : 0 < ε₁ := div_pos (lt_min (by norm_num) hε₀) (by linarith)
  have hε₁_small : (C_D + C_d + C_unm + 1) * ε₁ ≤ min (1 / 1000) ε₀ := by
    have hpos : (C_D + C_d + C_unm + 1) ≠ 0 := by linarith
    dsimp only [ε₁]; field_simp; exact le_rfl
  let δ : ℝ := min (min c₀ (1 / 100)) (ε₁ ^ 3)
  have hδ_pos : 0 < δ := lt_min (lt_min hc₀ (by norm_num)) (pow_pos hε₁_pos 3)
  refine ⟨δ, C_D, C_d, C_unm, 1000000000, hδ_pos, hCD, hCd, hCunm, le_rfl, ?_⟩
  intro n ℓ s G hn hℓ7 hℓodd hℓδ hs1 hsδ he_gt he_le hk ε
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hsqn_ge : (30000 : ℝ) ≤ Real.sqrt n := by
    have hsq : (30000 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hn_r]
    nlinarith only [hsq, hsqn_sq, hsqn_pos]
  have hs_div_pos : 0 < s / Real.sqrt n := div_pos (by linarith only [hs1]) hsqn_pos
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hs_div_pos _
  have hε_eq : ε ^ 3 = s / Real.sqrt n := by
    change ((s / Real.sqrt n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = s / Real.sqrt n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs_div_pos)]
    norm_num
  have hε_le_ε₁ : ε ≤ ε₁ := by
    have hcube : ε ^ 3 ≤ ε₁ ^ 3 := by
      rw [hε_eq, div_le_iff₀ hsqn_pos]
      have hδ_le : δ ≤ ε₁ ^ 3 := min_le_right _ _
      nlinarith only [hsδ, hδ_le, hsqn_pos]
    by_contra hlt; push Not at hlt
    have h2 : ε₁ ^ 3 < ε ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hε₁_pos) (by norm_num)
    linarith only [hcube, h2]
  have hε_small_min : (C_D + C_d + C_unm + 1) * ε ≤ min (1 / 1000) ε₀ :=
    (mul_le_mul_of_nonneg_left hε_le_ε₁ (by linarith only [hCD, hCd, hCunm])).trans hε₁_small
  have hε_small : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000 :=
    hε_small_min.trans (min_le_left _ _)
  have hε_le_ε₀ : ε ≤ ε₀ := by
    have h1 : (C_D + C_d + C_unm + 1) * ε ≤ ε₀ := hε_small_min.trans (min_le_right _ _)
    nlinarith only [h1, hε_pos, hCD, hCd, hCunm]
  obtain ⟨hε_le_1000, hεsqn_ge, _hsqn_le_n, hεsqn_le, hCds_le, _, _, hs_eq, hCDs_small, _⟩ :=
    scale_bounds_of_eps hs1 hε_pos hCD hCd hCunm hε_eq hε_small hn
  have hℓc₀ : (ℓ : ℝ) ≤ c₀ * (n : ℝ) := by
    have h1 : δ ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _); nlinarith only [hℓδ, h1, hn_r]
  have hℓ100 : (ℓ : ℝ) ≤ (n : ℝ) / 100 := by
    have h1 : δ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _); nlinarith only [hℓδ, h1, hn_r]
  have hDG : (twoCliqueEditDist G : ℝ) ≤ C_D * (n : ℝ) * s :=
    editDist_bound_of_stability hc₁ hC₁ hs1 hstab_all hℓ7 hℓodd hℓc₀ he_gt he_le hk
  obtain ⟨A₀, hA₀_min⟩ := exists_min_twoCliqueEditDist G
  have hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s := by rwa [hA₀_min]
  have hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s :=
    part_balance_of_editDist hs1 hCD (by omega) hℓ7 (by linarith only [hℓ100]) hD hCDs_small hk
  let rstar : ℕ := Nat.floor (ε * Real.sqrt n)
  have hrstar_lo : ε * Real.sqrt n / 2 ≤ (rstar : ℝ) := by
    have h1 := Nat.lt_floor_add_one (ε * Real.sqrt n); linarith only [h1, hεsqn_ge]
  have hrstar_hi : (rstar : ℝ) ≤ ε * Real.sqrt n := Nat.floor_le (by positivity)
  have hrstar_lt_n : rstar < n := by
    have h1 : (rstar : ℝ) < (n : ℝ) := by linarith only [hrstar_hi, hεsqn_le, hn_r]
    exact_mod_cast h1
  obtain ⟨RP⟩ := exists_removalProcess G A₀ (ε := ε) (s := s) (by linarith only [hs1]) rstar hrstar_lt_n
  let R := RP.R_at (Fin.last RP.r)
  let A := A₀ \ R
  let B := A₀ᶜ \ R
  let Δ := RP.Delta hrstar_lt_n
  have hR_card : R.card = RP.r := by simpa using RP.card_R_at (Fin.last RP.r)
  have hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n := by
    rw [hR_card]; exact (Nat.cast_le.mpr RP.hr).trans hrstar_hi
  have hΔ_nn : 0 ≤ Δ := RP.Delta_nonneg hrstar_lt_n
  have hrΔ : (R.card : ℝ) * Δ ≤ (editDistToTwoCliques G A₀ : ℝ) := by
    rw [hR_card]; exact RP.r_mul_Delta_le_D hrstar_lt_n
  have hΔ_le_n : Δ ≤ (1 + 2 * C_D) * ε * (n : ℝ) := by
    by_cases hcap : RP.r = rstar
    · have h1 : (rstar : ℝ) * Δ ≤ C_D * (n : ℝ) * s := by
        rw [← hcap, ← hR_card]; exact hrΔ.trans hD
      have h2 : (ε * Real.sqrt n / 2) * Δ ≤ C_D * (n : ℝ) * (ε ^ 3 * Real.sqrt n) := by
        rw [← hs_eq]; nlinarith only [h1, hrstar_lo, hΔ_nn]
      have h3 : Δ ≤ 2 * C_D * ε ^ 2 * (n : ℝ) := by
        have hpos : 0 < ε * Real.sqrt n := mul_pos hε_pos hsqn_pos
        have hmul : Δ * (ε * Real.sqrt n) ≤ (2 * C_D * ε ^ 2 * (n : ℝ)) * (ε * Real.sqrt n) := by
          linarith only [h2]
        exact le_of_mul_le_mul_right hmul hpos
      have h4 : 2 * C_D * ε ^ 2 * (n : ℝ) ≤ (1 + 2 * C_D) * ε * (n : ℝ) := by
        have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε_le_1000, hε_pos]
        have h1' : 2 * C_D * ε ^ 2 ≤ (1 + 2 * C_D) * ε := by nlinarith only [hε2, hCD, hε_pos]
        exact mul_le_mul_of_nonneg_right h1' (by linarith only [hn_r])
      linarith only [h3, h4]
    · have hlt : RP.r < rstar := lt_of_le_of_ne RP.hr hcap
      have h1 : s * Δ ≤ ε * (remT G A₀ R : ℝ) := RP.Delta_le_of_lt_rstar hrstar_lt_n (by linarith only [hs1]) hlt
      have hT_le : (remT G A₀ R : ℝ) ≤ (n : ℝ) + C_D * (n : ℝ) * s := by
        have h2 : remT G A₀ R ≤ remT G A₀ (RP.R_at 0) := RP.remT_anti (Fin.zero_le _)
        rw [RP.hR0, remT_empty] at h2
        have h2_r : (remT G A₀ R : ℝ) ≤ (n : ℝ) + (editDistToTwoCliques G A₀ : ℝ) := by
          exact_mod_cast h2
        linarith only [h2_r, hD]
      have hmul : s * Δ ≤ s * ((1 + 2 * C_D) * ε * (n : ℝ)) := by
        have hεn_nn : 0 ≤ ε * (n : ℝ) := mul_nonneg (le_of_lt hε_pos) (by linarith only [hn_r])
        have hεns : ε * (n : ℝ) ≤ ε * (n : ℝ) * s := by nlinarith only [hs1, hεn_nn]
        have hCDns : 0 ≤ C_D * ε * (n : ℝ) * s :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hCD]) (le_of_lt hε_pos)) (by linarith only [hn_r]))
            (by linarith only [hs1])
        nlinarith only [h1, hT_le, hε_pos, hεns, hCDns]
      exact le_of_mul_le_mul_left hmul (by linarith only [hs1])
  have hmiss_A : ∀ a ∈ A, (missingDeg G A a : ℝ) ≤ Δ := fun a ha => by
    have hsc := RP.le_Delta hrstar_lt_n (Finset.mem_sdiff.mp ha).2
    unfold remScore remOwnMiss at hsc; simp only [(Finset.mem_sdiff.mp ha).1, ↓reduceIte] at hsc
    exact (le_max_left _ _).trans hsc
  have hmiss_B : ∀ b ∈ B, (missingDeg G B b : ℝ) ≤ Δ := fun b hb => by
    have hsc := RP.le_Delta hrstar_lt_n (Finset.mem_sdiff.mp hb).2
    unfold remScore remOwnMiss at hsc
    simp only [Finset.mem_compl.mp (Finset.mem_sdiff.mp hb).1, ↓reduceIte] at hsc
    exact (le_max_left _ _).trans hsc
  have hcross_A : ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ Δ + Real.sqrt n := fun a ha => by
    have hsc := RP.le_Delta hrstar_lt_n (Finset.mem_sdiff.mp ha).2
    unfold remScore remOppDeg at hsc; simp only [(Finset.mem_sdiff.mp ha).1, ↓reduceIte] at hsc
    linarith [(le_max_right _ _).trans hsc]
  have hcross_B : ∀ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) ≤ Δ + Real.sqrt n := fun b hb => by
    have hsc := RP.le_Delta hrstar_lt_n (Finset.mem_sdiff.mp hb).2
    unfold remScore remOppDeg at hsc
    simp only [Finset.mem_compl.mp (Finset.mem_sdiff.mp hb).1, ↓reduceIte] at hsc
    linarith [(le_max_right _ _).trans hsc]
  let Lidx := Finset.univ.filter (fun k : Fin RP.r =>
    Δ + Real.sqrt n ≤ (remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ))
  let L : Finset (Fin n) := Lidx.image RP.v
  let P : Finset (Fin n) := R \ L
  let P₀ : Finset (Fin n) := P.filter (fun z =>
    (if z ∈ A₀ then (B.filter (G.Adj z)).card else (A.filter (G.Adj z)).card) ≤ 2)
  have hL_sub : L ⊆ R := by
    rw [show R = Finset.univ.image RP.v from RP.R_at_eq_image]
    exact Finset.image_subset_image (Finset.subset_univ _)
  have h2εsqn : 2 * ε * Real.sqrt n ≤ Real.sqrt n / 2 := by
    nlinarith only [hε_le_1000, hsqn_pos]
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hL_degA : ∀ u ∈ L, Nat.floor Δ + 11 ≤ (A.filter (G.Adj u)).card := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hkL, rfl⟩
    have hge : Δ + Real.sqrt n ≤ (remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) :=
      (Finset.mem_filter.mp hkL).2
    have hRsub : ∀ S₀ : Finset (Fin n),
        (S₀.filter (G.Adj (RP.v k))).card ≤ ((S₀ \ R).filter (G.Adj (RP.v k))).card + R.card := fun S₀ => by
      have h1 : S₀.filter (G.Adj (RP.v k)) ⊆ (S₀ \ R).filter (G.Adj (RP.v k)) ∪ R := fun w hw => by
        rw [Finset.mem_filter] at hw
        by_cases hwR : w ∈ R; exact Finset.mem_union_right _ hwR
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hΔn_le : (Nat.floor Δ : ℝ) ≤ Δ := Nat.floor_le hΔ_nn
    by_cases hvA : RP.v k ∈ A₀
    · unfold remOppDeg at hge; simp only [hvA, ↓reduceIte] at hge
      have hopp_rr : (((A₀ᶜ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) ≤
          ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
      have hmin_r : 2 * ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) + (A₀.card : ℝ) ≤
          2 * ((A₀.filter (G.Adj (RP.v k))).card : ℝ) + (A₀ᶜ.card : ℝ) + 1 := by
        exact_mod_cast min_editDist_deg_bound_left hA₀_min hvA
      have hdiff_ab : (A₀ᶜ.card : ℝ) - (A₀.card : ℝ) ≤ 2 * C_d * s := by
        linarith only [(abs_le.mp hbal).1, hsum_r]
      have hsplit_r : ((A₀.filter (G.Adj (RP.v k))).card : ℝ) ≤
          ((A.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by exact_mod_cast hRsub A₀
      have hfinal : ((Nat.floor Δ + 11 : ℕ) : ℝ) ≤ ((A.filter (G.Adj (RP.v k))).card : ℝ) := by
        push_cast; linarith only [hge, hopp_rr, hmin_r, hdiff_ab, hsplit_r, hΔn_le, hCds_le, hr_le, h2εsqn, hsqn_ge]
      exact_mod_cast hfinal
    · unfold remOppDeg at hge; simp only [hvA, ↓reduceIte] at hge
      have hsub : (A₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k)) ⊆
          (A.filter (G.Adj (RP.v k))) ∪ R := fun w hw => by
        rw [Finset.mem_filter, Finset.mem_sdiff] at hw
        by_cases hwR : w ∈ R; exact Finset.mem_union_right _ hwR
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1.1, hwR⟩, hw.2⟩)
      have hcard_r : (((A₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) ≤
          ((A.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hfinal : ((Nat.floor Δ + 11 : ℕ) : ℝ) ≤ ((A.filter (G.Adj (RP.v k))).card : ℝ) := by
        push_cast; linarith only [hge, hcard_r, hΔn_le, hr_le, h2εsqn, hsqn_ge, hε_pos, hsqn_pos]
      exact_mod_cast hfinal
  have hL_degB : ∀ u ∈ L, Nat.floor Δ + 11 ≤ (B.filter (G.Adj u)).card := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hkL, rfl⟩
    have hge : Δ + Real.sqrt n ≤ (remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) :=
      (Finset.mem_filter.mp hkL).2
    have hRsub : ∀ S₀ : Finset (Fin n),
        (S₀.filter (G.Adj (RP.v k))).card ≤ ((S₀ \ R).filter (G.Adj (RP.v k))).card + R.card := fun S₀ => by
      have h1 : S₀.filter (G.Adj (RP.v k)) ⊆ (S₀ \ R).filter (G.Adj (RP.v k)) ∪ R := fun w hw => by
        rw [Finset.mem_filter] at hw
        by_cases hwR : w ∈ R; exact Finset.mem_union_right _ hwR
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hΔn_le : (Nat.floor Δ : ℝ) ≤ Δ := Nat.floor_le hΔ_nn
    by_cases hvA : RP.v k ∈ A₀
    · unfold remOppDeg at hge; simp only [hvA, ↓reduceIte] at hge
      have hsub : (A₀ᶜ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k)) ⊆
          (B.filter (G.Adj (RP.v k))) ∪ R := fun w hw => by
        rw [Finset.mem_filter, Finset.mem_sdiff] at hw
        by_cases hwR : w ∈ R; exact Finset.mem_union_right _ hwR
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1.1, hwR⟩, hw.2⟩)
      have hcard_r : (((A₀ᶜ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) ≤
          ((B.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hfinal : ((Nat.floor Δ + 11 : ℕ) : ℝ) ≤ ((B.filter (G.Adj (RP.v k))).card : ℝ) := by
        push_cast; linarith only [hge, hcard_r, hΔn_le, hr_le, h2εsqn, hsqn_ge, hε_pos, hsqn_pos]
      exact_mod_cast hfinal
    · unfold remOppDeg at hge; simp only [hvA, ↓reduceIte] at hge
      have hopp_rr : (((A₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) ≤
          ((A₀.filter (G.Adj (RP.v k))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
      have hmin_r : 2 * ((A₀.filter (G.Adj (RP.v k))).card : ℝ) + (A₀ᶜ.card : ℝ) ≤
          2 * ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) + (A₀.card : ℝ) + 1 := by
        exact_mod_cast min_editDist_deg_bound_right hA₀_min (Finset.mem_compl.mpr hvA)
      have hdiff_ab : (A₀.card : ℝ) - (A₀ᶜ.card : ℝ) ≤ 2 * C_d * s := by
        linarith only [(abs_le.mp hbal).2, hsum_r]
      have hsplit_r : ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) ≤
          ((B.filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by exact_mod_cast hRsub A₀ᶜ
      have hfinal : ((Nat.floor Δ + 11 : ℕ) : ℝ) ≤ ((B.filter (G.Adj (RP.v k))).card : ℝ) := by
        push_cast; linarith only [hge, hopp_rr, hmin_r, hdiff_ab, hsplit_r, hΔn_le, hCds_le, hr_le, h2εsqn, hsqn_ge]
      exact_mod_cast hfinal
  have hP_idx : ∀ z ∈ P, ∃ k : Fin RP.r, RP.v k = z ∧
      (remOppDeg G A₀ (RP.R_at k.castSucc) z : ℝ) < Δ + Real.sqrt n ∧
      RP.t k = (remOwnMiss G A₀ (RP.R_at k.castSucc) z : ℝ) := by
    intro z hzP
    have hzR : z ∈ R := (Finset.mem_sdiff.mp hzP).1
    have hzNL : z ∉ L := (Finset.mem_sdiff.mp hzP).2
    rw [show R = Finset.univ.image RP.v from RP.R_at_eq_image] at hzR
    rcases Finset.mem_image.mp hzR with ⟨k, _, rfl⟩
    have hlt : (remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) < Δ + Real.sqrt n := by
      by_contra hge; push Not at hge
      exact hzNL (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, rfl⟩)
    have hΔ_le := RP.Delta_le_t hrstar_lt_n k
    have hteq : RP.t k = (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) := by
      unfold RemovalProcess.t remScore at hΔ_le ⊢
      rcases max_choice (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ)
          ((remOppDeg G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) - Real.sqrt n) with h | h
      · exact h
      · linarith only [h, hΔ_le, hlt]
    exact ⟨k, rfl, hlt, hteq⟩
  have hP_cross : ∀ z ∈ P,
      ((if z ∈ A₀ then (A₀ᶜ.filter (G.Adj z)).card else (A₀.filter (G.Adj z)).card : ℕ) : ℝ) ≤
        Δ + Real.sqrt n + (R.card : ℝ) := by
    intro z hzP
    obtain ⟨k, rfl, hlt, _⟩ := hP_idx z hzP
    have hRk_sub : RP.R_at k.castSucc ⊆ R := RP.R_at_mono (Fin.le_last _)
    have hsplit : ∀ S₀ : Finset (Fin n),
        (S₀.filter (G.Adj (RP.v k))).card ≤
          ((S₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card + R.card := fun S₀ => by
      have h1 : S₀.filter (G.Adj (RP.v k)) ⊆
          (S₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k)) ∪ R := fun w hw => by
        rw [Finset.mem_filter] at hw
        by_cases hwR : w ∈ RP.R_at k.castSucc
        · exact Finset.mem_union_right _ (hRk_sub hwR)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    by_cases hvA : RP.v k ∈ A₀
    · simp only [hvA, ↓reduceIte]; unfold remOppDeg at hlt; simp only [hvA, ↓reduceIte] at hlt
      have h1 : ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) ≤
          (((A₀ᶜ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
        exact_mod_cast hsplit A₀ᶜ
      linarith only [h1, hlt]
    · simp only [hvA, ↓reduceIte]; unfold remOppDeg at hlt; simp only [hvA, ↓reduceIte] at hlt
      have h1 : ((A₀.filter (G.Adj (RP.v k))).card : ℝ) ≤
          (((A₀ \ RP.R_at k.castSucc).filter (G.Adj (RP.v k))).card : ℝ) + (R.card : ℝ) := by
        exact_mod_cast hsplit A₀
      linarith only [h1, hlt]
  have hP_eta : ∀ z ∈ P, (etaVal G A₀ z : ℝ) ≤ Real.sqrt n + (R.card : ℝ) := by
    intro z hzP
    obtain ⟨k, rfl, _, hteq⟩ := hP_idx z hzP
    have hΔ_le : Δ ≤ (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) :=
      hteq ▸ RP.Delta_le_t hrstar_lt_n k
    have hcr := hP_cross (RP.v k) hzP
    unfold remOwnMiss at hΔ_le
    unfold etaVal
    by_cases hvA : RP.v k ∈ A₀
    · simp only [hvA, ↓reduceIte] at hΔ_le hcr ⊢
      have hm_r : (missingDeg G (A₀ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
          (missingDeg G A₀ (RP.v k) : ℝ) :=
        Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
      push_cast; linarith only [hΔ_le, hcr, hm_r]
    · simp only [hvA, ↓reduceIte] at hΔ_le hcr ⊢
      have hm_r : (missingDeg G (A₀ᶜ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
          (missingDeg G A₀ᶜ (RP.v k) : ℝ) :=
        Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
      push_cast; linarith only [hΔ_le, hcr, hm_r]
  have hP₀_eta : ∀ z ∈ P₀, (etaVal G A₀ z : ℝ) ≤ -Δ + (R.card : ℝ) + 2 := by
    intro z hzP₀
    have hzP : z ∈ P := (Finset.mem_filter.mp hzP₀).1
    have hle2 := (Finset.mem_filter.mp hzP₀).2
    obtain ⟨k, rfl, _, hteq⟩ := hP_idx z hzP
    have hΔ_le : Δ ≤ (remOwnMiss G A₀ (RP.R_at k.castSucc) (RP.v k) : ℝ) :=
      hteq ▸ RP.Delta_le_t hrstar_lt_n k
    have hsplit : ∀ S₀ : Finset (Fin n),
        (S₀.filter (G.Adj (RP.v k))).card ≤ ((S₀ \ R).filter (G.Adj (RP.v k))).card + R.card := fun S₀ => by
      have h1 : S₀.filter (G.Adj (RP.v k)) ⊆ (S₀ \ R).filter (G.Adj (RP.v k)) ∪ R := fun w hw => by
        rw [Finset.mem_filter] at hw
        by_cases hwR : w ∈ R; exact Finset.mem_union_right _ hwR
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    unfold remOwnMiss at hΔ_le
    unfold etaVal
    by_cases hvA : RP.v k ∈ A₀
    · simp only [hvA, ↓reduceIte] at hle2 hΔ_le ⊢
      have hm : (missingDeg G (A₀ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
          (missingDeg G A₀ (RP.v k) : ℝ) :=
        Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
      have hd : ((A₀ᶜ.filter (G.Adj (RP.v k))).card : ℝ) ≤ 2 + (R.card : ℝ) := by
        exact_mod_cast (hsplit A₀ᶜ).trans (Nat.add_le_add_right hle2 _)
      push_cast; linarith only [hΔ_le, hm, hd]
    · simp only [hvA, ↓reduceIte] at hle2 hΔ_le ⊢
      have hm : (missingDeg G (A₀ᶜ \ RP.R_at k.castSucc) (RP.v k) : ℝ) ≤
          (missingDeg G A₀ᶜ (RP.v k) : ℝ) :=
        Nat.cast_le.mpr (missingDeg_mono G Finset.sdiff_subset _)
      have hd : ((A₀.filter (G.Adj (RP.v k))).card : ℝ) ≤ 2 + (R.card : ℝ) := by
        exact_mod_cast (hsplit A₀).trans (Nat.add_le_add_right hle2 _)
      push_cast; linarith only [hΔ_le, hm, hd]
  let Δn := Nat.floor Δ
  let SA := A ∪ (R ∩ A₀).filter (fun u => Δn + 11 ≤ (A.filter (G.Adj u)).card)
  let SB := B ∪ (R ∩ A₀ᶜ).filter (fun u => Δn + 11 ≤ (B.filter (G.Adj u)).card)
  let FA := G.edgeFinset.filter (fun e => ∃ u ∈ SA, ∃ a ∈ A, e = s(u, a))
  let FB := G.edgeFinset.filter (fun e => ∃ u ∈ SB, ∃ b ∈ B, e = s(u, b))
  have hε_small_K : (C_D + C_d + K + 1) * ε ≤ 1 / 1000 := by
    have hK_le : K ≤ C_unm := by dsimp only [C_unm]; linarith only [hCD, hCd]
    nlinarith only [hε_small, hK_le, hε_pos]
  obtain ⟨M, hM_match, hFA_unm, hFB_unm⟩ := exists_konig_matching_for_removal
    hs1 hε_pos hCD hCd hK hε_eq hε_small_K hn hℓ7 hℓ100 hD hbal hk hr_le hΔ_nn hΔ_le_n
    hrΔ hmiss_A hmiss_B
  have hEA_sub_FA : (inducedOn G A).edgeFinset ⊆ FA := by
    intro e he; induction e using Sym2.ind with | _ x y =>
      rw [mem_inducedOn_edgeFinset] at he
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
        x, Finset.mem_union_left _ he.2.1, y, he.2.2, rfl⟩
  have hEB_sub_FB : (inducedOn G B).edgeFinset ⊆ FB := by
    intro e he; induction e using Sym2.ind with | _ x y =>
      rw [mem_inducedOn_edgeFinset] at he
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
        x, Finset.mem_union_left _ he.2.1, y, he.2.2, rfl⟩
  have hFA_sub_G : FA ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hFB_sub_G : FB ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hFA_end : ∀ e ∈ FA, ∃ a ∈ A, ∃ u ∈ A₀, e = s(a, u) ∧ (u ∈ A ∨ u ∈ R ∩ A₀) := by
    intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨u, huS, a, haA, rfl⟩
    rcases Finset.mem_union.mp huS with huA | huR
    · exact ⟨a, haA, u, (Finset.mem_sdiff.mp huA).1, Sym2.eq_swap, Or.inl huA⟩
    · have huI := (Finset.mem_filter.mp huR).1
      exact ⟨a, haA, u, (Finset.mem_inter.mp huI).2, Sym2.eq_swap, Or.inr huI⟩
  have hFB_end : ∀ e ∈ FB, ∃ b ∈ B, ∃ u ∈ A₀ᶜ, e = s(b, u) ∧ (u ∈ B ∨ u ∈ R ∩ A₀ᶜ) := by
    intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨u, huS, b, hbB, rfl⟩
    rcases Finset.mem_union.mp huS with huB | huR
    · exact ⟨b, hbB, u, (Finset.mem_sdiff.mp huB).1, Sym2.eq_swap, Or.inl huB⟩
    · have huI := (Finset.mem_filter.mp huR).1
      exact ⟨b, hbB, u, (Finset.mem_inter.mp huI).2, Sym2.eq_swap, Or.inr huI⟩
  have hlabel_bound : ∀ U ⊆ L,
      (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
        (n : ℝ) / 4 * max 0 (3 - (U.card : ℝ)) + 30 * ε ^ 2 * (n : ℝ) := fun U hU =>
    label_sum_eta_bound_of_matching hs1 hε_pos hCD hCd hCunm hε_eq hε_small hn hℓ7 hℓ100
      hL_sub hD hbal hr_le hΔ_nn hΔ_le_n hmiss_A hmiss_B hL_degA hL_degB
      hEA_sub_FA hEB_sub_FB hFA_sub_G hFB_sub_G hFA_end hFB_end hM_match hFA_unm hFB_unm hU
  have hε_small_Cd : (C_d + 1) * ε ≤ 1 / 1000 := by nlinarith only [hε_small, hCD, hCunm, hε_pos]
  obtain ⟨hneg_eta, hP₀_Delta⟩ := neg_eta_and_P0_bound_of_label hs1 hε_pos hCd hε_eq
    hε_small_Cd hn he_gt hL_sub rfl (Finset.filter_subset _ _) hbal hr_le hP_eta hP₀_eta hlabel_bound
  have hr_lt_rstar : RP.r < rstar := removal_cap_excluded RP hrstar_lt_n hs1 hε_pos hCD hCd hCunm
    hε_eq hε_small hn hℓ7 hℓ100 hrstar_lo hrstar_hi hL_sub rfl hD hbal hΔ_le_n
    hmiss_A hmiss_B hL_degA hL_degB hP_idx hP_cross hEA_sub_FA hEB_sub_FB
    hFA_sub_G hFB_sub_G hFA_end hFB_end hM_match hFA_unm hFB_unm hneg_eta
  have hcap_excl : s * (Δ + Real.sqrt n) ≤ 2 * ε * (remT G A₀ R : ℝ) := by
    have h1 := RP.Delta_le_of_lt_rstar hrstar_lt_n (by linarith only [hs1]) hr_lt_rstar
    have h2 : s * Real.sqrt n ≤ ε * (n : ℝ) := by
      rw [hs_eq]
      calc ε ^ 3 * Real.sqrt n * Real.sqrt n = ε ^ 3 * (Real.sqrt n ^ 2) := by ring
        _ = ε ^ 3 * (n : ℝ) := by rw [hsqn_sq]
        _ ≤ ε * (n : ℝ) := by
          have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε_le_1000, hε_pos]
          have hε3 : ε ^ 3 ≤ ε := by nlinarith only [hε2, hε_pos]
          exact mul_le_mul_of_nonneg_right hε3 (by linarith only [hn_r])
    have hTn : (n : ℝ) ≤ (remT G A₀ R : ℝ) := by
      unfold remT; exact_mod_cast (by omega : n ≤ n + remH G A₀ R + remX G A₀ R)
    have h3 : ε * (n : ℝ) ≤ ε * (remT G A₀ R : ℝ) := mul_le_mul_of_nonneg_left hTn (le_of_lt hε_pos)
    linarith only [h1, h2, h3]
  exact ⟨hε_pos, hε_le_ε₀, hε_eq, hε_small_min, ⟨{
    A₀ := A₀, R := R, L := L, P := P, P₀ := P₀, Δ := Δ, FA := FA, FB := FB, M := M
    hL_sub := hL_sub, hP_eq := rfl, hP₀_eq := rfl, hΔ_nn := hΔ_nn, hD_le := hD
    hmin := hA₀_min, hbal := hbal, hr_le := hr_le, hΔ_le_n := hΔ_le_n
    hmiss_A := hmiss_A, hmiss_B := hmiss_B, hcross_A := hcross_A, hcross_B := hcross_B
    hL_degA := hL_degA, hL_degB := hL_degB, hP_eta := hP_eta, hP_cross := hP_cross
    hP₀_eta := hP₀_eta, hEA_sub_FA := hEA_sub_FA, hEB_sub_FB := hEB_sub_FB
    hFA_sub_G := hFA_sub_G, hFB_sub_G := hFB_sub_G, hFA_end := hFA_end, hFB_end := hFB_end
    hM_match := hM_match, hFA_unm := hFA_unm, hFB_unm := hFB_unm
    hlabel_bound := hlabel_bound, hneg_eta := hneg_eta, hP₀_Delta := hP₀_Delta
    hcap_excl := hcap_excl
  }⟩⟩

end RainbowSevenCycle
