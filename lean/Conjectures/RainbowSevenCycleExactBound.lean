import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleExactHelpers
import Conjectures.RainbowSevenCycleExactSetup
import Conjectures.RainbowSevenCycleExactRemoval
import Conjectures.RainbowSevenCycleExactBoundAux
import Conjectures.RainbowSevenCycleExactBoundParts
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for crossing edges between the cores (`EXACT.md` §5)

Exports:
- `one_sided_crossing_bound` (`EXACT.md` (9))
- `two_sided_crossing_bound` (`EXACT.md` (8))
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-- `EXACT.md` §5 bounded-`M` case (`M ≤ Θ * (T / n)`). -/
private lemma one_sided_crossing_bound_small_M {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm η Θ : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (useActive : Bool)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hΘ_ge : 1000 ≤ Θ)
    (hε_eta : Θ * (C_D + C_d + C_unm + 1) * ε ≤ η / 1000)
    (hT_large : useActive = true → (20 / η) * (n : ℝ) ≤ (remT G D.A₀ D.R : ℝ))
    (hM_le : ∀ a ∈ D.A₀ \ D.R,
      (((if useActive then (D.A₀ᶜ \ D.R).filter (fun b => G.Adj a b ∧ 3 ≤ ((D.A₀ \ D.R).filter (G.Adj b)).card)
         else (D.A₀ᶜ \ D.R).filter (G.Adj a)).card : ℕ) : ℝ) ≤
        Θ * ((remT G D.A₀ D.R : ℝ) / (n : ℝ))) :
    (remX G D.A₀ D.R : ℝ) ≤
      (if useActive then (3 / 2 : ℝ) else 2) * ((missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℝ) +
        ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ + η * (remT G D.A₀ D.R : ℝ) := by
  let A := D.A₀ \ D.R
  let B := D.A₀ᶜ \ D.R
  let Z : Fin n → Finset (Fin n) := fun a =>
    if useActive then B.filter (fun b => G.Adj a b ∧ 3 ≤ (A.filter (G.Adj b)).card)
    else B.filter (G.Adj a)
  let T_r : ℝ := (remT G D.A₀ D.R : ℝ)
  let X_r : ℝ := (remX G D.A₀ D.R : ℝ)
  let HB_r : ℝ := ((missingOn G B).edgeFinset.card : ℝ)
  let γ : ℝ := if useActive then (3 / 2 : ℝ) else 2
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  obtain ⟨_hs_eq, hE_eps, hε_le, hsqn_le_εn, hCds_le, hCds_n, h1_le_εn, hsqn_le_n, hεsqn_le, h12CD⟩ :=
    crossing_scale_bounds hs hε_pos hCD hCd hCunm hε_eq hn hη_pos hη_le hΘ_ge hε_eta
  have hTn : (n : ℝ) ≤ T_r := by
    dsimp only [T_r]; unfold remT; exact_mod_cast (by omega : n ≤ n + remH G D.A₀ D.R + remX G D.A₀ D.R)
  have hXT : X_r ≤ T_r := by
    dsimp only [X_r, T_r]; unfold remT; exact_mod_cast (by omega : remX G D.A₀ D.R ≤ n + remH G D.A₀ D.R + remX G D.A₀ D.R)
  have hHBT : HB_r ≤ T_r := by
    dsimp only [HB_r, T_r]; unfold remT remH
    exact_mod_cast (by omega : (missingOn G B).edgeFinset.card ≤
      n + ((missingOn G A).edgeFinset.card + (missingOn G B).edgeFinset.card) + remX G D.A₀ D.R)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  have hsum_card : D.A₀.card + D.A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (D.A₀.card : ℝ) + (D.A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hA_lo : (n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) ≤ (A.card : ℝ) := by
    have h1 : D.A₀ ⊆ A ∪ D.R := fun v hv => by
      by_cases hvR : v ∈ D.R; exact Finset.mem_union_right _ hvR
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvR⟩)
    have h2 : (D.A₀.card : ℝ) ≤ (A.card : ℝ) + (D.R.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith only [(abs_le.mp D.hbal).1, h2]
  have hB_lo : (n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) ≤ (B.card : ℝ) := by
    have h1 : D.A₀ᶜ ⊆ B ∪ D.R := fun v hv => by
      by_cases hvR : v ∈ D.R; exact Finset.mem_union_right _ hvR
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvR⟩)
    have h2 : (D.A₀ᶜ.card : ℝ) ≤ (B.card : ℝ) + (D.R.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith only [(abs_le.mp D.hbal).2, hsum_r, h2]
  have hB_hi : (B.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans (by linarith only [(abs_le.mp D.hbal).1, hsum_r])
  rcases exists_six_disjoint_or_small_X G hAB (add_nonneg D.hΔ_nn (le_of_lt hsqn_pos))
      D.hcross_A D.hcross_B with ⟨x, y, hxy, _, hyin⟩ | hX_small
  · have hZ_sub : ∀ a ∈ A, Z a ⊆ B.filter (G.Adj a) := fun a _ b hb => by
      dsimp only [Z] at hb
      cases useActive
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact hb
      · simp only [↓reduceIte, Finset.mem_filter] at hb; exact Finset.mem_filter.mpr ⟨hb.1, hb.2.1⟩
    obtain ⟨hX'_le_X, hX_minus_X'⟩ :=
      crossing_Z_loss_le G hAB useActive hη_pos (by linarith only [hTn, hn_pos])
        (by linarith only [hB_hi, hCds_le, hεsqn_le]) hT_large
    let X'_r : ℝ := ∑ a ∈ A, ((Z a).card : ℝ)
    let EA := (inducedOn G A).edgeFinset
    let pairSum : Sym2 (Fin n) → ℝ :=
      Sym2.lift ⟨fun a a' => ((Z a).card : ℝ) + ((Z a').card : ℝ), fun _ _ => add_comm _ _⟩
    have hLHS_ge : ((n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) - 1 - D.Δ) * X'_r ≤
        ∑ e ∈ EA, pairSum e :=
      sum_p_add_over_EA_ge G A (fun a => (Z a).card) hA_lo D.hmiss_A
    have hEA_unm := split_EA_unmatched_and_matched D hCunm Z hZ_sub
    let M_EA := D.M.filter (fun q => q.1 ∈ EA)
    let ExclA := A.filter (fun a => ∃ i : Fin 6, a = x i ∨ ¬ G.Adj a (x i))
    let ExclB := B.filter (fun b => ∃ i : Fin 6, b = y i ∨ ¬ G.Adj b (y i))
    have hExcl_card : ∀ (S : Finset (Fin n)) (u : Fin 6 → Fin n),
        (∀ i, u i ∈ S) → (∀ v ∈ S, (missingDeg G S v : ℝ) ≤ D.Δ) →
        ((S.filter (fun a => ∃ i : Fin 6, a = u i ∨ ¬ G.Adj a (u i))).card : ℝ) ≤ 6 * (1 + D.Δ) := by
      intro S u huS hmissS
      have hsub : S.filter (fun a => ∃ i : Fin 6, a = u i ∨ ¬ G.Adj a (u i)) ⊆
          Finset.univ.biUnion (fun i : Fin 6 =>
            insert (u i) ((S.erase (u i)).filter (fun a => ¬ G.Adj (u i) a))) := by
        intro a ha; rw [Finset.mem_filter] at ha
        rcases ha.2 with ⟨i, rfl | hna⟩
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · by_cases heq : a = u i
          · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, heq ▸ Finset.mem_insert_self _ _⟩
          · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, ha.1⟩, fun h => hna h.symm⟩)⟩
      have h1 : (S.filter (fun a => ∃ i : Fin 6, a = u i ∨ ¬ G.Adj a (u i))).card ≤
          ∑ i : Fin 6, (1 + missingDeg G S (u i)) :=
        ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun i _ => by
            have := Finset.card_insert_le (u i) ((S.erase (u i)).filter (fun a => ¬ G.Adj (u i) a))
            unfold missingDeg; omega)
      have h2 : ((S.filter (fun a => ∃ i : Fin 6, a = u i ∨ ¬ G.Adj a (u i))).card : ℝ) ≤
          ∑ i : Fin 6, (1 + (missingDeg G S (u i) : ℝ)) := by exact_mod_cast h1
      calc _ ≤ ∑ i : Fin 6, (1 + (missingDeg G S (u i) : ℝ)) := h2
        _ ≤ ∑ _i : Fin 6, (1 + D.Δ) := Finset.sum_le_sum fun i _ => by linarith [hmissS (u i) (huS i)]
        _ = 6 * (1 + D.Δ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    have hExclA_card : (ExclA.card : ℝ) ≤ 6 * (1 + D.Δ) := hExcl_card A x (fun i => (hxy i).1) D.hmiss_A
    have hExclB_card : (ExclB.card : ℝ) ≤ 6 * (1 + D.Δ) := hExcl_card B y (fun i => (hxy i).2.1) D.hmiss_B
    let isDisc : Sym2 (Fin n) × Sym2 (Fin n) → Prop :=
      fun q => (∃ a ∈ ExclA, a ∈ q.1) ∨ (∃ v ∈ ExclB ∪ D.R, v ∈ q.2)
    let M_disc := M_EA.filter isDisc
    let M_good := M_EA.filter (fun q => ¬ isDisc q)
    have hM_split : ∑ q ∈ M_EA, pairSum q.1 =
        (∑ q ∈ M_disc, pairSum q.1) + (∑ q ∈ M_good, pairSum q.1) :=
      (Finset.sum_filter_add_sum_filter_not M_EA isDisc (fun q => pairSum q.1)).symm
    have hdisc_bound : ∑ q ∈ M_disc, pairSum q.1 ≤
        2 * Θ * (12 * D.Δ + 12 + (D.R.card : ℝ)) * T_r := by
      let M1 := M_EA.filter (fun q => ∃ a ∈ ExclA, a ∈ q.1)
      let M2 := M_EA.filter (fun q => ∃ v ∈ ExclB ∪ D.R, v ∈ q.2)
      have hsub : M_disc ⊆ M1 ∪ M2 := fun q hq => by
        rw [Finset.mem_filter] at hq
        rcases hq.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq.1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq.1, h2⟩)
      have hM1 : M1.card ≤ ExclA.card * n := by
        have hinj : Set.InjOn Prod.fst (M1 : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
          fun q₁ h1 q₂ h2 hf => D.hM_match.2.1
            (Finset.filter_subset _ _ (Finset.filter_subset _ _ h1))
            (Finset.filter_subset _ _ (Finset.filter_subset _ _ h2)) hf
        rw [← Finset.card_image_of_injOn hinj]
        refine (Finset.card_le_card fun e he => ?_).trans (card_edges_touching_set EA ExclA)
        rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,
          (Finset.mem_filter.mp hq).2⟩
      have hM2 : M2.card ≤ (ExclB ∪ D.R).card * n := by
        have hinj : Set.InjOn Prod.snd (M2 : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
          fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
            (Finset.filter_subset _ _ (Finset.filter_subset _ _ h1))
            (Finset.filter_subset _ _ (Finset.filter_subset _ _ h2)) hs
        rw [← Finset.card_image_of_injOn hinj]
        refine (Finset.card_le_card fun e he => ?_).trans (card_edges_touching_set D.FB (ExclB ∪ D.R))
        rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨(D.hM_match.1 q (Finset.filter_subset _ _ (Finset.filter_subset _ _ hq))).2.1,
            (Finset.mem_filter.mp hq).2⟩
      have hcard_r : (M_disc.card : ℝ) ≤ (12 * D.Δ + 12 + (D.R.card : ℝ)) * (n : ℝ) := by
        have h1 : M_disc.card ≤ ExclA.card * n + (ExclB ∪ D.R).card * n :=
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hM1 hM2)
        have h1_r : (M_disc.card : ℝ) ≤ (ExclA.card : ℝ) * (n : ℝ) + ((ExclB ∪ D.R).card : ℝ) * (n : ℝ) := by
          exact_mod_cast h1
        have h2 : ((ExclB ∪ D.R).card : ℝ) ≤ (ExclB.card : ℝ) + (D.R.card : ℝ) := by
          exact_mod_cast Finset.card_union_le ExclB D.R
        nlinarith only [h1_r, h2, hExclA_card, hExclB_card, hn_pos]
      have hpw : ∀ q ∈ M_disc, pairSum q.1 ≤ 2 * (Θ * (T_r / (n : ℝ))) := fun q hq => by
        have hqEA : q.1 ∈ EA := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        rcases q with ⟨e₁, e₂⟩; dsimp only at hqEA ⊢
        induction e₁ using Sym2.ind with | _ a a' =>
          simp only [pairSum, Sym2.lift_mk]
          linarith only [hM_le a ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.1,
            hM_le a' ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.2]
      calc ∑ q ∈ M_disc, pairSum q.1
          ≤ (M_disc.card : ℝ) * (2 * (Θ * (T_r / (n : ℝ)))) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpw
        _ ≤ ((12 * D.Δ + 12 + (D.R.card : ℝ)) * (n : ℝ)) * (2 * (Θ * (T_r / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard_r
              (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hΘ_ge]) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))))
        _ = 2 * Θ * (12 * D.Δ + 12 + (D.R.card : ℝ)) * ((n : ℝ) * (T_r / (n : ℝ))) := by ring
        _ = 2 * Θ * (12 * D.Δ + 12 + (D.R.card : ℝ)) * T_r := by rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
    let Δn := Nat.floor D.Δ
    have hΔn_le : (Δn : ℝ) ≤ D.Δ := Nat.floor_le D.hΔ_nn
    have hΔ_small : D.Δ ≤ (n : ℝ) / 100 := by nlinarith only [D.hΔ_le_n, h12CD, hn_r]
    have hR_le_n1000 : (D.R.card : ℝ) ≤ (n : ℝ) / 1000 := D.hr_le.trans hεsqn_le
    have hCds_n1000 : C_d * s ≤ (n : ℝ) / 1000 := hCds_le.trans hεsqn_le
    have hR_le_εn : (D.R.card : ℝ) ≤ ε * (n : ℝ) :=
      D.hr_le.trans (mul_le_mul_of_nonneg_left hsqn_le_n (le_of_lt hε_pos))
    have hgood_bound : ∑ q ∈ M_good, pairSum q.1 ≤
        (B.card : ℝ) * HB_r + (D.Δ + Real.sqrt n) * X_r :=
      small_M_good_pairs_bound D hℓ7 Z hZ_sub hxy hyin (Δn := Δn)
        (fun z hz => by
          have h1 : missingDeg G A z ≤ Δn := Nat.le_floor (D.hmiss_A z hz)
          have h2 := missingDeg_add_deg_eq G A hz; dsimp only [A] at h1 h2; omega)
        (fun z hz => by
          have h1 : missingDeg G B z ≤ Δn := Nat.le_floor (D.hmiss_B z hz)
          have h2 := missingDeg_add_deg_eq G B hz; dsimp only [B] at h1 h2; omega)
        (by have : ((2 * Δn + ℓ + 10 : ℕ) : ℝ) < (A.card : ℝ) := by
              push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hA_lo, hCds_n1000, hR_le_n1000, hn_r]
            exact_mod_cast this)
        (by have : ((2 * Δn + ℓ + 10 : ℕ) : ℝ) < (B.card : ℝ) := by
              push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hB_lo, hCds_n1000, hR_le_n1000, hn_r]
            exact_mod_cast this)
        (Finset.filter_subset _ _)
        (fun q hq => by
          have h := (Finset.mem_filter.mp hq).2; dsimp only [isDisc] at h; exact not_or.mp h)
    have hEA_unm' : ∑ e ∈ EA, pairSum e ≤
        4 * C_unm * ε * (n : ℝ) * T_r + ∑ q ∈ M_EA, pairSum q.1 := hEA_unm
    have hX_minus_X'' : X_r - X'_r ≤ (3 / 50 : ℝ) * η * T_r := hX_minus_X'
    have hγ_ge_1 : (1 : ℝ) ≤ γ := by dsimp only [γ]; cases useActive <;> norm_num
    have hT_nn : 0 ≤ T_r := by linarith only [hTn, hn_pos]
    have hdeg_err : (C_d * s + (D.R.card : ℝ) + 1 + D.Δ) * X'_r ≤
        3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
      have hcoeff : 4 + 2 * C_D ≤ 3 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd, hCunm]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε * (n : ℝ) by positivity)
      have h1 : C_d * s + (D.R.card : ℝ) + 1 + D.Δ ≤ 3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) := by
        linarith only [hCds_n, hR_le_εn, h1_le_εn, D.hΔ_le_n, hmul]
      have hX'_nn : 0 ≤ X'_r := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hX'_le_T : X'_r ≤ T_r := hX'_le_X.trans hXT
      exact mul_le_mul h1 hX'_le_T hX'_nn (by positivity)
    have hdisc_err : 2 * Θ * (12 * D.Δ + 12 + (D.R.card : ℝ)) * T_r ≤
        74 * Θ * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
      have hcoeff : 25 + 24 * C_D ≤ 37 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd, hCunm]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε * (n : ℝ) by positivity)
      have h2 : 12 * D.Δ + 12 + (D.R.card : ℝ) ≤ 37 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) := by
        linarith only [D.hΔ_le_n, h1_le_εn, hR_le_εn, hmul]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Θ by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 hT_nn
      linarith only [h4]
    have hovl_err : (D.Δ + Real.sqrt n) * X_r ≤
        3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
      have hcoeff : 2 + 2 * C_D ≤ 3 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd, hCunm]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε * (n : ℝ) by positivity)
      have h1 : D.Δ + Real.sqrt n ≤ 3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) := by
        linarith only [D.hΔ_le_n, hsqn_le_εn, hmul]
      exact mul_le_mul h1 hXT (Nat.cast_nonneg _) (by positivity)
    have hP0_nn : 0 ≤ (n : ℝ) / 2 * (((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ) :=
      mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) D.hΔ_nn)
    have hHB_nn : 0 ≤ HB_r := Nat.cast_nonneg _
    have hmain_mul : (n : ℝ) / 2 * X_r ≤
        (n : ℝ) / 2 * (γ * HB_r + ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ + η * T_r) := by
      have h3 : (B.card : ℝ) * HB_r ≤ (n : ℝ) / 2 * (γ * HB_r) + ε * (n : ℝ) * T_r := by
        have h3a : (B.card : ℝ) * HB_r ≤ ((n : ℝ) / 2 + C_d * s) * HB_r :=
          mul_le_mul_of_nonneg_right hB_hi hHB_nn
        have h3b : (n : ℝ) / 2 * HB_r ≤ (n : ℝ) / 2 * (γ * HB_r) := by
          have := mul_le_mul_of_nonneg_right hγ_ge_1 hHB_nn
          nlinarith only [this, hn_pos]
        have h3c : C_d * s * HB_r ≤ ε * (n : ℝ) * T_r :=
          mul_le_mul hCds_n hHBT hHB_nn (by positivity)
        linarith only [h3a, h3b, h3c]
      have h4 : (n : ℝ) / 2 * (X_r - X'_r) ≤ (3 / 100 : ℝ) * η * (n : ℝ) * T_r := by
        have := mul_le_mul_of_nonneg_left hX_minus_X'' (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
        linarith only [this]
      have h5 : 4 * C_unm * ε * (n : ℝ) * T_r ≤
          4 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
        have hcoeff : 4 * C_unm ≤ 4 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd]
        have hm := mul_le_mul_of_nonneg_right hcoeff
          (mul_nonneg (mul_nonneg (le_of_lt hε_pos) (le_of_lt hn_pos)) hT_nn)
        linarith only [hm]
      have h6 : 74 * Θ * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r +
          10 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r + ε * (n : ℝ) * T_r ≤
          (1 / 10 : ℝ) * η * (n : ℝ) * T_r := by
        have h74 : 74 * Θ * (C_D + C_d + C_unm + 1) * ε =
            74 * (Θ * (C_D + C_d + C_unm + 1) * ε) := by ring
        have h10 : 10 * (C_D + C_d + C_unm + 1) * ε =
            10 * ((C_D + C_d + C_unm + 1) * ε) := by ring
        have hcoeff : 74 * Θ * (C_D + C_d + C_unm + 1) * ε +
            10 * (C_D + C_d + C_unm + 1) * ε + ε ≤ (1 / 10 : ℝ) * η := by
          linarith only [h74, h10, hε_eta, hE_eps, hε_le, hη_pos]
        have hm := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (le_of_lt hn_pos) hT_nn)
        have hexp : 74 * Θ * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r +
            10 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r + ε * (n : ℝ) * T_r =
            (74 * Θ * (C_D + C_d + C_unm + 1) * ε +
            10 * (C_D + C_d + C_unm + 1) * ε + ε) * ((n : ℝ) * T_r) := by ring
        linarith only [hm, hexp]
      have hηnT_nn : 0 ≤ η * (n : ℝ) * T_r :=
        mul_nonneg (mul_nonneg (le_of_lt hη_pos) (le_of_lt hn_pos)) hT_nn
      have hLHS_exp : (n : ℝ) / 2 * X'_r - (C_d * s + (D.R.card : ℝ) + 1 + D.Δ) * X'_r =
          ((n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) - 1 - D.Δ) * X'_r := by ring
      have h4_exp : (n : ℝ) / 2 * X_r - (n : ℝ) / 2 * X'_r = (n : ℝ) / 2 * (X_r - X'_r) := by ring
      have hrhs_exp : (n : ℝ) / 2 * (γ * HB_r + ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ + η * T_r) =
          (n : ℝ) / 2 * (γ * HB_r) + (n : ℝ) / 2 * (((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ) +
          (1 / 2 : ℝ) * (η * (n : ℝ) * T_r) := by ring
      linarith only [hLHS_ge, hLHS_exp, hEA_unm', hM_split, hdisc_bound, hdisc_err, hgood_bound,
        hdeg_err, hovl_err, h3, h4, h4_exp, h5, h6, hP0_nn, hηnT_nn, hrhs_exp]
    exact le_of_mul_le_mul_left hmain_mul (by linarith only [hn_pos])
  · have h1 : D.Δ + Real.sqrt n ≤ s * (D.Δ + Real.sqrt n) := by
      have hnn : 0 ≤ D.Δ + Real.sqrt n := add_nonneg D.hΔ_nn (le_of_lt hsqn_pos)
      nlinarith only [hs, hnn]
    have hX_small' : X_r ≤ 10 * (D.Δ + Real.sqrt n) := hX_small
    have hcap' : s * (D.Δ + Real.sqrt n) ≤ 2 * ε * T_r := D.hcap_excl
    have h2 : X_r ≤ 20 * ε * T_r := by linarith only [hX_small', h1, hcap']
    have hHB_nn : 0 ≤ γ * HB_r := by
      have : 0 ≤ γ := by dsimp only [γ]; cases useActive <;> norm_num
      exact mul_nonneg this (Nat.cast_nonneg _)
    have hP0_nn : 0 ≤ ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ := mul_nonneg (Nat.cast_nonneg _) D.hΔ_nn
    have h20ε : 20 * ε * T_r ≤ η * T_r := by
      have hT_nn : 0 ≤ T_r := by linarith only [hTn, hn_pos]
      nlinarith only [hε_le, hη_pos, hT_nn]
    linarith only [h2, h20ε, hHB_nn, hP0_nn]


/-- `EXACT.md` §5 large-`M` case (`Θ * (T / n) < M`). -/
private lemma one_sided_crossing_bound_large_M {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm η Θ : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (useActive : Bool)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hΘ_def : Θ = (200 / η) ^ 2 + 1000)
    (hε_eta : Θ * (C_D + C_d + C_unm + 1) * ε ≤ η / 1000)
    (hT_large : useActive = true → (20 / η) * (n : ℝ) ≤ (remT G D.A₀ D.R : ℝ))
    (hM_gt_ex : ∃ a ∈ D.A₀ \ D.R,
      Θ * ((remT G D.A₀ D.R : ℝ) / (n : ℝ)) <
        (((if useActive then (D.A₀ᶜ \ D.R).filter (fun b => G.Adj a b ∧ 3 ≤ ((D.A₀ \ D.R).filter (G.Adj b)).card)
           else (D.A₀ᶜ \ D.R).filter (G.Adj a)).card : ℕ) : ℝ)) :
    (remX G D.A₀ D.R : ℝ) ≤
      (if useActive then (3 / 2 : ℝ) else 2) * ((missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℝ) +
        ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ + η * (remT G D.A₀ D.R : ℝ) := by
  let A := D.A₀ \ D.R
  let B := D.A₀ᶜ \ D.R
  let Z : Fin n → Finset (Fin n) := fun a =>
    if useActive then B.filter (fun b => G.Adj a b ∧ 3 ≤ (A.filter (G.Adj b)).card)
    else B.filter (G.Adj a)
  let p : Fin n → ℕ := fun a => (Z a).card
  let T_r : ℝ := (remT G D.A₀ D.R : ℝ)
  let X_r : ℝ := (remX G D.A₀ D.R : ℝ)
  let HB_r : ℝ := ((missingOn G B).edgeFinset.card : ℝ)
  let γ : ℝ := if useActive then (3 / 2 : ℝ) else 2
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hΘ_ge : 1000 ≤ Θ := by rw [hΘ_def]; nlinarith only [sq_nonneg (200 / η)]
  have hΘ_pos : 0 < Θ := by linarith only [hΘ_ge]
  obtain ⟨_hs_eq, hE_eps, hε_le, hsqn_le_εn, hCds_le, hCds_n, h1_le_εn, hsqn_le_n, hεsqn_le, h12CD⟩ :=
    crossing_scale_bounds hs hε_pos hCD hCd hCunm hε_eq hn hη_pos hη_le hΘ_ge hε_eta
  have hinv_sqΘ : 1 / Real.sqrt Θ ≤ η / 200 := by
    have h1 : 200 / η ≤ Real.sqrt Θ := by
      have h2 := Real.sqrt_le_sqrt (show (200 / η) ^ 2 ≤ Θ by rw [hΘ_def]; linarith)
      rwa [Real.sqrt_sq (by positivity)] at h2
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hΘ_pos) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hη_pos)
    have hsimp : (200 / η) * η = 200 := by field_simp
    linarith only [hmul, hsimp]
  have hinv_Θ : 1 / Θ ≤ η / 200 := by
    have h1 : 200 / η ≤ Θ := by
      have h200 : 1 ≤ 200 / η := by rw [le_div_iff₀ hη_pos]; linarith only [hη_le]
      rw [hΘ_def]; nlinarith only [h200]
    rw [div_le_div_iff₀ hΘ_pos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hη_pos)
    have hsimp : (200 / η) * η = 200 := by field_simp
    linarith only [hmul, hsimp]
  have hTn : (n : ℝ) ≤ T_r := by
    dsimp only [T_r]; unfold remT; exact_mod_cast (by omega : n ≤ n + remH G D.A₀ D.R + remX G D.A₀ D.R)
  have hT_pos : 0 < T_r := by linarith only [hTn, hn_pos]
  have hXT : X_r ≤ T_r := by
    dsimp only [X_r, T_r]; unfold remT; exact_mod_cast (by omega : remX G D.A₀ D.R ≤ n + remH G D.A₀ D.R + remX G D.A₀ D.R)
  have hHBT : HB_r ≤ T_r := by
    dsimp only [HB_r, T_r]; unfold remT remH
    exact_mod_cast (by omega : (missingOn G B).edgeFinset.card ≤
      n + ((missingOn G A).edgeFinset.card + (missingOn G B).edgeFinset.card) + remX G D.A₀ D.R)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  have hsum_card : D.A₀.card + D.A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (D.A₀.card : ℝ) + (D.A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hB₀_hi : (D.A₀ᶜ.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s := by linarith only [(abs_le.mp D.hbal).1, hsum_r]
  have hA_lo : (n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) ≤ (A.card : ℝ) := by
    have h1 : D.A₀ ⊆ A ∪ D.R := fun v hv => by
      by_cases hvR : v ∈ D.R; exact Finset.mem_union_right _ hvR
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvR⟩)
    have h2 : (D.A₀.card : ℝ) ≤ (A.card : ℝ) + (D.R.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith only [(abs_le.mp D.hbal).1, h2]
  have hB_lo : (n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) ≤ (B.card : ℝ) := by
    have h1 : D.A₀ᶜ ⊆ B ∪ D.R := fun v hv => by
      by_cases hvR : v ∈ D.R; exact Finset.mem_union_right _ hvR
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvR⟩)
    have h2 : (D.A₀ᶜ.card : ℝ) ≤ (B.card : ℝ) + (D.R.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith only [(abs_le.mp D.hbal).2, hsum_r, h2]
  have hB_hi : (B.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hB₀_hi
  have hZ_sub : ∀ a ∈ A, Z a ⊆ B.filter (G.Adj a) := fun a _ b hb => by
    dsimp only [Z] at hb
    cases useActive
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact hb
    · simp only [↓reduceIte, Finset.mem_filter] at hb; exact Finset.mem_filter.mpr ⟨hb.1, hb.2.1⟩
  have hA_ne : A.Nonempty := by rcases hM_gt_ex with ⟨a, ha, _⟩; exact ⟨a, ha⟩
  obtain ⟨x, hxA, hx_max⟩ := Finset.exists_max_image A p hA_ne
  let M_r : ℝ := (p x : ℝ)
  have hp_le_M : ∀ a ∈ A, (p a : ℝ) ≤ M_r := fun a ha => Nat.cast_le.mpr (hx_max a ha)
  have hM_gt : Θ * (T_r / (n : ℝ)) < M_r := by
    rcases hM_gt_ex with ⟨a, ha, hgt⟩; exact lt_of_lt_of_le hgt (hp_le_M a ha)
  have hM_ge_Θ : Θ ≤ M_r := by
    have h1 : 1 ≤ T_r / (n : ℝ) := (one_le_div hn_pos).mpr hTn
    nlinarith only [hM_gt, h1, hΘ_pos]
  have hM_pos : 0 < M_r := by linarith only [hM_ge_Θ, hΘ_pos]
  have hM_le_cross : M_r ≤ D.Δ + Real.sqrt n :=
    (Nat.cast_le.mpr (Finset.card_le_card (hZ_sub x hxA))).trans (D.hcross_A x hxA)
  have hM_le_2εT : M_r ≤ 2 * ε * T_r := by
    have h1 : D.Δ + Real.sqrt n ≤ s * (D.Δ + Real.sqrt n) := by
      have hnn : 0 ≤ D.Δ + Real.sqrt n := add_nonneg D.hΔ_nn (le_of_lt hsqn_pos)
      nlinarith only [hs, hnn]
    linarith only [hM_le_cross, h1, D.hcap_excl]
  let Y := Z x
  have hY_sub : Y ⊆ B := fun y hy => (Finset.mem_filter.mp (hZ_sub x hxA hy)).1
  have hY_card_ge3 : 3 ≤ Y.card := by
    have : (3 : ℝ) ≤ (Y.card : ℝ) := by change (3 : ℝ) ≤ M_r; linarith only [hM_ge_Θ, hΘ_ge]
    exact_mod_cast this
  let W := B.filter (fun b => ¬ (3 ≤ (A.filter (G.Adj b)).card) ∧ (Y.filter (G.Adj b)).card ≤ 2)
  have hdisj_WY : useActive = true → Disjoint W Y := fun hact =>
    Finset.disjoint_left.mpr fun b hbW hbY => by
      have h1 := (Finset.mem_filter.mp hbW).2.1
      dsimp only [Y, Z] at hbY; simp only [hact, ↓reduceIte, Finset.mem_filter] at hbY
      exact h1 hbY.2.2
  let hY_cnt : Fin n → ℕ := fun b => ((Y.erase b).filter (fun y => ¬ G.Adj b y)).card
  have hhY_ge : ∀ b ∈ W, M_r - 3 ≤ (hY_cnt b : ℝ) := fun b hbW => by
    have h1 : (Y.erase b).card = ((Y.erase b).filter (G.Adj b)).card + hY_cnt b := by
      dsimp only [hY_cnt]
      have hu : (Y.erase b).filter (G.Adj b) ∪ (Y.erase b).filter (fun y => ¬ G.Adj b y) = Y.erase b := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint ((Y.erase b).filter (G.Adj b)) ((Y.erase b).filter (fun y => ¬ G.Adj b y)) :=
        Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      calc (Y.erase b).card
          = ((Y.erase b).filter (G.Adj b) ∪ (Y.erase b).filter (fun y => ¬ G.Adj b y)).card :=
            congrArg Finset.card hu.symm
        _ = ((Y.erase b).filter (G.Adj b)).card + ((Y.erase b).filter (fun y => ¬ G.Adj b y)).card :=
            Finset.card_union_of_disjoint hd
    have h2 : ((Y.erase b).filter (G.Adj b)).card ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset b Y))).trans
        (Finset.mem_filter.mp hbW).2.2
    have h3 : Y.card ≤ (Y.erase b).card + 1 := by
      by_cases hbY : b ∈ Y
      · rw [Finset.card_erase_of_mem hbY]; have := Finset.card_pos.mpr ⟨b, hbY⟩; omega
      · rw [Finset.erase_eq_of_notMem hbY]; omega
    have h4_r : M_r ≤ (hY_cnt b : ℝ) + 3 := by
      dsimp only [M_r, p, Y]; exact_mod_cast (by omega : Y.card ≤ hY_cnt b + 3)
    linarith only [h4_r]
  have hW_card : (W.card : ℝ) ≤ 4 * T_r / M_r := by
    have hsum_hY : ∑ b ∈ W, (hY_cnt b : ℝ) ≤ 2 * T_r := by
      have h2 : ∑ b ∈ W, hY_cnt b ≤ ∑ b ∈ B, missingDeg G B b :=
        (Finset.sum_le_sum fun b _ =>
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase b hY_sub))).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      rw [sum_missingDeg G B] at h2
      have h2_r : ∑ b ∈ W, (hY_cnt b : ℝ) ≤ 2 * HB_r := by dsimp only [HB_r]; exact_mod_cast h2
      linarith only [h2_r, hHBT]
    have hsum_lo : (W.card : ℝ) * (M_r / 2) ≤ ∑ b ∈ W, (hY_cnt b : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun b hb => by linarith only [hhY_ge b hb, hM_ge_Θ, hΘ_ge]
    rw [le_div_iff₀ hM_pos]; linarith only [hsum_lo, hsum_hY]
  have hP0_card : ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) ≤ 6 * T_r / M_r := by
    have h1 : ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) ≤ (D.P₀.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    have hP0_R : (D.P₀.card : ℝ) ≤ (D.R.card : ℝ) := by
      have hsub : D.P₀ ⊆ D.R := by
        rw [D.hP₀_eq]; exact (Finset.filter_subset _ _).trans (D.hP_eq ▸ Finset.sdiff_subset)
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hP0_sqn : (D.P₀.card : ℝ) * Real.sqrt n ≤ T_r := by
      have h2 : (D.R.card : ℝ) * Real.sqrt n ≤ ε * (n : ℝ) := by
        calc (D.R.card : ℝ) * Real.sqrt n ≤ ε * Real.sqrt n * Real.sqrt n :=
              mul_le_mul_of_nonneg_right D.hr_le (le_of_lt hsqn_pos)
          _ = ε * (Real.sqrt n ^ 2) := by ring
          _ = ε * (n : ℝ) := by rw [hsqn_sq]
      have h3 := mul_le_mul_of_nonneg_right hP0_R (le_of_lt hsqn_pos)
      have h4 : ε * (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hε_le, hη_le, hn_pos]
      linarith only [h3, h2, h4, hTn]
    have hmul : (D.P₀.card : ℝ) * M_r ≤ 6 * T_r := by
      have h2 := mul_le_mul_of_nonneg_left hM_le_cross (Nat.cast_nonneg (α := ℝ) D.P₀.card)
      linarith only [h2, D.hP₀_Delta, hP0_sqn]
    rw [le_div_iff₀ hM_pos]
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
    linarith only [hm, hmul]
  -- Step 1: lower bound (10) & split unmatched vs matched
  obtain ⟨hX'_le_X, hX_minus_X'⟩ :=
    crossing_Z_loss_le G hAB useActive hη_pos (le_of_lt hT_pos)
      (by linarith only [hB_hi, hCds_le, hεsqn_le]) hT_large
  let X'_r : ℝ := ∑ a ∈ A, (p a : ℝ)
  let EA := (inducedOn G A).edgeFinset
  let pairSum : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => (p a : ℝ) + (p a' : ℝ), fun _ _ => add_comm _ _⟩
  have hX_minus_X'' : X_r - X'_r ≤ (3 / 50 : ℝ) * η * T_r := hX_minus_X'
  have hLHS_ge : ((n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) - 1 - D.Δ) * X'_r ≤
      ∑ e ∈ EA, pairSum e := sum_p_add_over_EA_ge G A p hA_lo D.hmiss_A
  -- Step 2: Partition `M_EA` into `M_bad = M_P0 ∪ M_W`, `M_R`, `M_int = M_int_x ∪ M_int_nx`
  let M_EA := D.M.filter (fun q => q.1 ∈ EA)
  have hEA_unm : ∑ e ∈ EA, pairSum e ≤
      4 * C_unm * ε * (n : ℝ) * T_r + ∑ q ∈ M_EA, pairSum q.1 :=
    split_EA_unmatched_and_matched D hCunm Z hZ_sub
  let P0B := D.P₀ ∩ D.A₀ᶜ
  let M_P0 := M_EA.filter (fun q => ∃ u ∈ P0B, u ∈ q.2)
  let M_W := M_EA.filter (fun q => (¬ ∃ u ∈ P0B, u ∈ q.2) ∧ (∃ b ∈ W, b ∈ q.2))
  let M_bad := M_EA.filter (fun q => (∃ u ∈ P0B, u ∈ q.2) ∨ (∃ b ∈ W, b ∈ q.2))
  let M_rem := M_EA.filter (fun q => ¬ ((∃ u ∈ P0B, u ∈ q.2) ∨ (∃ b ∈ W, b ∈ q.2)))
  let M_R := M_rem.filter (fun q => ∃ u ∈ D.R, u ∈ q.2)
  let M_int := M_rem.filter (fun q => ¬ ∃ u ∈ D.R, u ∈ q.2)
  let M_int_x := M_int.filter (fun q => x ∈ q.1)
  let M_int_nx := M_int.filter (fun q => x ∉ q.1)
  have hM_part : ∑ q ∈ M_EA, pairSum q.1 =
      (∑ q ∈ M_bad, pairSum q.1) + (∑ q ∈ M_R, pairSum q.1) +
      (∑ q ∈ M_int_x, pairSum q.1) + (∑ q ∈ M_int_nx, pairSum q.1) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not M_EA
      (fun q => (∃ u ∈ P0B, u ∈ q.2) ∨ (∃ b ∈ W, b ∈ q.2)) (fun q => pairSum q.1)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not M_rem
      (fun q => ∃ u ∈ D.R, u ∈ q.2) (fun q => pairSum q.1)).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not M_int
      (fun q => x ∈ q.1) (fun q => pairSum q.1)).symm
    linarith only [h1, h2, h3]
  -- Step 3: `M_bad` bounds (`min`, `M_P0`, `M_W`)
  let fmin : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => min (p a : ℝ) (p a' : ℝ), fun _ _ => min_comm _ _⟩
  let fmax : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => max (p a : ℝ) (p a' : ℝ), fun _ _ => max_comm _ _⟩
  have hbad_eq : ∑ q ∈ M_bad, pairSum q.1 =
      (∑ q ∈ M_bad, fmin q.1) + (∑ q ∈ M_P0, fmax q.1) + (∑ q ∈ M_W, fmax q.1) := by
    have hpw : ∀ q ∈ M_bad, pairSum q.1 = fmin q.1 + fmax q.1 := fun q _ => by
      induction q.1 using Sym2.ind with | _ a a' =>
        simp only [pairSum, fmin, fmax, Sym2.lift_mk]; linarith only [min_add_max (p a : ℝ) (p a' : ℝ)]
    have hsplit : M_bad = M_P0 ∪ M_W := by
      ext q; simp only [M_bad, M_P0, M_W, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hq, h1 | h2⟩
        · exact Or.inl ⟨hq, h1⟩
        · by_cases h1 : ∃ u ∈ P0B, u ∈ q.2
          · exact Or.inl ⟨hq, h1⟩
          · exact Or.inr ⟨hq, h1, h2⟩
      · rintro (⟨hq, h1⟩ | ⟨hq, _, h2⟩)
        · exact ⟨hq, Or.inl h1⟩
        · exact ⟨hq, Or.inr h2⟩
    have hdisj : Disjoint M_P0 M_W :=
      Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hfmax_split : ∑ q ∈ M_bad, fmax q.1 =
        (∑ q ∈ M_P0, fmax q.1) + (∑ q ∈ M_W, fmax q.1) := by
      rw [hsplit, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hpw, Finset.sum_add_distrib, hfmax_split, add_assoc]
  have hMbad_card : (M_bad.card : ℝ) ≤ 10 * (n : ℝ) * T_r / M_r := by
    have hinj : Set.InjOn Prod.snd (M_bad : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
        (Finset.filter_subset _ _ (Finset.filter_subset _ _ h1))
        (Finset.filter_subset _ _ (Finset.filter_subset _ _ h2)) hs
    have h1 : M_bad.card ≤ (P0B ∪ W).card * n := by
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card fun e he => ?_).trans (card_edges_touching_set D.FB (P0B ∪ W))
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      refine Finset.mem_filter.mpr
        ⟨(D.hM_match.1 q (Finset.filter_subset _ _ (Finset.filter_subset _ _ hq))).2.1, ?_⟩
      rcases (Finset.mem_filter.mp hq).2 with ⟨u, hu, hue⟩ | ⟨b, hb, hbe⟩
      · exact ⟨u, Finset.mem_union_left _ hu, hue⟩
      · exact ⟨b, Finset.mem_union_right _ hb, hbe⟩
    have h1_r : (M_bad.card : ℝ) ≤ ((P0B ∪ W).card : ℝ) * (n : ℝ) := by exact_mod_cast h1
    have h3 : ((P0B ∪ W).card : ℝ) ≤ (P0B.card : ℝ) + (W.card : ℝ) := by
      exact_mod_cast Finset.card_union_le P0B W
    have hsum_pw : (P0B.card : ℝ) + (W.card : ℝ) ≤ 10 * T_r / M_r := by
      have : 6 * T_r / M_r + 4 * T_r / M_r = 10 * T_r / M_r := by ring
      linarith only [hP0_card, hW_card, this]
    calc (M_bad.card : ℝ) ≤ ((P0B.card : ℝ) + (W.card : ℝ)) * (n : ℝ) :=
          h1_r.trans (mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos))
      _ ≤ (10 * T_r / M_r) * (n : ℝ) := mul_le_mul_of_nonneg_right hsum_pw (le_of_lt hn_pos)
      _ = 10 * (n : ℝ) * T_r / M_r := by ring
  have hbad_min : ∑ q ∈ M_bad, fmin q.1 ≤ (11 / Real.sqrt Θ) * (n : ℝ) * T_r :=
    large_M_small_summands_bound G A p M_bad
      (fun q hq => (Finset.mem_filter.mp (Finset.filter_subset _ _ hq)).2)
      (fun q₁ h1 q₂ h2 hf => D.hM_match.2.1
        (Finset.filter_subset _ _ (Finset.filter_subset _ _ h1))
        (Finset.filter_subset _ _ (Finset.filter_subset _ _ h2)) hf)
      hM_pos hT_pos hΘ_pos hn_pos hM_gt (hX'_le_X.trans hXT) hMbad_card
  have hbad_P0 : ∑ q ∈ M_P0, fmax q.1 ≤
      (n : ℝ) / 2 * ((P0B.card : ℝ) * D.Δ) + 7 * ε * (n : ℝ) * T_r :=
    large_M_bad_P0_bound D Z hM_pos hM_le_cross hp_le_M hn_pos hsqn_sq
      hCds_le hsqn_le_εn hB_hi hTn (by linarith only [hε_le, hη_le]) (Finset.filter_subset _ _)
      (fun q hq => (Finset.mem_filter.mp hq).2)
  have hbad_W : ∑ q ∈ M_W, fmax q.1 ≤
      (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, (hY_cnt b : ℝ)) + (12 / Θ) * (n : ℝ) * T_r :=
    large_M_bad_W_bound D Z W Y x hΘ_pos hM_ge_Θ hp_le_M hhY_ge hW_card
      (Finset.filter_subset _ _) (fun q hq => (Finset.mem_filter.mp hq).2.2)
  -- Step 4: `M_R`, `M_int_x`, `M_int_nx` (`dropPair` + `keptPair`)
  let Δn := Nat.floor D.Δ
  have hΔn_le : (Δn : ℝ) ≤ D.Δ := Nat.floor_le D.hΔ_nn
  have hΔ_small : D.Δ ≤ (n : ℝ) / 100 := by nlinarith only [D.hΔ_le_n, h12CD, hn_r]
  have hR_le_n1000 : (D.R.card : ℝ) ≤ (n : ℝ) / 1000 := D.hr_le.trans hεsqn_le
  have hCds_n1000 : C_d * s ≤ (n : ℝ) / 1000 := hCds_le.trans hεsqn_le
  have hR_le_εn : (D.R.card : ℝ) ≤ ε * (n : ℝ) :=
    D.hr_le.trans (mul_le_mul_of_nonneg_left hsqn_le_n (le_of_lt hε_pos))
  have hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have h1 : missingDeg G A z ≤ Δn := Nat.le_floor (D.hmiss_A z hz)
    have h2 := missingDeg_add_deg_eq G A hz; omega
  have hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have h1 : missingDeg G B z ≤ Δn := Nat.le_floor (D.hmiss_B z hz)
    have h2 := missingDeg_add_deg_eq G B hz; omega
  have hsizeA : 2 * Δn + ℓ + 10 < A.card := by
    have : ((2 * Δn + ℓ + 10 : ℕ) : ℝ) < (A.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hA_lo, hCds_n1000, hR_le_n1000, hn_r]
    exact_mod_cast this
  have hsizeB : 2 * Δn + ℓ + 10 < B.card := by
    have : ((2 * Δn + ℓ + 10 : ℕ) : ℝ) < (B.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hB_lo, hCds_n1000, hR_le_n1000, hn_r]
    exact_mod_cast this
  let ovl : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ), fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩
  have hMR_bound : ∑ q ∈ M_R, pairSum q.1 ≤ 2 * ε * (n : ℝ) * T_r + ∑ q ∈ M_R, ovl q.1 :=
    large_M_MR_bound D hℓ7 Z x hZ_sub hR_le_εn hdenseA hsizeA
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq h => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (Or.inl h))
  have hMint_x_bound : ∑ q ∈ M_int_x, pairSum q.1 ≤ 4 * ε * (n : ℝ) * T_r := by
    have hsub_x : M_int_x ⊆ M_EA :=
      (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hinj : Set.InjOn Prod.fst (M_int_x : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hf => D.hM_match.2.1
        (Finset.filter_subset _ _ (hsub_x h1)) (Finset.filter_subset _ _ (hsub_x h2)) hf
    have hcard : M_int_x.card ≤ n := by
      rw [← Finset.card_image_of_injOn hinj]
      have himg_sub : M_int_x.image Prod.fst ⊆ (Finset.univ : Finset (Fin n)).image (fun a => s(x, a)) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨e₁, e₂⟩, hq, rfl⟩
        have hxq := (Finset.mem_filter.mp hq).2
        dsimp only at hxq ⊢
        induction e₁ using Sym2.ind with | _ a a' =>
          rw [Sym2.mem_iff] at hxq; rcases hxq with rfl | rfl
          · exact Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Sym2.eq_swap⟩
      exact (Finset.card_le_card himg_sub).trans (Finset.card_image_le.trans (by simp [Fintype.card_fin]))
    have hpw : ∀ q ∈ M_int_x, pairSum q.1 ≤ 2 * M_r := fun q hq => by
      have hqEA := (Finset.mem_filter.mp (hsub_x hq)).2
      rcases q with ⟨e₁, e₂⟩; dsimp only at hqEA ⊢
      induction e₁ using Sym2.ind with | _ a a' =>
        simp only [pairSum, Sym2.lift_mk]
        linarith only [hp_le_M a ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.1,
          hp_le_M a' ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.2]
    have hcr : (M_int_x.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    calc ∑ q ∈ M_int_x, pairSum q.1
        ≤ (M_int_x.card : ℝ) * (2 * M_r) := by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpw
      _ ≤ (n : ℝ) * (2 * (2 * ε * T_r)) :=
          mul_le_mul hcr (by linarith only [hM_le_2εT])
            (mul_nonneg (by norm_num) (le_of_lt hM_pos)) (le_of_lt hn_pos)
      _ = 4 * ε * (n : ℝ) * T_r := by ring
  let keptPair : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => (if G.Adj a' x then (p a : ℝ) else 0) + (if G.Adj a x then (p a' : ℝ) else 0),
      fun _ _ => add_comm _ _⟩
  let dropPair : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => (if ¬ G.Adj a' x then (p a : ℝ) else 0) + (if ¬ G.Adj a x then (p a' : ℝ) else 0),
      fun _ _ => add_comm _ _⟩
  have hMint_nx_split : ∑ q ∈ M_int_nx, pairSum q.1 =
      (∑ q ∈ M_int_nx, keptPair q.1) + (∑ q ∈ M_int_nx, dropPair q.1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
    induction q.1 using Sym2.ind with | _ a a' =>
      simp only [pairSum, keptPair, dropPair, Sym2.lift_mk]
      by_cases h1 : G.Adj a' x <;> by_cases h2 : G.Adj a x <;> simp [h1, h2, add_comm]
  have hsub_nx : M_int_nx ⊆ M_EA :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hdrop_bound : ∑ q ∈ M_int_nx, dropPair q.1 ≤ D.Δ * T_r := by
    have hinj : Set.InjOn Prod.fst (M_int_nx : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hf => D.hM_match.2.1
        (Finset.filter_subset _ _ (hsub_nx h1)) (Finset.filter_subset _ _ (hsub_nx h2)) hf
    have himg : M_int_nx.image Prod.fst ⊆ EA.filter (fun e => x ∉ e) := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hsub_nx hq)).2, (Finset.mem_filter.mp hq).2⟩
    rw [← Finset.sum_image hinj]
    have h1 : ∑ e ∈ M_int_nx.image Prod.fst, dropPair e ≤ ∑ e ∈ EA.filter (fun e => x ∉ e), dropPair e :=
      Finset.sum_le_sum_of_subset_of_nonneg himg fun e _ _ => by
        induction e using Sym2.ind with | _ a a' =>
          simp only [dropPair, Sym2.lift_mk]
          exact add_nonneg (by split_ifs <;> first | exact Nat.cast_nonneg _ | exact le_rfl)
            (by split_ifs <;> first | exact Nat.cast_nonneg _ | exact le_rfl)
    have h2 : ∑ e ∈ EA.filter (fun e => x ∉ e), dropPair e ≤ (missingDeg G A x : ℝ) * X'_r :=
      large_M_drop_nonadj_bound G A p x
    have hX'_nn : 0 ≤ X'_r := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h3 : (missingDeg G A x : ℝ) * X'_r ≤ D.Δ * T_r :=
      mul_le_mul (D.hmiss_A x hxA) (hX'_le_X.trans hXT) hX'_nn D.hΔ_nn
    linarith only [h1, h2, h3]
  have hkept_bound : ∑ q ∈ M_int_nx, keptPair q.1 ≤
      (D.A₀ᶜ.card : ℝ) * ((1 / 2 : ℝ) * ∑ b ∈ B \ W, (missingDeg G B b : ℝ)) +
      ∑ q ∈ M_int_nx, ovl q.1 :=
    large_M_kept_bound D hℓ7 Z x W hxA hZ_sub hY_card_ge3 rfl hdenseA hdenseB
      hsizeA hsizeB hsub_nx
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
      (fun q hq h => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2 (Or.inr h))
  -- Step 5: Combine overlaps & apply missing-pair double counting `sum_hY_and_half_h_le`
  have hovl_total : (∑ q ∈ M_R, ovl q.1) + (∑ q ∈ M_int_nx, ovl q.1) ≤
      (D.Δ + Real.sqrt n) * X_r := by
    have hdisj : Disjoint M_R M_int_nx :=
      Finset.disjoint_left.mpr fun q h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.sum_union hdisj]
    let S := M_R ∪ M_int_nx
    have hsub_u : S ⊆ M_EA :=
      Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hsub_nx
    have hinj : Set.InjOn Prod.fst (S : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hf => D.hM_match.2.1
        (Finset.filter_subset _ _ (hsub_u h1)) (Finset.filter_subset _ _ (hsub_u h2)) hf
    have himg : S.image Prod.fst ⊆ EA := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.mp (hsub_u hq)).2
    change ∑ q ∈ S, ovl q.1 ≤ (D.Δ + Real.sqrt n) * X_r
    rw [← Finset.sum_image hinj]
    calc ∑ e ∈ S.image Prod.fst, ovl e
        ≤ ∑ e ∈ EA, ovl e :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun e _ _ => by
            induction e using Sym2.ind with | _ a a' => simp only [ovl, Sym2.lift_mk]; exact Nat.cast_nonneg _
      _ ≤ (D.Δ + Real.sqrt n) * X_r := sum_overlap_Z_le G hAB Z hZ_sub D.hcross_B
  have hdbl : (1 / 2 : ℝ) * (∑ b ∈ B \ W, (missingDeg G B b : ℝ)) +
      (∑ b ∈ W, (hY_cnt b : ℝ)) ≤ γ * HB_r :=
    sum_hY_and_half_h_le G B W Y (Finset.filter_subset _ _) hY_sub useActive hdisj_WY
  have hB0_charge : (D.A₀ᶜ.card : ℝ) * ((1 / 2 : ℝ) * ∑ b ∈ B \ W, (missingDeg G B b : ℝ)) +
      (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, (hY_cnt b : ℝ)) ≤
      (n : ℝ) / 2 * (γ * HB_r) + 2 * ε * (n : ℝ) * T_r := by
    have h1 : (D.A₀ᶜ.card : ℝ) * ((1 / 2 : ℝ) * ∑ b ∈ B \ W, (missingDeg G B b : ℝ)) +
        (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, (hY_cnt b : ℝ)) ≤ (D.A₀ᶜ.card : ℝ) * (γ * HB_r) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hdbl (Nat.cast_nonneg _)
    have hγ_le2 : γ ≤ 2 := by dsimp only [γ]; cases useActive <;> norm_num
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; cases useActive <;> norm_num
    have hγHB_nn : 0 ≤ γ * HB_r := mul_nonneg hγ_nn (Nat.cast_nonneg _)
    have hγHB_le : γ * HB_r ≤ 2 * T_r :=
      mul_le_mul hγ_le2 hHBT (Nat.cast_nonneg _) (by norm_num)
    have h2 : C_d * s * (γ * HB_r) ≤ 2 * ε * (n : ℝ) * T_r := by
      have hm := mul_le_mul hCds_n hγHB_le hγHB_nn (by positivity)
      linarith only [hm]
    have h3 : (D.A₀ᶜ.card : ℝ) * (γ * HB_r) ≤ ((n : ℝ) / 2 + C_d * s) * (γ * HB_r) :=
      mul_le_mul_of_nonneg_right hB₀_hi hγHB_nn
    linarith only [h1, h3, h2]
  have hdeg_err : (C_d * s + (D.R.card : ℝ) + 1 + D.Δ) * X'_r ≤
      3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
    have hcoeff : 4 + 2 * C_D ≤ 3 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd, hCunm]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε * (n : ℝ) by positivity)
    have h1 : C_d * s + (D.R.card : ℝ) + 1 + D.Δ ≤ 3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) := by
      linarith only [hCds_n, hR_le_εn, h1_le_εn, D.hΔ_le_n, hmul]
    have hX'_nn : 0 ≤ X'_r := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact mul_le_mul h1 (hX'_le_X.trans hXT) hX'_nn (by positivity)
  have hovl_err : (D.Δ + Real.sqrt n) * X_r ≤ 3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
    have hcoeff : 2 + 2 * C_D ≤ 3 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd, hCunm]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε * (n : ℝ) by positivity)
    have h1 : D.Δ + Real.sqrt n ≤ 3 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) := by
      linarith only [D.hΔ_le_n, hsqn_le_εn, hmul]
    exact mul_le_mul h1 hXT (Nat.cast_nonneg _) (by positivity)
  have hdrop_err : D.Δ * T_r ≤ 2 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
    have hcoeff : 1 + 2 * C_D ≤ 2 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd, hCunm]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε * (n : ℝ) by positivity)
    have h1 : D.Δ ≤ 2 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) := by linarith only [D.hΔ_le_n, hmul]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hT_pos)
  have hmain_mul : (n : ℝ) / 2 * X_r ≤
      (n : ℝ) / 2 * (γ * HB_r + ((P0B.card : ℝ) * D.Δ) + η * T_r) := by
    have hX_split : (n : ℝ) / 2 * (X_r - X'_r) ≤ (3 / 100 : ℝ) * η * (n : ℝ) * T_r := by
      have := mul_le_mul_of_nonneg_left hX_minus_X'' (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
      linarith only [this]
    have h11 : (11 / Real.sqrt Θ) * (n : ℝ) * T_r ≤ (11 / 200 : ℝ) * η * (n : ℝ) * T_r := by
      have hc : 11 / Real.sqrt Θ ≤ 11 / 200 * η := by
        have : 11 / Real.sqrt Θ = 11 * (1 / Real.sqrt Θ) := by ring
        linarith only [this, hinv_sqΘ]
      have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg (le_of_lt hn_pos) (le_of_lt hT_pos))
      linarith only [hm]
    have h12 : (12 / Θ) * (n : ℝ) * T_r ≤ (12 / 200 : ℝ) * η * (n : ℝ) * T_r := by
      have hc : 12 / Θ ≤ 12 / 200 * η := by
        have : 12 / Θ = 12 * (1 / Θ) := by ring
        linarith only [this, hinv_Θ]
      have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg (le_of_lt hn_pos) (le_of_lt hT_pos))
      linarith only [hm]
    have h4u : 4 * C_unm * ε * (n : ℝ) * T_r ≤
        4 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r := by
      have hcoeff : 4 * C_unm ≤ 4 * (C_D + C_d + C_unm + 1) := by linarith only [hCD, hCd]
      have hm := mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (mul_nonneg (le_of_lt hε_pos) (le_of_lt hn_pos)) (le_of_lt hT_pos))
      linarith only [hm]
    have heps_tot : 12 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r + 15 * ε * (n : ℝ) * T_r ≤
        (1 / 10 : ℝ) * η * (n : ℝ) * T_r := by
      have h12E : 12 * (C_D + C_d + C_unm + 1) * ε =
          12 * ((C_D + C_d + C_unm + 1) * ε) := by ring
      have hcoeff : 12 * (C_D + C_d + C_unm + 1) * ε + 15 * ε ≤ (1 / 10 : ℝ) * η := by
        linarith only [h12E, hE_eps, hε_le, hη_pos]
      have hm := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (le_of_lt hn_pos) (le_of_lt hT_pos))
      have hexp : 12 * (C_D + C_d + C_unm + 1) * ε * (n : ℝ) * T_r + 15 * ε * (n : ℝ) * T_r =
          (12 * (C_D + C_d + C_unm + 1) * ε + 15 * ε) * ((n : ℝ) * T_r) := by ring
      linarith only [hm, hexp]
    have hηnT_nn : 0 ≤ η * (n : ℝ) * T_r :=
      mul_nonneg (mul_nonneg (le_of_lt hη_pos) (le_of_lt hn_pos)) (le_of_lt hT_pos)
    have hLHS_exp : (n : ℝ) / 2 * X'_r - (C_d * s + (D.R.card : ℝ) + 1 + D.Δ) * X'_r =
        ((n : ℝ) / 2 - C_d * s - (D.R.card : ℝ) - 1 - D.Δ) * X'_r := by ring
    have hX_exp : (n : ℝ) / 2 * X_r - (n : ℝ) / 2 * X'_r = (n : ℝ) / 2 * (X_r - X'_r) := by ring
    have hrhs_exp : (n : ℝ) / 2 * (γ * HB_r + ((P0B.card : ℝ) * D.Δ) + η * T_r) =
        (n : ℝ) / 2 * (γ * HB_r) + (n : ℝ) / 2 * ((P0B.card : ℝ) * D.Δ) +
        (1 / 2 : ℝ) * (η * (n : ℝ) * T_r) := by ring
    linarith only [hLHS_ge, hLHS_exp, hEA_unm, hM_part, hbad_eq, hbad_min, hbad_P0, hbad_W,
      hMR_bound, hMint_x_bound, hMint_nx_split, hdrop_bound, hkept_bound, hovl_total,
      hB0_charge, hdeg_err, hovl_err, hdrop_err, hX_split, hX_exp, h11, h12, h4u, heps_tot,
      hηnT_nn, hrhs_exp]
  exact le_of_mul_le_mul_left hmain_mul (by linarith only [hn_pos])

/-- `EXACT.md` §5 one-sided crossing bound (9):
`X ≤ γ H_B + |P₀ ∩ B₀| Δ + η T` where `γ = 3/2` if `useActive = true` (`T ≥ (20 / η) n`)
and `γ = 2` if `useActive = false`. -/
theorem one_sided_crossing_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm η : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (useActive : Bool)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hε_eta : ((200 / η) ^ 2 + 1000) * (C_D + C_d + C_unm + 1) * ε ≤ η / 1000)
    (hT_large : useActive = true → (20 / η) * (n : ℝ) ≤ (remT G D.A₀ D.R : ℝ)) :
    (remX G D.A₀ D.R : ℝ) ≤
      (if useActive then (3 / 2 : ℝ) else 2) * ((missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℝ) +
        ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ + η * (remT G D.A₀ D.R : ℝ) := by
  let Θ : ℝ := (200 / η) ^ 2 + 1000
  have hΘ_ge : 1000 ≤ Θ := by dsimp only [Θ]; nlinarith [sq_nonneg (200 / η)]
  by_cases hsmall : ∀ a ∈ D.A₀ \ D.R,
      (((if useActive then (D.A₀ᶜ \ D.R).filter (fun b => G.Adj a b ∧ 3 ≤ ((D.A₀ \ D.R).filter (G.Adj b)).card)
         else (D.A₀ᶜ \ D.R).filter (G.Adj a)).card : ℕ) : ℝ) ≤
        Θ * ((remT G D.A₀ D.R : ℝ) / (n : ℝ))
  · exact one_sided_crossing_bound_small_M D useActive hs hε_pos hCD hCd hCunm hε_eq hn hℓ7 hℓn
      hη_pos hη_le hΘ_ge hε_eta hT_large hsmall
  · push Not at hsmall
    exact one_sided_crossing_bound_large_M D useActive hs hε_pos hCD hCd hCunm hε_eq hn hℓ7 hℓn
      hη_pos hη_le rfl hε_eta hT_large hsmall

/-- `EXACT.md` §5 two-sided crossing bound (8):
`X ≤ (γ / 2) H + (1 / 2) |P₀| Δ + η T` where `γ / 2 = 3/4` if `useActive = true`
(`T ≥ (20 / η) n`) and `γ / 2 = 1` if `useActive = false`. -/
theorem two_sided_crossing_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm η : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (useActive : Bool)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hε_eta : ((200 / η) ^ 2 + 1000) * (C_D + C_d + C_unm + 1) * ε ≤ η / 1000)
    (hT_large : useActive = true → (20 / η) * (n : ℝ) ≤ (remT G D.A₀ D.R : ℝ)) :
    (remX G D.A₀ D.R : ℝ) ≤
      (if useActive then (3 / 4 : ℝ) else 1) * (remH G D.A₀ D.R : ℝ) +
        (1 / 2 : ℝ) * (D.P₀.card : ℝ) * D.Δ + η * (remT G D.A₀ D.R : ℝ) := by
  have h1 := one_sided_crossing_bound D useActive hs hε_pos hCD hCd hCunm hε_eq hn hℓ7 hℓn
    hη_pos hη_le hε_eta hT_large
  have h2 := one_sided_crossing_bound D.symm useActive hs hε_pos hCD hCd hCunm hε_eq hn hℓ7 hℓn
    hη_pos hη_le hε_eta (fun hact => by
      change (20 / η) * (n : ℝ) ≤ (remT G D.A₀ᶜ D.R : ℝ)
      rw [remT_compl]; exact hT_large hact)
  change (remX G D.A₀ᶜ D.R : ℝ) ≤
    (if useActive then (3 / 2 : ℝ) else 2) * ((missingOn G (D.A₀ᶜᶜ \ D.R)).edgeFinset.card : ℝ) +
      ((D.P₀ ∩ D.A₀ᶜᶜ).card : ℝ) * D.Δ + η * (remT G D.A₀ᶜ D.R : ℝ) at h2
  rw [remX_compl, remT_compl, missingOn_card_compl_compl, compl_compl] at h2
  have hH_add : ((missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℝ) +
      ((missingOn G (D.A₀ \ D.R)).edgeFinset.card : ℝ) = (remH G D.A₀ D.R : ℝ) := by
    unfold remH; push_cast; ring
  have hP0_add : ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) + ((D.P₀ ∩ D.A₀).card : ℝ) = (D.P₀.card : ℝ) := by
    have h1n : (D.P₀ ∩ D.A₀ᶜ) ∪ (D.P₀ ∩ D.A₀) = D.P₀ := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hdisj : Disjoint (D.P₀ ∩ D.A₀ᶜ) (D.P₀ ∩ D.A₀) :=
      Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2
    have hcard : (D.P₀ ∩ D.A₀ᶜ).card + (D.P₀ ∩ D.A₀).card = D.P₀.card := by
      rw [← Finset.card_union_of_disjoint hdisj, h1n]
    exact_mod_cast hcard
  have hP0_Δ : ((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ + ((D.P₀ ∩ D.A₀).card : ℝ) * D.Δ =
      (D.P₀.card : ℝ) * D.Δ := by rw [← add_mul, hP0_add]
  cases useActive <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    linarith only [h1, h2, hH_add, hP0_Δ]

end RainbowSevenCycle
