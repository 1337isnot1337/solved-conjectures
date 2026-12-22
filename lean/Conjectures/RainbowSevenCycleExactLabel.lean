import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleExactHelpers
import Conjectures.RainbowSevenCycleExactSetup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label-set bound, negative-contribution bound, and same-part cap contradictions (`EXACT.md` §4)
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-- Shared scale estimates derived from `ε³ = s / √n` and `(C_D + C_d + C_unm + 1) ε ≤ 1/1000`. -/
lemma scale_bounds_of_eps {n : ℕ} {s ε C_D C_d C_unm : ℝ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n) :
    ε ≤ 1 / 1000 ∧
    (1000 : ℝ) ≤ ε * Real.sqrt n ∧
    Real.sqrt n ≤ (n : ℝ) ∧
    ε * Real.sqrt n ≤ (n : ℝ) / 1000 ∧
    C_d * s ≤ ε * Real.sqrt n ∧
    (C_D + C_unm) * s ≤ ε * Real.sqrt n ∧
    (1 + 2 * C_D) * ε ≤ 1 / 100 ∧
    s = ε ^ 3 * Real.sqrt n ∧
    C_D * s ≤ (n : ℝ) / 1000 ∧
    C_D * ε ≤ 1 / 1000 := by
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have h1 := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq
    linarith only [h1]
  have hε_le : ε ≤ 1 / 1000 := by nlinarith only [hε_small, hε_pos, hCD, hCd, hCunm]
  have hCDε : C_D * ε ≤ 1 / 1000 := by nlinarith only [hε_small, hε_pos, hCD, hCd, hCunm]
  have hCdε : C_d * ε ≤ 1 / 1000 := by nlinarith only [hε_small, hε_pos, hCD, hCd, hCunm]
  have hCunmε : (C_D + C_unm) * ε ≤ 1 / 1000 := by nlinarith only [hε_small, hε_pos, hCD, hCd, hCunm]
  have hεsqn_ge : (1000 : ℝ) ≤ ε * Real.sqrt n := by
    have hcube : (ε * Real.sqrt n) ^ 3 = s * (n : ℝ) := by
      calc (ε * Real.sqrt n) ^ 3 = ε ^ 3 * Real.sqrt n ^ 2 * Real.sqrt n := by ring
        _ = (s / Real.sqrt n) * (n : ℝ) * Real.sqrt n := by rw [hε_eq, hsqn_sq]
        _ = s * (n : ℝ) := by field_simp
    have h1 : (1000 : ℝ) ^ 3 ≤ (ε * Real.sqrt n) ^ 3 := by nlinarith only [hcube, hs, hn_r]
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ ε * Real.sqrt n := mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos)
    have h2 : (ε * Real.sqrt n) ^ 3 < (1000 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hnn (by norm_num)
    linarith only [h1, h2]
  have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
  have hεsqn_le : ε * Real.sqrt n ≤ (n : ℝ) / 1000 := by
    nlinarith only [hε_le, hsqn_le_n, hsqn_pos, hε_pos]
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have h1 : (C_d * ε) * ε ≤ 1 := by nlinarith only [hCdε, hε_le, hε_pos, hCd]
    calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have hCunm_s : (C_D + C_unm) * s ≤ ε * Real.sqrt n := by
    have h1 : ((C_D + C_unm) * ε) * ε ≤ 1 := by nlinarith only [hCunmε, hε_le, hε_pos, hCD, hCunm]
    calc (C_D + C_unm) * s = (((C_D + C_unm) * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have h12CD : (1 + 2 * C_D) * ε ≤ 1 / 100 := by linarith only [hε_le, hCDε]
  have hCDs_small : C_D * s ≤ (n : ℝ) / 1000 := by
    have h1 : C_D * s ≤ (C_D + C_unm) * s := by nlinarith only [hCunm, hs]
    linarith only [h1, hCunm_s, hεsqn_le]
  exact ⟨hε_le, hεsqn_ge, hsqn_le_n, hεsqn_le, hCds_le, hCunm_s, h12CD, hs_eq, hCDs_small, hCDε⟩

/-- `EXACT.md` §4 uniform label-set bound (4) from the Kőnig matching. -/
lemma label_sum_eta_bound_of_matching {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ R L : Finset (Fin n)} {FA FB : Finset (Sym2 (Fin n))}
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))} {s ε C_D C_d C_unm Δ : ℝ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hL_sub : L ⊆ R)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s)
    (hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n)
    (hΔ_nn : 0 ≤ Δ) (hΔ_le_n : Δ ≤ (1 + 2 * C_D) * ε * (n : ℝ))
    (hmiss_A : ∀ a ∈ A₀ \ R, (missingDeg G (A₀ \ R) a : ℝ) ≤ Δ)
    (hmiss_B : ∀ b ∈ A₀ᶜ \ R, (missingDeg G (A₀ᶜ \ R) b : ℝ) ≤ Δ)
    (hL_degA : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ \ R).filter (G.Adj u)).card)
    (hL_degB : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ᶜ \ R).filter (G.Adj u)).card)
    (hEA_sub_FA : (inducedOn G (A₀ \ R)).edgeFinset ⊆ FA)
    (hEB_sub_FB : (inducedOn G (A₀ᶜ \ R)).edgeFinset ⊆ FB)
    (hFA_sub_G : FA ⊆ G.edgeFinset) (hFB_sub_G : FB ⊆ G.edgeFinset)
    (hFA_end : ∀ e ∈ FA, ∃ a ∈ A₀ \ R, ∃ u ∈ A₀, e = s(a, u) ∧ (u ∈ A₀ \ R ∨ u ∈ R ∩ A₀))
    (hFB_end : ∀ e ∈ FB, ∃ b ∈ A₀ᶜ \ R, ∃ u ∈ A₀ᶜ, e = s(b, u) ∧ (u ∈ A₀ᶜ \ R ∨ u ∈ R ∩ A₀ᶜ))
    (hM_match : IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M)
    (hFA_unm : (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    (hFB_unm : (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    {U : Finset (Fin n)} (hU : U ⊆ L) :
    (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
      (n : ℝ) / 4 * max 0 (3 - (U.card : ℝ)) + 30 * ε ^ 2 * (n : ℝ) := by
  let A := A₀ \ R
  let B := A₀ᶜ \ R
  let Δn := Nat.floor Δ
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  obtain ⟨hε_le, hεsqn_ge, _hsqn_le_n, hεsqn_le, hCds_le, hCunm_s, h12CD, _hs_eq, _, _⟩ :=
    scale_bounds_of_eps hs hε_pos hCD hCd hCunm hε_eq hε_small hn
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hA₀_lo : (n : ℝ) / 2 - C_d * s ≤ (A₀.card : ℝ) := by linarith only [(abs_le.mp hbal).1]
  have hA₀_hi : (A₀.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s := by linarith only [(abs_le.mp hbal).2]
  have hB₀_lo : (n : ℝ) / 2 - C_d * s ≤ (A₀ᶜ.card : ℝ) := by linarith only [hA₀_hi, hsum_r]
  have hA_lo : (n : ℝ) / 2 - C_d * s - (R.card : ℝ) ≤ (A.card : ℝ) := by
    have : A₀.card ≤ A.card + R.card := by
      have h1 : A₀ ⊆ A ∪ R := fun x hx => by
        by_cases hxR : x ∈ R
        · exact Finset.mem_union_right _ hxR
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have : (A₀.card : ℝ) ≤ (A.card : ℝ) + (R.card : ℝ) := by exact_mod_cast this
    linarith only [hA₀_lo, this]
  have hB_lo : (n : ℝ) / 2 - C_d * s - (R.card : ℝ) ≤ (B.card : ℝ) := by
    have : A₀ᶜ.card ≤ B.card + R.card := by
      have h1 : A₀ᶜ ⊆ B ∪ R := fun x hx => by
        by_cases hxR : x ∈ R
        · exact Finset.mem_union_right _ hxR
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have : (A₀ᶜ.card : ℝ) ≤ (B.card : ℝ) + (R.card : ℝ) := by exact_mod_cast this
    linarith only [hB₀_lo, this]
  have hA_hi : (A.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hA₀_hi
  have hΔn_le : (Δn : ℝ) ≤ Δ := Nat.floor_le hΔ_nn
  have hΔ_small : Δ ≤ (n : ℝ) / 100 := by nlinarith only [hΔ_le_n, h12CD, hn_r]
  have hA_dense : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have hm : missingDeg G A z ≤ Δn := Nat.le_floor (hmiss_A z hz)
    have hadd := missingDeg_add_deg_eq G A hz; omega
  have hB_dense : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have hm : missingDeg G B z ≤ Δn := Nat.le_floor (hmiss_B z hz)
    have hadd := missingDeg_add_deg_eq G B hz; omega
  have hA_sz : 2 * Δn + ℓ + 12 < A.card := by
    have h1 : ((2 * Δn + ℓ + 12 : ℕ) : ℝ) < (A.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hA_lo, hCds_le, hr_le, hεsqn_le, hn_r]
    exact_mod_cast h1
  have hB_sz : 2 * Δn + ℓ + 12 < B.card := by
    have h1 : ((2 * Δn + ℓ + 12 : ℕ) : ℝ) < (B.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hB_lo, hCds_le, hr_le, hεsqn_le, hn_r]
    exact_mod_cast h1
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  have hdisj_UA : Disjoint U A := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (hL_sub (hU h1))
  have hdisj_UB : Disjoint U B := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (hL_sub (hU h1))
  let Mint := M.filter (fun p =>
    p.1 ∈ (inducedOn G A).edgeFinset ∧ p.2 ∈ (inducedOn G B).edgeFinset)
  have hdef := internal_matching_deficit_bound hD hEA_sub_FA hEB_sub_FB hFA_sub_G hFB_sub_G
    hFA_end hFB_end hM_match hFA_unm hFB_unm
  have hMint_sub : Mint ⊆ M := Finset.filter_subset _ _
  have hMint_fst_inj : Set.InjOn Prod.fst (Mint : Set _) :=
    hM_match.2.1.mono (Finset.coe_subset.mpr hMint_sub)
  have hMint_snd_inj : Set.InjOn Prod.snd (Mint : Set _) :=
    hM_match.2.2.mono (Finset.coe_subset.mpr hMint_sub)
  let f : Fin n → ℕ := fun x => (U.filter (G.Adj x)).card
  let edgeSum : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun x y => f x + f y, fun _ _ => add_comm _ _⟩
  have hMint_pw : ∀ p ∈ Mint, edgeSum p.1 + edgeSum p.2 ≤ 2 * U.card + (3 - U.card) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hnc : ¬ Compatible G ℓ p.1 p.2 := (hM_match.1 p hp.1).2.2
    rcases p with ⟨e₁, e₂⟩
    induction e₁ using Sym2.ind with | _ a a' =>
      induction e₂ using Sym2.ind with | _ b b' =>
        have h1 := (mem_inducedOn_edgeFinset G A a a').mp hp.2.1
        have h2 := (mem_inducedOn_edgeFinset G B b b').mp hp.2.2
        have hcond := label_implication_five G A B U Δn ℓ hℓ7 hdisj_AB hdisj_UA hdisj_UB
          hA_dense hB_dense hA_sz hB_sz (fun u hu => hL_degA u (hU hu))
          (fun u hu => hL_degB u (hU hu)) h1.2.1 h1.2.2 h2.2.1 h2.2.2 h1.1 h2.1 hnc
        have h4 := label_four_set_bound (Finset.filter_subset _ U) (Finset.filter_subset _ U)
          (Finset.filter_subset _ U) (Finset.filter_subset _ U) hcond
        simp only [edgeSum, Sym2.lift_mk, f]; omega
  have hMint_sum : (∑ p ∈ Mint, edgeSum p.1) + (∑ p ∈ Mint, edgeSum p.2) ≤
      Mint.card * (2 * U.card + (3 - U.card)) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ p ∈ Mint, (edgeSum p.1 + edgeSum p.2)
        ≤ ∑ _p ∈ Mint, (2 * U.card + (3 - U.card)) := Finset.sum_le_sum hMint_pw
      _ = Mint.card * (2 * U.card + (3 - U.card)) := by simp
  have hedgeSum_le : ∀ e : Sym2 (Fin n), edgeSum e ≤ 2 * U.card := fun e => by
    induction e using Sym2.ind with | _ x y =>
      simp only [edgeSum, Sym2.lift_mk, f]
      have h1 : (U.filter (G.Adj x)).card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (U.filter (G.Adj y)).card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
  have hMA_sub : Mint.image Prod.fst ⊆ (completeOn A).edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨e₁, e₂⟩, hp, rfl⟩
    have hp1 := (Finset.mem_filter.mp hp).2.1
    dsimp only at hp1 ⊢
    induction e₁ using Sym2.ind with | _ x y =>
      rw [mem_inducedOn_edgeFinset] at hp1
      exact (mem_completeOn_edgeFinset A x y).mpr ⟨hp1.1.ne, hp1.2.1, hp1.2.2⟩
  have hMB_sub : Mint.image Prod.snd ⊆ (completeOn B).edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨⟨e₁, e₂⟩, hp, rfl⟩
    have hp2 := (Finset.mem_filter.mp hp).2.2
    dsimp only at hp2 ⊢
    induction e₂ using Sym2.ind with | _ x y =>
      rw [mem_inducedOn_edgeFinset] at hp2
      exact (mem_completeOn_edgeFinset B x y).mpr ⟨hp2.1.ne, hp2.2.1, hp2.2.2⟩
  have hcompA_sum : (A.card - 1) * (∑ z ∈ U, (A.filter (G.Adj z)).card) ≤
      (∑ p ∈ Mint, edgeSum p.1) + 2 * U.card * ((completeOn A).edgeFinset.card - Mint.card) := by
    let MA := Mint.image Prod.fst
    have hMA_card : MA.card = Mint.card := Finset.card_image_of_injOn hMint_fst_inj
    have hsum_all : ∑ e ∈ (completeOn A).edgeFinset, edgeSum e =
        (A.card - 1) * (∑ z ∈ U, (A.filter (G.Adj z)).card) := by
      rw [sum_edgeFinset_add_nat]
      have hpw : ∀ v : Fin n, f v * (completeOn A).degree v =
          if v ∈ A then f v * (A.card - 1) else 0 := fun v => by
        rw [completeOn_degree]; by_cases hv : v ∈ A <;> simp [hv]
      rw [Finset.sum_congr rfl fun v _ => hpw v, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v : Fin n => v ∈ A) = A := by ext x; simp
      rw [hf, ← Finset.sum_mul, mul_comm]
      congr 1
      exact (sum_crossDeg_left G hdisj_UA.symm).trans (sum_crossDeg_right G hdisj_UA.symm).symm
    have hsplit : ∑ e ∈ (completeOn A).edgeFinset, edgeSum e =
        (∑ e ∈ MA, edgeSum e) + (∑ e ∈ (completeOn A).edgeFinset \ MA, edgeSum e) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hMA_sub]
    have h1 : ∑ e ∈ MA, edgeSum e = ∑ p ∈ Mint, edgeSum p.1 :=
      Finset.sum_image (fun p₁ h1 p₂ h2 heq => hMint_fst_inj h1 h2 heq)
    have h2 : ∑ e ∈ (completeOn A).edgeFinset \ MA, edgeSum e ≤
        2 * U.card * ((completeOn A).edgeFinset.card - Mint.card) := by
      calc ∑ e ∈ (completeOn A).edgeFinset \ MA, edgeSum e
          ≤ ∑ _e ∈ (completeOn A).edgeFinset \ MA, (2 * U.card) :=
            Finset.sum_le_sum fun e _ => hedgeSum_le e
        _ = ((completeOn A).edgeFinset \ MA).card * (2 * U.card) := by simp
        _ = 2 * U.card * ((completeOn A).edgeFinset.card - Mint.card) := by
            rw [Finset.card_sdiff_of_subset hMA_sub, hMA_card, mul_comm]
    omega
  have hcompB_sum : (B.card - 1) * (∑ z ∈ U, (B.filter (G.Adj z)).card) ≤
      (∑ p ∈ Mint, edgeSum p.2) + 2 * U.card * ((completeOn B).edgeFinset.card - Mint.card) := by
    let MB := Mint.image Prod.snd
    have hMB_card : MB.card = Mint.card := Finset.card_image_of_injOn hMint_snd_inj
    have hsum_all : ∑ e ∈ (completeOn B).edgeFinset, edgeSum e =
        (B.card - 1) * (∑ z ∈ U, (B.filter (G.Adj z)).card) := by
      rw [sum_edgeFinset_add_nat]
      have hpw : ∀ v : Fin n, f v * (completeOn B).degree v =
          if v ∈ B then f v * (B.card - 1) else 0 := fun v => by
        rw [completeOn_degree]; by_cases hv : v ∈ B <;> simp [hv]
      rw [Finset.sum_congr rfl fun v _ => hpw v, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v : Fin n => v ∈ B) = B := by ext x; simp
      rw [hf, ← Finset.sum_mul, mul_comm]
      congr 1
      exact (sum_crossDeg_left G hdisj_UB.symm).trans (sum_crossDeg_right G hdisj_UB.symm).symm
    have hsplit : ∑ e ∈ (completeOn B).edgeFinset, edgeSum e =
        (∑ e ∈ MB, edgeSum e) + (∑ e ∈ (completeOn B).edgeFinset \ MB, edgeSum e) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hMB_sub]
    have h1 : ∑ e ∈ MB, edgeSum e = ∑ p ∈ Mint, edgeSum p.2 :=
      Finset.sum_image (fun p₁ h1 p₂ h2 heq => hMint_snd_inj h1 h2 heq)
    have h2 : ∑ e ∈ (completeOn B).edgeFinset \ MB, edgeSum e ≤
        2 * U.card * ((completeOn B).edgeFinset.card - Mint.card) := by
      calc ∑ e ∈ (completeOn B).edgeFinset \ MB, edgeSum e
          ≤ ∑ _e ∈ (completeOn B).edgeFinset \ MB, (2 * U.card) :=
            Finset.sum_le_sum fun e _ => hedgeSum_le e
        _ = ((completeOn B).edgeFinset \ MB).card * (2 * U.card) := by simp
        _ = 2 * U.card * ((completeOn B).edgeFinset.card - Mint.card) := by
            rw [Finset.card_sdiff_of_subset hMB_sub, hMB_card, mul_comm]
    omega
  have hMint_le_CA : Mint.card ≤ (completeOn A).edgeFinset.card := by
    rw [← Finset.card_image_of_injOn hMint_fst_inj]; exact Finset.card_le_card hMA_sub
  have hMint_le_CB : Mint.card ≤ (completeOn B).edgeFinset.card := by
    rw [← Finset.card_image_of_injOn hMint_snd_inj]; exact Finset.card_le_card hMB_sub
  have hcomb_nat :
      (A.card - 1) * (∑ z ∈ U, (A.filter (G.Adj z)).card) +
      (B.card - 1) * (∑ z ∈ U, (B.filter (G.Adj z)).card) ≤
      Mint.card * (2 * U.card + (3 - U.card)) +
      2 * U.card * (((completeOn A).edgeFinset.card - Mint.card) +
        ((completeOn B).edgeFinset.card - Mint.card)) := by
    have : 2 * U.card * ((completeOn A).edgeFinset.card - Mint.card) +
        2 * U.card * ((completeOn B).edgeFinset.card - Mint.card) =
        2 * U.card * (((completeOn A).edgeFinset.card - Mint.card) +
          ((completeOn B).edgeFinset.card - Mint.card)) := by ring
    omega
  have hcomb_r :
      (((A.card - 1 : ℕ) : ℝ)) * (∑ z ∈ U, ((A.filter (G.Adj z)).card : ℝ)) +
      (((B.card - 1 : ℕ) : ℝ)) * (∑ z ∈ U, ((B.filter (G.Adj z)).card : ℝ)) ≤
      (Mint.card : ℝ) * (2 * (U.card : ℝ) + ((3 - U.card : ℕ) : ℝ)) +
      2 * (U.card : ℝ) * ((((completeOn A).edgeFinset.card : ℝ) - (Mint.card : ℝ)) +
        (((completeOn B).edgeFinset.card : ℝ) - (Mint.card : ℝ))) := by
    have h1 : (((A.card - 1 : ℕ) : ℝ)) * ((∑ z ∈ U, (A.filter (G.Adj z)).card : ℕ) : ℝ) +
        (((B.card - 1 : ℕ) : ℝ)) * ((∑ z ∈ U, (B.filter (G.Adj z)).card : ℕ) : ℝ) ≤
        (Mint.card : ℝ) * (2 * (U.card : ℝ) + ((3 - U.card : ℕ) : ℝ)) +
        2 * (U.card : ℝ) * ((((completeOn A).edgeFinset.card - Mint.card : ℕ) : ℝ) +
          (((completeOn B).edgeFinset.card - Mint.card : ℕ) : ℝ)) := by
      exact_mod_cast hcomb_nat
    rw [Nat.cast_sub hMint_le_CA, Nat.cast_sub hMint_le_CB, Nat.cast_sum, Nat.cast_sum] at h1
    exact h1
  have hmax_eq : ((3 - U.card : ℕ) : ℝ) = max (0 : ℝ) (3 - (U.card : ℝ)) := by
    by_cases hu3 : U.card ≤ 3
    · rw [Nat.cast_sub hu3, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hu3))]
      norm_num
    · have h0 : 3 - U.card = 0 := by omega
      rw [h0, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast (by omega : 3 ≤ U.card)))]
  rw [hmax_eq] at hcomb_r
  set u : ℝ := (U.card : ℝ)
  have hu_le : u ≤ ε * Real.sqrt n := (Nat.cast_le.mpr (Finset.card_le_card (hU.trans hL_sub))).trans hr_le
  set SA_deg : ℝ := ∑ z ∈ U, ((A.filter (G.Adj z)).card : ℝ)
  set SB_deg : ℝ := ∑ z ∈ U, ((B.filter (G.Adj z)).card : ℝ)
  set S_deg : ℝ := SA_deg + SB_deg
  have hS_deg_le : S_deg ≤ u * (n : ℝ) := by
    have hpw : ∀ z ∈ U, ((A.filter (G.Adj z)).card : ℝ) + ((B.filter (G.Adj z)).card : ℝ) ≤ (n : ℝ) := by
      intro z _
      have h1 : (A.filter (G.Adj z)).card + (B.filter (G.Adj z)).card ≤ n := by
        have hleA : (A.filter (G.Adj z)).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hleB : (B.filter (G.Adj z)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hAB_le : A.card + B.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj_AB]
          calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        omega
      exact_mod_cast h1
    calc S_deg = ∑ z ∈ U, (((A.filter (G.Adj z)).card : ℝ) + ((B.filter (G.Adj z)).card : ℝ)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _z ∈ U, (n : ℝ) := Finset.sum_le_sum hpw
      _ = u * (n : ℝ) := by simp [u]
  have hA1_lo : (n : ℝ) / 2 - C_d * s - (R.card : ℝ) - 1 ≤ ((A.card - 1 : ℕ) : ℝ) := by
    have hpos : 1 ≤ A.card := by omega
    rw [Nat.cast_sub hpos]; push_cast; linarith
  have hB1_lo : (n : ℝ) / 2 - C_d * s - (R.card : ℝ) - 1 ≤ ((B.card - 1 : ℕ) : ℝ) := by
    have hpos : 1 ≤ B.card := by omega
    rw [Nat.cast_sub hpos]; push_cast; linarith
  have hLHS_lo : ((n : ℝ) / 2 - C_d * s - (R.card : ℝ) - 1) * S_deg ≤
      (((A.card - 1 : ℕ) : ℝ)) * SA_deg + (((B.card - 1 : ℕ) : ℝ)) * SB_deg := by
    have hSA_nn : 0 ≤ SA_deg := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hSB_nn : 0 ≤ SB_deg := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hS_def : S_deg = SA_deg + SB_deg := rfl
    nlinarith only [hA1_lo, hB1_lo, hSA_nn, hSB_nn, hS_def]
  have hMint_hi : (Mint.card : ℝ) ≤ (n : ℝ) ^ 2 / 8 + (C_d / 2) * (n : ℝ) * s + (C_d * s) ^ 2 / 2 := by
    have h1 : (Mint.card : ℝ) ≤ ((completeOn A).edgeFinset.card : ℝ) := Nat.cast_le.mpr hMint_le_CA
    rw [completeOn_card_edgeFinset] at h1
    have h2 : (A.card.choose 2 : ℝ) ≤ (A.card : ℝ) ^ 2 / 2 := by
      have hnat : 2 * A.card.choose 2 ≤ A.card * A.card := by
        rw [Nat.choose_two_right]
        exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have : 2 * (A.card.choose 2 : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hnat
      rw [sq]; linarith only [this]
    have h3 : (A.card : ℝ) ^ 2 / 2 ≤ ((n : ℝ) / 2 + C_d * s) ^ 2 / 2 := by
      have hnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hA_hi, hnn]
    linarith only [h1, h2, h3]
  have heta_pw : ∀ z ∈ U,
      (etaVal G A₀ z : ℝ) ≤
        ((A.filter (G.Adj z)).card : ℝ) + ((B.filter (G.Adj z)).card : ℝ)
        - (n : ℝ) / 2 + (R.card : ℝ) + C_d * s + 1 := by
    intro z _
    have hdeg_split : ∀ (S₀ : Finset (Fin n)),
        (S₀.filter (G.Adj z)).card ≤ ((S₀ \ R).filter (G.Adj z)).card + (R ∩ S₀).card := fun S₀ => by
      have hsub : S₀.filter (G.Adj z) ⊆ ((S₀ \ R).filter (G.Adj z)) ∪ (R ∩ S₀) := fun w hw => by
        rw [Finset.mem_filter] at hw
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwR, hw.1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR_split : (R ∩ A₀).card + (R ∩ A₀ᶜ).card = R.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hx : x ∈ A₀ <;> simp [hx]
      · rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have htot_r : ((A₀.filter (G.Adj z)).card : ℝ) + ((A₀ᶜ.filter (G.Adj z)).card : ℝ) ≤
        ((A.filter (G.Adj z)).card : ℝ) + ((B.filter (G.Adj z)).card : ℝ) + (R.card : ℝ) := by
      have h1 := hdeg_split A₀; have h2 := hdeg_split A₀ᶜ
      dsimp only [A, B]
      exact_mod_cast (by omega : (A₀.filter (G.Adj z)).card + (A₀ᶜ.filter (G.Adj z)).card ≤
        ((A₀ \ R).filter (G.Adj z)).card + ((A₀ᶜ \ R).filter (G.Adj z)).card + R.card)
    unfold etaVal
    by_cases hzA : z ∈ A₀
    · simp only [hzA, ↓reduceIte]
      have hm_r : (missingDeg G A₀ z : ℝ) + ((A₀.filter (G.Adj z)).card : ℝ) + 1 = (A₀.card : ℝ) := by
        exact_mod_cast missingDeg_add_deg_eq G A₀ hzA
      push_cast; linarith
    · simp only [hzA, ↓reduceIte]
      have hm_r : (missingDeg G A₀ᶜ z : ℝ) + ((A₀ᶜ.filter (G.Adj z)).card : ℝ) + 1 = (A₀ᶜ.card : ℝ) := by
        exact_mod_cast missingDeg_add_deg_eq G A₀ᶜ (Finset.mem_compl.mpr hzA)
      push_cast; linarith
  have hsum_eta : (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
      S_deg - u * ((n : ℝ) / 2) + u * ((R.card : ℝ) + C_d * s + 1) := by
    calc (∑ z ∈ U, (etaVal G A₀ z : ℝ))
        ≤ ∑ z ∈ U, (((A.filter (G.Adj z)).card : ℝ) + ((B.filter (G.Adj z)).card : ℝ)
            - (n : ℝ) / 2 + (R.card : ℝ) + C_d * s + 1) := Finset.sum_le_sum heta_pw
      _ = S_deg - u * ((n : ℝ) / 2) + u * ((R.card : ℝ) + C_d * s + 1) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            S_deg, SA_deg, SB_deg, u]; ring
  have herr1 : (C_d * s + (R.card : ℝ) + 1) * u ≤ 3 * ε ^ 2 * (n : ℝ) := by
    have h1 : C_d * s + (R.card : ℝ) + 1 ≤ 3 * (ε * Real.sqrt n) := by
      linarith only [hCds_le, hr_le, hεsqn_ge]
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    have h2 : (C_d * s + (R.card : ℝ) + 1) * u ≤ 3 * (ε * Real.sqrt n) * (ε * Real.sqrt n) := by
      nlinarith only [h1, hu_le, hu_nn, hε_pos, hsqn_pos]
    have h3 : 3 * (ε * Real.sqrt n) * (ε * Real.sqrt n) = 3 * ε ^ 2 * (n : ℝ) := by
      calc 3 * (ε * Real.sqrt n) * (ε * Real.sqrt n) = 3 * ε ^ 2 * (Real.sqrt n ^ 2) := by ring
        _ = 3 * ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
    linarith only [h2, h3]
  have herr2 : ((C_d / 2) * (n : ℝ) * s + (C_d * s) ^ 2 / 2) * (2 * u + max 0 (3 - u)) ≤
      2 * ε ^ 2 * (n : ℝ) ^ 2 := by
    have h2u : 2 * u + max (0 : ℝ) (3 - u) ≤ 3 * (ε * Real.sqrt n) := by
      have hm : max (0 : ℝ) (3 - u) ≤ 3 := max_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) U.card])
      linarith only [hu_le, hm, hεsqn_ge]
    have h2u_nn : 0 ≤ 2 * u + max (0 : ℝ) (3 - u) :=
      add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_max_left _ _)
    have hCds_nn : 0 ≤ C_d * s := mul_nonneg (by linarith only [hCd]) (by linarith only [hs])
    have hfac1 : (C_d / 2) * (n : ℝ) * s ≤ (ε * Real.sqrt n) * (n : ℝ) / 2 := by
      nlinarith only [hCds_le, hn_r]
    have hfac2 : (C_d * s) ^ 2 / 2 ≤ (ε * Real.sqrt n) * (n : ℝ) / 6 := by
      have hsq : (C_d * s) ^ 2 ≤ (ε * Real.sqrt n) * ((n : ℝ) / 1000) := by
        have h1 : C_d * s ≤ (n : ℝ) / 1000 := hCds_le.trans hεsqn_le
        rw [sq]; exact mul_le_mul hCds_le h1 hCds_nn (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos))
      have hpos : 0 ≤ (ε * Real.sqrt n) * (n : ℝ) :=
        mul_nonneg (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos)) (by linarith only [hn_r])
      linarith only [hsq, hpos]
    have hfac : (C_d / 2) * (n : ℝ) * s + (C_d * s) ^ 2 / 2 ≤ (2 / 3) * (ε * Real.sqrt n * (n : ℝ)) := by
      linarith only [hfac1, hfac2]
    have hfac_nn : 0 ≤ (2 / 3) * (ε * Real.sqrt n * (n : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos)) (by linarith only [hn_r]))
    calc ((C_d / 2) * (n : ℝ) * s + (C_d * s) ^ 2 / 2) * (2 * u + max 0 (3 - u))
        ≤ ((2 / 3) * (ε * Real.sqrt n * (n : ℝ))) * (3 * (ε * Real.sqrt n)) :=
          mul_le_mul hfac h2u h2u_nn hfac_nn
      _ = 2 * ε ^ 2 * (Real.sqrt n ^ 2) * (n : ℝ) := by ring
      _ = 2 * ε ^ 2 * (n : ℝ) ^ 2 := by rw [hsqn_sq]; ring
  have herr3 : 2 * u * (2 * ((C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ))) ≤
      8 * ε ^ 2 * (n : ℝ) ^ 2 := by
    have h1 : (C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) ≤
        2 * (ε * Real.sqrt n) * (n : ℝ) := by nlinarith only [hCunm_s, hr_le, hn_r]
    have h1_nn : 0 ≤ (C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hCD, hCunm]) (by linarith only [hn_r])) (by linarith only [hs]))
        (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn_r]))
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    calc 2 * u * (2 * ((C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ)))
        ≤ 2 * (ε * Real.sqrt n) * (2 * (2 * (ε * Real.sqrt n) * (n : ℝ))) := by
          nlinarith only [h1, h1_nn, hu_le, hu_nn, hε_pos, hsqn_pos, hn_r]
      _ = 8 * ε ^ 2 * (Real.sqrt n ^ 2) * (n : ℝ) := by ring
      _ = 8 * ε ^ 2 * (n : ℝ) ^ 2 := by rw [hsqn_sq]; ring
  have hRHS_bound : (n : ℝ) / 2 * S_deg ≤
      (n : ℝ) ^ 2 / 8 * (2 * u + max 0 (3 - u)) + 13 * ε ^ 2 * (n : ℝ) ^ 2 := by
    have h2u_nn : 0 ≤ 2 * u + max (0 : ℝ) (3 - u) :=
      add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_max_left _ _)
    have hmul_M : (Mint.card : ℝ) * (2 * u + max 0 (3 - u)) ≤
        ((n : ℝ) ^ 2 / 8 + (C_d / 2) * (n : ℝ) * s + (C_d * s) ^ 2 / 2) *
          (2 * u + max 0 (3 - u)) :=
      mul_le_mul_of_nonneg_right hMint_hi h2u_nn
    have hdef_sum : (((completeOn A).edgeFinset.card : ℝ) - (Mint.card : ℝ)) +
        (((completeOn B).edgeFinset.card : ℝ) - (Mint.card : ℝ)) ≤
        2 * ((C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ)) := by
      linarith only [hdef.1, hdef.2.1]
    have hmul_def : 2 * u * ((((completeOn A).edgeFinset.card : ℝ) - (Mint.card : ℝ)) +
        (((completeOn B).edgeFinset.card : ℝ) - (Mint.card : ℝ))) ≤
        2 * u * (2 * ((C_D + C_unm) * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hdef_sum (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hS_err : (C_d * s + (R.card : ℝ) + 1) * S_deg ≤ 3 * ε ^ 2 * (n : ℝ) ^ 2 := by
      have hpos_fac : 0 ≤ C_d * s + (R.card : ℝ) + 1 :=
        add_nonneg (add_nonneg (mul_nonneg (by linarith only [hCd]) (by linarith only [hs])) (Nat.cast_nonneg _)) zero_le_one
      calc (C_d * s + (R.card : ℝ) + 1) * S_deg
          ≤ (C_d * s + (R.card : ℝ) + 1) * (u * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_deg_le hpos_fac
        _ = ((C_d * s + (R.card : ℝ) + 1) * u) * (n : ℝ) := by ring
        _ ≤ (3 * ε ^ 2 * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right herr1 (by linarith only [hn_r])
        _ = 3 * ε ^ 2 * (n : ℝ) ^ 2 := by ring
    have hcomb_r' : (((A.card - 1 : ℕ) : ℝ)) * SA_deg + (((B.card - 1 : ℕ) : ℝ)) * SB_deg ≤
        (Mint.card : ℝ) * (2 * u + max 0 (3 - u)) +
        2 * u * ((((completeOn A).edgeFinset.card : ℝ) - (Mint.card : ℝ)) +
          (((completeOn B).edgeFinset.card : ℝ) - (Mint.card : ℝ))) := hcomb_r
    linarith only [hLHS_lo, hcomb_r', hmul_M, hmul_def, herr2, herr3, hS_err]
  have hfinal_mul : (n : ℝ) / 2 * (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
      (n : ℝ) / 2 * ((n : ℝ) / 4 * max 0 (3 - u) + 30 * ε ^ 2 * (n : ℝ)) := by
    have h1 : (n : ℝ) / 2 * (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
        (n : ℝ) / 2 * (S_deg - u * ((n : ℝ) / 2) + u * ((R.card : ℝ) + C_d * s + 1)) :=
      mul_le_mul_of_nonneg_left hsum_eta (by linarith only [hn_r])
    have h2 : (n : ℝ) / 2 * (u * ((R.card : ℝ) + C_d * s + 1)) ≤
        (3 / 2) * ε ^ 2 * (n : ℝ) ^ 2 := by
      have hrew : u * ((R.card : ℝ) + C_d * s + 1) = (C_d * s + (R.card : ℝ) + 1) * u := by ring
      rw [hrew]
      have hm := mul_le_mul_of_nonneg_left herr1 (show (0 : ℝ) ≤ (n : ℝ) / 2 by linarith only [hn_r])
      linarith only [hm]
    have hdist1 : (n : ℝ) / 2 * (S_deg - u * ((n : ℝ) / 2) + u * ((R.card : ℝ) + C_d * s + 1)) =
        (n : ℝ) / 2 * S_deg - (n : ℝ) ^ 2 / 8 * (2 * u) +
        (n : ℝ) / 2 * (u * ((R.card : ℝ) + C_d * s + 1)) := by ring
    have hdist2 : (n : ℝ) / 2 * ((n : ℝ) / 4 * max 0 (3 - u) + 30 * ε ^ 2 * (n : ℝ)) =
        (n : ℝ) ^ 2 / 8 * max 0 (3 - u) + 15 * ε ^ 2 * (n : ℝ) ^ 2 := by ring
    have hε2_nn : 0 ≤ ε ^ 2 * (n : ℝ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [h1, h2, hRHS_bound, hdist1, hdist2, hε2_nn]
  exact le_of_mul_le_mul_left hfinal_mul (by linarith only [hn_r])

/-- `EXACT.md` §4 bound (6): negative-contribution sum `≤ 4 T` and `|P₀| Δ ≤ 5 T`. -/
lemma neg_eta_and_P0_bound_of_label {n : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ R L P P₀ : Finset (Fin n)} {s ε C_d Δ : ℝ}
    (_hs : 1 ≤ s) (hε_pos : 0 < ε) (hCd : 1 ≤ C_d)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_d + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n)
    (he_gt : n ^ 2 / 4 < G.edgeFinset.card)
    (hL_sub : L ⊆ R) (hP_eq : P = R \ L) (hP₀_sub : P₀ ⊆ P)
    (hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s)
    (hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n)
    (hP_eta : ∀ z ∈ P, (etaVal G A₀ z : ℝ) ≤ Real.sqrt n + (R.card : ℝ))
    (hP₀_eta : ∀ z ∈ P₀, (etaVal G A₀ z : ℝ) ≤ -Δ + (R.card : ℝ) + 2)
    (hlabel : ∀ U ⊆ L, (∑ z ∈ U, (etaVal G A₀ z : ℝ)) ≤
      (n : ℝ) / 4 * max 0 (3 - (U.card : ℝ)) + 30 * ε ^ 2 * (n : ℝ)) :
    (∑ z ∈ R, max (-(etaVal G A₀ z : ℝ)) 0 ≤ 4 * (remT G A₀ R : ℝ)) ∧
    ((P₀.card : ℝ) * Δ ≤ 5 * (remT G A₀ R : ℝ)) := by
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith only [this]
  have hε_le : ε ≤ 1 / 1000 := by nlinarith only [hε_small, hε_pos, hCd]
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have h1 : C_d * ε ≤ 1 / 1000 := by nlinarith only [hε_small, hε_pos, hCd]
    have h2 : (C_d * ε) * ε ≤ 1 := by nlinarith only [h1, hε_le, hε_pos, hCd]
    calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have hpos_L : ∑ z ∈ L, max (etaVal G A₀ z : ℝ) 0 ≤ (n : ℝ) := by
    let Upos := L.filter (fun z => (0 : ℤ) < etaVal G A₀ z)
    have heq : ∑ z ∈ L, max (etaVal G A₀ z : ℝ) 0 = ∑ z ∈ Upos, (etaVal G A₀ z : ℝ) := by
      have hpw : ∀ z ∈ L, max (etaVal G A₀ z : ℝ) 0 =
          if (0 : ℤ) < etaVal G A₀ z then (etaVal G A₀ z : ℝ) else 0 := fun z _ => by
        by_cases h : (0 : ℤ) < etaVal G A₀ z
        · rw [max_eq_left (by exact_mod_cast le_of_lt h)]; simp only [h, ↓reduceIte]
        · rw [max_eq_right (by exact_mod_cast (by omega : etaVal G A₀ z ≤ 0))]; simp only [h, ↓reduceIte]
      rw [Finset.sum_congr rfl hpw, ← Finset.sum_filter]
    rw [heq]
    have hlb := hlabel Upos (Finset.filter_subset _ _)
    have hm3 : max (0 : ℝ) (3 - (Upos.card : ℝ)) ≤ 3 :=
      max_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) Upos.card])
    have h1 : (n : ℝ) / 4 * max (0 : ℝ) (3 - (Upos.card : ℝ)) ≤ 3 / 4 * (n : ℝ) := by
      nlinarith only [hm3, hn_r]
    have hε2 : ε ^ 2 ≤ 1 / 1000000 := by nlinarith only [hε_le, hε_pos]
    have h2 : 30 * ε ^ 2 * (n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hε2, hn_r]
    linarith only [hlb, h1, h2]
  have hpos_P : ∑ z ∈ P, max (etaVal G A₀ z : ℝ) 0 ≤ (n : ℝ) / 2 := by
    have hpw : ∀ z ∈ P, max (etaVal G A₀ z : ℝ) 0 ≤ Real.sqrt n + (R.card : ℝ) := fun z hz =>
      max_le (hP_eta z hz) (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg _))
    have hP_le_R : (P.card : ℝ) ≤ (R.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hP_eq ▸ Finset.sdiff_subset))
    calc ∑ z ∈ P, max (etaVal G A₀ z : ℝ) 0
        ≤ ∑ _z ∈ P, (Real.sqrt n + (R.card : ℝ)) := Finset.sum_le_sum hpw
      _ = (P.card : ℝ) * (Real.sqrt n + (R.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ε * Real.sqrt n) * (Real.sqrt n + ε * Real.sqrt n) :=
          mul_le_mul (hP_le_R.trans hr_le) (by linarith only [hr_le])
            (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg _))
            (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos))
      _ = ε * (1 + ε) * (Real.sqrt n ^ 2) := by ring
      _ = ε * (1 + ε) * (n : ℝ) := by rw [hsqn_sq]
      _ ≤ (n : ℝ) / 2 := by
          have h1 : ε * (1 + ε) ≤ 1 / 2 := by nlinarith only [hε_le, hε_pos]
          nlinarith only [h1, hn_r]
  have hpos_R : ∑ z ∈ R, max (etaVal G A₀ z : ℝ) 0 ≤ 3 / 2 * (n : ℝ) := by
    have hdisj : Disjoint L P := by rw [hP_eq]; exact disjoint_sdiff_self_right
    have hunion : L ∪ P = R := by rw [hP_eq]; exact Finset.union_sdiff_of_subset hL_sub
    rw [← hunion, Finset.sum_union hdisj]; linarith
  have hsum_split : ∑ z ∈ R, (etaVal G A₀ z : ℝ) =
      (∑ z ∈ R, max (etaVal G A₀ z : ℝ) 0) - (∑ z ∈ R, max (-(etaVal G A₀ z : ℝ)) 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro z _
    rcases le_total (etaVal G A₀ z : ℝ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; linarith
    · rw [max_eq_left h, max_eq_right (by linarith)]; linarith
  have hid := edge_count_removal_identity G A₀ R
  have hid_upper : (G.edgeFinset.card : ℝ) ≤
      ((A₀.card.choose 2 + A₀ᶜ.card.choose 2 : ℕ) : ℝ) +
      (remX G A₀ R : ℝ) - (remH G A₀ R : ℝ) +
      (∑ z ∈ R, (etaVal G A₀ z : ℝ)) + (R.card.choose 2 : ℝ) := by
    have h1 := (abs_le.mp hid).2
    have h1_r : (G.edgeFinset.card : ℝ) - ((A₀.card.choose 2 + A₀ᶜ.card.choose 2 : ℕ) : ℝ)
        - (remX G A₀ R : ℝ) + (remH G A₀ R : ℝ) - (∑ z ∈ R, (etaVal G A₀ z : ℝ)) ≤
        (R.card.choose 2 : ℝ) := by
      unfold remX remH
      have hcast : ((G.edgeFinset.card : ℤ) - ((A₀.card.choose 2 + A₀ᶜ.card.choose 2 : ℕ) : ℤ)
          - ((crossOn G (A₀ \ R) (A₀ᶜ \ R)).edgeFinset.card : ℤ)
          + (((missingOn G (A₀ \ R)).edgeFinset.card +
              (missingOn G (A₀ᶜ \ R)).edgeFinset.card : ℕ) : ℤ)
          - ∑ z ∈ R, etaVal G A₀ z : ℝ) ≤ ((R.card.choose 2 : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at hcast ⊢
      linarith
    linarith
  have hch_eq := choose_two_add_real A₀.card A₀ᶜ.card
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  rw [hsum_card] at hch_eq
  have hd_sq : (((A₀.card : ℝ) - (A₀ᶜ.card : ℝ)) / 2) ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
    have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
    have heq : ((A₀.card : ℝ) - (A₀ᶜ.card : ℝ)) / 2 = (A₀.card : ℝ) - (n : ℝ) / 2 := by linarith
    rw [heq]
    have habs : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ ε * Real.sqrt n := hbal.trans hCds_le
    calc ((A₀.card : ℝ) - (n : ℝ) / 2) ^ 2 = |(A₀.card : ℝ) - (n : ℝ) / 2| ^ 2 := (sq_abs _).symm
      _ ≤ (ε * Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ε ^ 2 * (Real.sqrt n ^ 2) := by ring
      _ = ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
  have hRch_le : (R.card.choose 2 : ℝ) ≤ ε ^ 2 * (n : ℝ) := by
    have hnat : R.card.choose 2 ≤ R.card * R.card := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h1 : (R.card.choose 2 : ℝ) ≤ (R.card : ℝ) ^ 2 := by
      have : (R.card.choose 2 : ℝ) ≤ (R.card : ℝ) * (R.card : ℝ) := by exact_mod_cast hnat
      linarith [sq (R.card : ℝ)]
    have h2 : (R.card : ℝ) ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
      calc (R.card : ℝ) ^ 2 ≤ (ε * Real.sqrt n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
        _ = ε ^ 2 * (Real.sqrt n ^ 2) := by ring
        _ = ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
    linarith
  have he_real : (n : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ) := by
    have hnat : n ^ 2 < 4 * G.edgeFinset.card := by omega
    have hr : ((n ^ 2 : ℕ) : ℝ) < 4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hnat
    push_cast at hr; linarith
  have hT_eq : (remT G A₀ R : ℝ) = (n : ℝ) + (remH G A₀ R : ℝ) + (remX G A₀ R : ℝ) := by
    unfold remT; push_cast; ring
  have hH_nn : (0 : ℝ) ≤ (remH G A₀ R : ℝ) := Nat.cast_nonneg _
  have hX_nn : (0 : ℝ) ≤ (remX G A₀ R : ℝ) := Nat.cast_nonneg _
  have hε2_half : ε ^ 2 ≤ 1 / 2 := by nlinarith only [hε_le, hε_pos]
  have hε2n : 2 * ε ^ 2 * (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hε2_half, hn_r]
  have hneg : ∑ z ∈ R, max (-(etaVal G A₀ z : ℝ)) 0 ≤ 4 * (remT G A₀ R : ℝ) := by
    linarith only [hid_upper, hch_eq, hd_sq, hRch_le, he_real, hsum_split, hpos_R, hT_eq, hH_nn,
      hX_nn, hε2n, hn_r]
  refine ⟨hneg, ?_⟩
  have hP₀_sub_R : P₀ ⊆ R := hP₀_sub.trans (hP_eq ▸ Finset.sdiff_subset)
  have hP₀_le_R : (P₀.card : ℝ) ≤ (R.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hP₀_sub_R)
  have hP₀_sum : (P₀.card : ℝ) * Δ ≤
      (∑ z ∈ P₀, max (-(etaVal G A₀ z : ℝ)) 0) + (P₀.card : ℝ) * ((R.card : ℝ) + 2) := by
    have hpw : ∀ z ∈ P₀, Δ ≤ max (-(etaVal G A₀ z : ℝ)) 0 + ((R.card : ℝ) + 2) := fun z hz => by
      have h1 := hP₀_eta z hz
      have h2 : -(etaVal G A₀ z : ℝ) ≤ max (-(etaVal G A₀ z : ℝ)) 0 := le_max_left _ _
      linarith only [h1, h2]
    calc (P₀.card : ℝ) * Δ = ∑ _z ∈ P₀, Δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ P₀, (max (-(etaVal G A₀ z : ℝ)) 0 + ((R.card : ℝ) + 2)) := Finset.sum_le_sum hpw
      _ = (∑ z ∈ P₀, max (-(etaVal G A₀ z : ℝ)) 0) + (P₀.card : ℝ) * ((R.card : ℝ) + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsub_sum : ∑ z ∈ P₀, max (-(etaVal G A₀ z : ℝ)) 0 ≤
      ∑ z ∈ R, max (-(etaVal G A₀ z : ℝ)) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hP₀_sub_R (fun _ _ _ => le_max_right _ _)
  have hR_add2 : (P₀.card : ℝ) * ((R.card : ℝ) + 2) ≤ (n : ℝ) := by
    have h1 : (P₀.card : ℝ) * ((R.card : ℝ) + 2) ≤ (ε * Real.sqrt n) * (ε * Real.sqrt n + 2) :=
      mul_le_mul (hP₀_le_R.trans hr_le) (by linarith only [hr_le])
        (add_nonneg (Nat.cast_nonneg _) (by norm_num))
        (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos))
    have hsq : (ε * Real.sqrt n) * (ε * Real.sqrt n) = ε ^ 2 * (n : ℝ) := by
      calc (ε * Real.sqrt n) * (ε * Real.sqrt n) = ε ^ 2 * (Real.sqrt n ^ 2) := by ring
        _ = ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
    have hsqn_le : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
    have h2 : ε ^ 2 * (n : ℝ) + 2 * ε * Real.sqrt n ≤ (n : ℝ) := by
      have ha : ε ^ 2 * (n : ℝ) ≤ (n : ℝ) / 2 := by nlinarith only [hε2_half, hn_r]
      have hb : 2 * ε * Real.sqrt n ≤ (n : ℝ) / 2 := by nlinarith only [hε_le, hε_pos, hsqn_le, hsqn_pos]
      linarith only [ha, hb]
    linarith only [h1, hsq, h2]
  linarith only [hP₀_sum, hsub_sum, hneg, hR_add2, hT_eq, hH_nn, hX_nn]

/-- Same-part contradiction helper for the 3-interval cap-exclusion proof (`EXACT.md` §4). -/
lemma cap_contra_same_part {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ R L : Finset (Fin n)} {FA FB : Finset (Sym2 (Fin n))}
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))} {s ε C_D C_d C_unm Δ t_i t_j : ℝ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hL_sub : L ⊆ R)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s)
    (hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n)
    (hΔ_nn : 0 ≤ Δ) (hΔ_le_n : Δ ≤ (1 + 2 * C_D) * ε * (n : ℝ))
    (hmiss_A : ∀ a ∈ A₀ \ R, (missingDeg G (A₀ \ R) a : ℝ) ≤ Δ)
    (hmiss_B : ∀ b ∈ A₀ᶜ \ R, (missingDeg G (A₀ᶜ \ R) b : ℝ) ≤ Δ)
    (hL_degA : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ \ R).filter (G.Adj u)).card)
    (hL_degB : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ᶜ \ R).filter (G.Adj u)).card)
    (hEA_sub_FA : (inducedOn G (A₀ \ R)).edgeFinset ⊆ FA)
    (hEB_sub_FB : (inducedOn G (A₀ᶜ \ R)).edgeFinset ⊆ FB)
    (hFA_sub_G : FA ⊆ G.edgeFinset) (hFB_sub_G : FB ⊆ G.edgeFinset)
    (hFA_end : ∀ e ∈ FA, ∃ a ∈ A₀ \ R, ∃ u ∈ A₀, e = s(a, u) ∧ (u ∈ A₀ \ R ∨ u ∈ R ∩ A₀))
    (hFB_end : ∀ e ∈ FB, ∃ b ∈ A₀ᶜ \ R, ∃ u ∈ A₀ᶜ, e = s(b, u) ∧ (u ∈ A₀ᶜ \ R ∨ u ∈ R ∩ A₀ᶜ))
    (hM_match : IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M)
    (hFA_unm : (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    (hFB_unm : (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    {x y : Fin n} (hxL : x ∈ L) (hyL : y ∈ L) (hxy : x ≠ y)
    (hti_pos : Real.sqrt n / ε ^ 2 ≤ t_i)
    (hti_hi : t_i ≤ (n : ℝ) / 50)
    (htj_hi : t_j ≤ t_i / 50)
    (hx_Bdeg : t_i / 3 ≤ (((A₀ᶜ \ R).filter (G.Adj x)).card : ℝ))
    (hx_Amiss : (((A₀ \ R).filter (fun a => ¬ G.Adj x a)).card : ℝ) ≤ t_i)
    (hy_Amiss : (((A₀ \ R).filter (fun a => ¬ G.Adj y a)).card : ℝ) ≤ t_j) :
    False := by
  let A := A₀ \ R
  let B := A₀ᶜ \ R
  let Δn := Nat.floor Δ
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  obtain ⟨hε_le, _hεsqn_ge, _hsqn_le_n, hεsqn_le, hCds_le, hCunm_s, h12CD, _hs_eq, _, _⟩ :=
    scale_bounds_of_eps hs hε_pos hCD hCd hCunm hε_eq hε_small hn
  have hsum_card : A₀.card + A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hA₀_lo : (n : ℝ) / 2 - C_d * s ≤ (A₀.card : ℝ) := by linarith only [(abs_le.mp hbal).1]
  have hB₀_lo : (n : ℝ) / 2 - C_d * s ≤ (A₀ᶜ.card : ℝ) := by linarith only [(abs_le.mp hbal).2, hsum_r]
  have hA_lo : (n : ℝ) / 2 - 2 * ε * Real.sqrt n ≤ (A.card : ℝ) := by
    have : A₀.card ≤ A.card + R.card := by
      have h1 : A₀ ⊆ A ∪ R := fun z hz => by
        by_cases hzR : z ∈ R; exact Finset.mem_union_right _ hzR
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzR⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have : (A₀.card : ℝ) ≤ (A.card : ℝ) + (R.card : ℝ) := by exact_mod_cast this
    linarith only [hA₀_lo, hCds_le, hr_le, this]
  have hB_lo : (n : ℝ) / 2 - 2 * ε * Real.sqrt n ≤ (B.card : ℝ) := by
    have : A₀ᶜ.card ≤ B.card + R.card := by
      have h1 : A₀ᶜ ⊆ B ∪ R := fun z hz => by
        by_cases hzR : z ∈ R; exact Finset.mem_union_right _ hzR
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzR⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have : (A₀ᶜ.card : ℝ) ≤ (B.card : ℝ) + (R.card : ℝ) := by exact_mod_cast this
    linarith only [hB₀_lo, hCds_le, hr_le, this]
  have hΔn_le : (Δn : ℝ) ≤ Δ := Nat.floor_le hΔ_nn
  have hΔ_small : Δ ≤ (n : ℝ) / 100 := by nlinarith only [hΔ_le_n, h12CD, hn_r]
  have hA_dense : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have hm : missingDeg G A z ≤ Δn := Nat.le_floor (hmiss_A z hz)
    have hadd := missingDeg_add_deg_eq G A hz; omega
  have hB_dense : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δn + 1 := fun z hz => by
    have hm : missingDeg G B z ≤ Δn := Nat.le_floor (hmiss_B z hz)
    have hadd := missingDeg_add_deg_eq G B hz; omega
  have hA_sz : 2 * Δn + ℓ + 12 < A.card := by
    have h1 : ((2 * Δn + ℓ + 12 : ℕ) : ℝ) < (A.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hA_lo, hεsqn_le, hn_r]
    exact_mod_cast h1
  have hB_sz : 2 * Δn + ℓ + 12 < B.card := by
    have h1 : ((2 * Δn + ℓ + 12 : ℕ) : ℝ) < (B.card : ℝ) := by
      push_cast; linarith only [hΔn_le, hΔ_small, hℓn, hB_lo, hεsqn_le, hn_r]
    exact_mod_cast h1
  let SB := B.filter (G.Adj x)
  let Etouch := (inducedOn G B).edgeFinset.filter (fun e => ∃ b ∈ SB, b ∈ e)
  have hEtouch_lo : (n : ℝ) * t_i / 18 ≤ (Etouch.card : ℝ) := by
    let ind : Fin n → ℕ := fun b => if b ∈ SB then 1 else 0
    have hsum := sum_edgeFinset_add_nat (inducedOn G B) ind
    have hle1 : ∑ e ∈ (inducedOn G B).edgeFinset,
        Sym2.lift ⟨fun u v => ind u + ind v, fun _ _ => add_comm _ _⟩ e ≤ 2 * Etouch.card := by
      have hpw : ∀ e ∈ (inducedOn G B).edgeFinset,
          Sym2.lift ⟨fun u v => ind u + ind v, fun _ _ => add_comm _ _⟩ e ≤
            if e ∈ Etouch then 2 else 0 := by
        intro e he
        induction e using Sym2.ind with | _ u v =>
          simp only [Sym2.lift_mk, ind, Etouch, Finset.mem_filter, Sym2.mem_iff]
          by_cases hu : u ∈ SB <;> by_cases hv : v ∈ SB
          · have : ∃ b ∈ SB, b = u ∨ b = v := ⟨u, hu, Or.inl rfl⟩
            simp [hu, hv, he, this]
          · have : ∃ b ∈ SB, b = u ∨ b = v := ⟨u, hu, Or.inl rfl⟩
            simp [hu, hv, he, this]
          · have : ∃ b ∈ SB, b = u ∨ b = v := ⟨v, hv, Or.inr rfl⟩
            simp [hu, hv, he, this]
          · have : ¬ ∃ b ∈ SB, b = u ∨ b = v := by
              rintro ⟨b, hb, rfl | rfl⟩; exact hu hb; exact hv hb
            simp [hu, hv, this]
      calc ∑ e ∈ (inducedOn G B).edgeFinset,
            Sym2.lift ⟨fun u v => ind u + ind v, fun _ _ => add_comm _ _⟩ e
          ≤ ∑ e ∈ (inducedOn G B).edgeFinset, (if e ∈ Etouch then 2 else 0) :=
            Finset.sum_le_sum hpw
        _ = 2 * Etouch.card := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
              mul_comm]
    have hdeg_B : ∀ b ∈ SB, (n : ℝ) / 3 ≤ ((inducedOn G B).degree b : ℝ) := fun b hb => by
      have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
      rw [inducedOn_degree]; simp only [hbB, ↓reduceIte]
      have hadd_r : (missingDeg G B b : ℝ) + ((B.filter (G.Adj b)).card : ℝ) + 1 = (B.card : ℝ) := by
        exact_mod_cast missingDeg_add_deg_eq G B hbB
      have hmb := hmiss_B b hbB
      linarith only [hadd_r, hmb, hB_lo, hΔ_small, hεsqn_le, hn_r]
    have hsum_ge : (SB.card : ℝ) * ((n : ℝ) / 3) ≤
        ((∑ v : Fin n, ind v * (inducedOn G B).degree v : ℕ) : ℝ) := by
      have hrew : ∑ v : Fin n, ind v * (inducedOn G B).degree v =
          ∑ b ∈ SB, (inducedOn G B).degree b := by
        have h1 : ∀ v : Fin n, ind v * (inducedOn G B).degree v =
            if v ∈ SB then (inducedOn G B).degree v else 0 := fun v => by
          dsimp only [ind]; split_ifs <;> simp
        simp_rw [h1, ← Finset.sum_filter]
        congr 1; ext v; simp
      rw [hrew, Nat.cast_sum]
      calc (SB.card : ℝ) * ((n : ℝ) / 3) = ∑ _b ∈ SB, ((n : ℝ) / 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ SB, ((inducedOn G B).degree b : ℝ) := Finset.sum_le_sum hdeg_B
    have h1_r : ((∑ v : Fin n, ind v * (inducedOn G B).degree v : ℕ) : ℝ) ≤ 2 * (Etouch.card : ℝ) := by
      rw [← hsum]; exact_mod_cast hle1
    have hmul : (t_i / 3) * ((n : ℝ) / 3) ≤ (SB.card : ℝ) * ((n : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hx_Bdeg (by linarith only [hn_r])
    linarith only [hmul, hsum_ge, h1_r]
  let Mint := M.filter (fun p =>
    p.1 ∈ (inducedOn G A).edgeFinset ∧ p.2 ∈ (inducedOn G B).edgeFinset)
  have hdef := internal_matching_deficit_bound hD hEA_sub_FA hEB_sub_FB hFA_sub_G hFB_sub_G
    hFA_end hFB_end hM_match hFA_unm hFB_unm
  have hMint_sub : Mint ⊆ M := Finset.filter_subset _ _
  have hMint_fst_inj : Set.InjOn Prod.fst (Mint : Set _) :=
    hM_match.2.1.mono (Finset.coe_subset.mpr hMint_sub)
  have hMint_snd_inj : Set.InjOn Prod.snd (Mint : Set _) :=
    hM_match.2.2.mono (Finset.coe_subset.mpr hMint_sub)
  let MB := Mint.image Prod.snd
  let Etouch_m := Etouch ∩ MB
  have hMB_sub : MB ⊆ (inducedOn G B).edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.2
  have hMB_card : MB.card = Mint.card := Finset.card_image_of_injOn hMint_snd_inj
  have hEtouch_loss : (Etouch.card : ℝ) - (Etouch_m.card : ℝ) ≤
      C_unm * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) := by
    have hsub : Etouch \ Etouch_m ⊆ (inducedOn G B).edgeFinset \ MB := by
      intro e he; rw [Finset.mem_sdiff] at he ⊢
      refine ⟨(Finset.mem_filter.mp he.1).1, fun hm => he.2 (Finset.mem_inter.mpr ⟨he.1, hm⟩)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset hMB_sub, hMB_card] at hle
    have hle1 : Etouch_m.card ≤ Etouch.card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : Mint.card ≤ (inducedOn G B).edgeFinset.card := hMB_card ▸ Finset.card_le_card hMB_sub
    have hle_r : ((Etouch.card - Etouch_m.card : ℕ) : ℝ) ≤
        (((inducedOn G B).edgeFinset.card - Mint.card : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at hle_r
    linarith [hdef.2.2.2]
  let MX := A.filter (fun a => ¬ G.Adj x a)
  let MY := A.filter (fun a => ¬ G.Adj y a)
  let BadA := (MX ×ˢ MX).image (fun p => s(p.1, p.2)) ∪
    MY.biUnion (fun a => A.image (fun a' => s(a, a')))
  have hEtouch_m_le : Etouch_m.card ≤ BadA.card := by
    let Mt := Mint.filter (fun p => p.2 ∈ Etouch)
    have hMt_img : Mt.image Prod.snd = Etouch_m := by
      ext e; simp only [Finset.mem_image, Mt, Finset.mem_filter, Etouch_m, Finset.mem_inter, MB]
      constructor
      · rintro ⟨p, ⟨hp, hpe⟩, rfl⟩; exact ⟨hpe, p, hp, rfl⟩
      · rintro ⟨hpe, p, hp, rfl⟩; exact ⟨p, ⟨hp, hpe⟩, rfl⟩
    have hMt_card : Mt.card = Etouch_m.card := by
      rw [← hMt_img, Finset.card_image_of_injOn (hMint_snd_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have hMt_fst : Mt.image Prod.fst ⊆ BadA := by
      intro eA heA
      rcases Finset.mem_image.mp heA with ⟨p, hpMt, rfl⟩
      rw [Finset.mem_filter] at hpMt
      have hpMint := hpMt.1; have hp2Et := hpMt.2
      rw [Finset.mem_filter] at hpMint hp2Et
      have hnc : ¬ Compatible G ℓ p.1 p.2 := (hM_match.1 p hpMint.1).2.2
      rcases p with ⟨e₁, e₂⟩
      induction e₁ using Sym2.ind with | _ a a' =>
        induction e₂ using Sym2.ind with | _ b b' =>
          have h1 := (mem_inducedOn_edgeFinset G A a a').mp hpMint.2.1
          have h2 := (mem_inducedOn_edgeFinset G B b b').mp hpMint.2.2
          let U : Finset (Fin n) := {x, y}
          have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
          have hU_sub_L : U ⊆ L := fun z hz => by
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hxL; exact hyL
          have hdisj_UA : Disjoint U A := Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (hL_sub (hU_sub_L h1))
          have hdisj_UB : Disjoint U B := Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (hL_sub (hU_sub_L h1))
          have hcond := label_implication_five G A B U Δn ℓ hℓ7 hdisj_AB hdisj_UA hdisj_UB
            hA_dense hB_dense hA_sz hB_sz (fun u hu => hL_degA u (hU_sub_L hu))
            (fun u hu => hL_degB u (hU_sub_L hu))
            h1.2.1 h1.2.2 h2.2.1 h2.2.2 h1.1 h2.1 hnc
          obtain ⟨w, hwSB, hwmem⟩ := hp2Et.2
          have hwx : G.Adj x w := (Finset.mem_filter.mp hwSB).2
          have hx_in_U : x ∈ U := by simp [U]
          have hy_in_U : y ∈ U := by simp [U]
          have hcases : (¬ G.Adj x a ∧ ¬ G.Adj x a') ∨ ¬ G.Adj y a ∨ ¬ G.Adj y a' := by
            by_cases hxa : G.Adj x a
            · right; right; intro hya'
              have hxSa : x ∈ U.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hx_in_U, hxa.symm⟩
              have hySa' : y ∈ U.filter (G.Adj a') := Finset.mem_filter.mpr ⟨hy_in_U, hya'.symm⟩
              rcases Sym2.mem_iff.mp hwmem with hwb | hwb'
              · have hxSb : x ∈ U.filter (G.Adj b) := Finset.mem_filter.mpr ⟨hx_in_U, hwb ▸ hwx.symm⟩
                have hmem := hcond.1 x hxSa hxSb
                  (@Finset.mem_union_left _ (fun u v => Classical.propDecidable (u = v)) _ _ _ hySa')
                simp only [Finset.mem_singleton] at hmem
                exact hxy hmem.symm
              · have hxSb' : x ∈ U.filter (G.Adj b') := Finset.mem_filter.mpr ⟨hx_in_U, hwb' ▸ hwx.symm⟩
                have hmem := hcond.2.1 x hxSa hxSb'
                  (@Finset.mem_union_left _ (fun u v => Classical.propDecidable (u = v)) _ _ _ hySa')
                simp only [Finset.mem_singleton] at hmem
                exact hxy hmem.symm
            · by_cases hxa' : G.Adj x a'
              · right; left; intro hya
                have hxSa' : x ∈ U.filter (G.Adj a') := Finset.mem_filter.mpr ⟨hx_in_U, hxa'.symm⟩
                have hySa : y ∈ U.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hy_in_U, hya.symm⟩
                rcases Sym2.mem_iff.mp hwmem with hwb | hwb'
                · have hxSb : x ∈ U.filter (G.Adj b) := Finset.mem_filter.mpr ⟨hx_in_U, hwb ▸ hwx.symm⟩
                  have hmem := hcond.2.2.1 x hxSa' hxSb
                    (@Finset.mem_union_left _ (fun u v => Classical.propDecidable (u = v)) _ _ _ hySa)
                  simp only [Finset.mem_singleton] at hmem
                  exact hxy hmem.symm
                · have hxSb' : x ∈ U.filter (G.Adj b') := Finset.mem_filter.mpr ⟨hx_in_U, hwb' ▸ hwx.symm⟩
                  have hmem := hcond.2.2.2 x hxSa' hxSb'
                    (@Finset.mem_union_left _ (fun u v => Classical.propDecidable (u = v)) _ _ _ hySa)
                  simp only [Finset.mem_singleton] at hmem
                  exact hxy hmem.symm
              · exact Or.inl ⟨hxa, hxa'⟩
          rcases hcases with ⟨hxa, hxa'⟩ | hya | hya'
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, a'),
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1.2.1, hxa⟩,
                Finset.mem_filter.mpr ⟨h1.2.2, hxa'⟩⟩, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,
              Finset.mem_filter.mpr ⟨h1.2.1, hya⟩,
              Finset.mem_image.mpr ⟨a', h1.2.2, rfl⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a',
              Finset.mem_filter.mpr ⟨h1.2.2, hya'⟩,
              Finset.mem_image.mpr ⟨a, h1.2.1, Sym2.eq_swap⟩⟩)
    rw [← hMt_card, ← Finset.card_image_of_injOn (hMint_fst_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    exact Finset.card_le_card hMt_fst
  have hBadA_card : (BadA.card : ℝ) ≤ t_i ^ 2 + (n : ℝ) * t_j := by
    have h1 : BadA.card ≤ MX.card * MX.card + MY.card * A.card := by
      have ha : ((MX ×ˢ MX).image (fun p => s(p.1, p.2))).card ≤ MX.card * MX.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product])
      have hb : (MY.biUnion (fun a => A.image (fun a' => s(a, a')))).card ≤ MY.card * A.card := by
        calc (MY.biUnion (fun a => A.image (fun a' => s(a, a')))).card
            ≤ ∑ a ∈ MY, (A.image (fun a' => s(a, a'))).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ MY, A.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = MY.card * A.card := by simp
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)
    have hA_le_n : A.card ≤ n := by
      calc A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have h1_r : (BadA.card : ℝ) ≤ (MX.card : ℝ) ^ 2 + (MY.card : ℝ) * (n : ℝ) := by
      have h2 : BadA.card ≤ MX.card * MX.card + MY.card * n :=
        h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hA_le_n) _)
      have h2_r : (BadA.card : ℝ) ≤ (MX.card : ℝ) * (MX.card : ℝ) + (MY.card : ℝ) * (n : ℝ) := by
        exact_mod_cast h2
      linarith [sq (MX.card : ℝ)]
    have hMX_sq : (MX.card : ℝ) ^ 2 ≤ t_i ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hx_Amiss 2
    have hMY_mul : (MY.card : ℝ) * (n : ℝ) ≤ t_j * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hy_Amiss (by linarith only [hn_r])
    linarith only [h1_r, hMX_sq, hMY_mul]
  have hEtouch_m_r : (Etouch_m.card : ℝ) ≤ t_i ^ 2 + (n : ℝ) * t_j :=
    (Nat.cast_le.mpr hEtouch_m_le).trans hBadA_card
  have hti_nn : 0 ≤ t_i := le_trans (by positivity) hti_pos
  have herr_loss : C_unm * (n : ℝ) * s + (R.card : ℝ) * (n : ℝ) ≤ (2 / 1000) * (n : ℝ) * t_i := by
    have h1 : C_unm * s + (R.card : ℝ) ≤ 2 * (ε * Real.sqrt n) := by
      have : C_unm * s ≤ (C_D + C_unm) * s := by nlinarith only [hCD, hs]
      linarith only [this, hCunm_s, hr_le]
    have h2 : ε * Real.sqrt n ≤ ε ^ 3 * t_i := by
      have hmul : ε ^ 3 * (Real.sqrt n / ε ^ 2) = ε * Real.sqrt n := by field_simp
      have h3 : ε ^ 3 * (Real.sqrt n / ε ^ 2) ≤ ε ^ 3 * t_i :=
        mul_le_mul_of_nonneg_left hti_pos (by positivity)
      linarith only [hmul, h3]
    have hε3 : ε ^ 3 ≤ 1 / 1000 := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε_le, hε_pos]
      nlinarith only [hε2, hε_le, hε_pos]
    have h2' : C_unm * s + (R.card : ℝ) ≤ (2 / 1000) * t_i := by
      nlinarith only [h1, h2, hε3, hti_nn]
    nlinarith only [h2', hn_r]
  have hti_sq : t_i ^ 2 ≤ (1 / 50) * (n : ℝ) * t_i := by nlinarith only [hti_hi, hti_nn]
  have htj_term : (n : ℝ) * t_j ≤ (1 / 50) * (n : ℝ) * t_i := by nlinarith only [htj_hi, hn_r]
  have hnti_pos : 0 < (n : ℝ) * t_i := by
    have hpos1 : 0 < Real.sqrt n / ε ^ 2 := by positivity
    nlinarith only [hpos1, hti_pos, hn_r]
  linarith only [hEtouch_lo, hEtouch_loss, hEtouch_m_r, herr_loss, hti_sq, htj_term, hnti_pos]

/-- Symmetric B-side specialization of `cap_contra_same_part`. -/
lemma cap_contra_same_part_B {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {A₀ R L : Finset (Fin n)} {FA FB : Finset (Sym2 (Fin n))}
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))} {s ε C_D C_d C_unm Δ t_i t_j : ℝ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_small : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000)
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hL_sub : L ⊆ R)
    (hD : (editDistToTwoCliques G A₀ : ℝ) ≤ C_D * (n : ℝ) * s)
    (hbal : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s)
    (hr_le : (R.card : ℝ) ≤ ε * Real.sqrt n)
    (hΔ_nn : 0 ≤ Δ) (hΔ_le_n : Δ ≤ (1 + 2 * C_D) * ε * (n : ℝ))
    (hmiss_A : ∀ a ∈ A₀ \ R, (missingDeg G (A₀ \ R) a : ℝ) ≤ Δ)
    (hmiss_B : ∀ b ∈ A₀ᶜ \ R, (missingDeg G (A₀ᶜ \ R) b : ℝ) ≤ Δ)
    (hL_degA : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ \ R).filter (G.Adj u)).card)
    (hL_degB : ∀ u ∈ L, Nat.floor Δ + 11 ≤ ((A₀ᶜ \ R).filter (G.Adj u)).card)
    (hEA_sub_FA : (inducedOn G (A₀ \ R)).edgeFinset ⊆ FA)
    (hEB_sub_FB : (inducedOn G (A₀ᶜ \ R)).edgeFinset ⊆ FB)
    (hFA_sub_G : FA ⊆ G.edgeFinset) (hFB_sub_G : FB ⊆ G.edgeFinset)
    (hFA_end : ∀ e ∈ FA, ∃ a ∈ A₀ \ R, ∃ u ∈ A₀, e = s(a, u) ∧ (u ∈ A₀ \ R ∨ u ∈ R ∩ A₀))
    (hFB_end : ∀ e ∈ FB, ∃ b ∈ A₀ᶜ \ R, ∃ u ∈ A₀ᶜ, e = s(b, u) ∧ (u ∈ A₀ᶜ \ R ∨ u ∈ R ∩ A₀ᶜ))
    (hM_match : IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M)
    (hFA_unm : (FA.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    (hFB_unm : (FB.card : ℝ) - (M.card : ℝ) ≤ C_unm * (n : ℝ) * s)
    {x y : Fin n} (hxL : x ∈ L) (hyL : y ∈ L) (hxy : x ≠ y)
    (hti_pos : Real.sqrt n / ε ^ 2 ≤ t_i)
    (hti_hi : t_i ≤ (n : ℝ) / 50)
    (htj_hi : t_j ≤ t_i / 50)
    (hx_Adeg : t_i / 3 ≤ (((A₀ \ R).filter (G.Adj x)).card : ℝ))
    (hx_Bmiss : (((A₀ᶜ \ R).filter (fun b => ¬ G.Adj x b)).card : ℝ) ≤ t_i)
    (hy_Bmiss : (((A₀ᶜ \ R).filter (fun b => ¬ G.Adj y b)).card : ℝ) ≤ t_j) :
    False := by
  have hdist_eq : editDistToTwoCliques G A₀ᶜ = editDistToTwoCliques G A₀ := by
    unfold editDistToTwoCliques; congr 1; ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_symmDiff]
      rw [mem_twoCliqueGraph_edgeFinset, mem_twoCliqueGraph_edgeFinset]
      simp only [Finset.mem_compl]; tauto
  have hsum_card : A₀.card + A₀ᶜ.card = n := by simp [Fintype.card_fin]
  have hsum_r : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hbal' : |(A₀ᶜ.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s := by
    have : (A₀ᶜ.card : ℝ) - (n : ℝ) / 2 = -((A₀.card : ℝ) - (n : ℝ) / 2) := by linarith only [hsum_r]
    rw [this, abs_neg]; exact hbal
  let M' := M.image Prod.swap
  have hM'_card : M'.card = M.card := Finset.card_image_of_injective M Prod.swap_injective
  have hM'_match : IsBipartiteMatching FB FA (fun a b => ¬ Compatible G ℓ a b) M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hm := hM_match.1 q hq; exact ⟨hm.2.1, hm.1, fun hc => hm.2.2 hc.symm⟩
    · intro p₁ h1 p₂ h2 hfst
      rcases Finset.mem_image.mp h1 with ⟨q₁, hq1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, hq2, rfl⟩
      exact congrArg Prod.swap (hM_match.2.2 hq1 hq2 hfst)
    · intro p₁ h1 p₂ h2 hsnd
      rcases Finset.mem_image.mp h1 with ⟨q₁, hq1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, hq2, rfl⟩
      exact congrArg Prod.swap (hM_match.2.1 hq1 hq2 hsnd)
  exact cap_contra_same_part (A₀ := A₀ᶜ) hs hε_pos hCD hCd hCunm hε_eq hε_small hn hℓ7 hℓn
    hL_sub (hdist_eq ▸ hD) hbal' hr_le hΔ_nn hΔ_le_n hmiss_B (by simpa only [compl_compl] using hmiss_A)
    hL_degB (by simpa only [compl_compl] using hL_degA) hEB_sub_FB
    (fun e he => hEA_sub_FA (by
      induction e using Sym2.ind with | _ u v =>
        rw [mem_inducedOn_edgeFinset] at he ⊢
        simpa only [compl_compl] using he)) hFB_sub_G hFA_sub_G hFB_end
    (by simpa only [compl_compl] using hFA_end) hM'_match (by rw [hM'_card]; exact hFB_unm)
    (by rw [hM'_card]; exact hFA_unm) hxL hyL hxy hti_pos hti_hi htj_hi
    (by simpa only [compl_compl] using hx_Adeg) hx_Bmiss hy_Bmiss


end RainbowSevenCycle
