import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleCutVertex
import Conjectures.RainbowSevenCycleExactHelpers
import Conjectures.RainbowSevenCycleExactSetup
import Conjectures.RainbowSevenCycleExactRemoval
import Conjectures.RainbowSevenCycleExactBound
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cut-vertex assertion, exact odd-cycle threshold, and extremal graphs (`EXACT.md` §§1, 6)

Exports:
- `exact_odd_cycle_threshold_of_stability`: exact threshold and full extremal characterization
  for all odd `7 ≤ ℓ ≤ c n` and `1 ≤ j ≤ c n` (`EXACT.md` Theorem).
- `exact_one_extra_edge_threshold_of_stability`: specialization to `j = 1` (`E = ⌊n²/4⌋ + 1`).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

private lemma insert_fin_eq_classical {n : ℕ} (v : Fin n) (S : Finset (Fin n)) :
    @insert (Fin n) (Finset (Fin n))
      (@Finset.instInsert (Fin n) (fun a b => Classical.propDecidable (a = b))) v S =
    insert v S := by
  ext x; simp only [Finset.mem_insert]

/-- Bridge between `(inducedOn G S).edgeFinset` and `blockEdges G S`. -/
private lemma inducedOn_edgeFinset_eq_blockEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    (inducedOn G S).edgeFinset = blockEdges G S := by
  ext e
  induction e using Sym2.ind with | _ u v =>
    rw [mem_inducedOn_edgeFinset, blockEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      refine ⟨hadj, fun w hw => ?_⟩
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    · rintro ⟨hadj, hmem⟩
      exact ⟨hadj, hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v)⟩

/-- Real edge-excess inequality derived from `edge_count_removal_identity` (2),
`choose_two_add_real`, balance `hbal`, and `n² / 4 < e(G)`. -/
private lemma edge_excess_lower_bound_of_core {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (he_gt : n ^ 2 / 4 < G.edgeFinset.card) :
    (n : ℝ) / 2 ≤
      (remX G D.A₀ D.R : ℝ) - (remH G D.A₀ D.R : ℝ) +
      (∑ z ∈ D.R, (etaVal G D.A₀ z : ℝ)) + (C_d * s) ^ 2 + (D.R.card : ℝ) ^ 2 := by
  have hid := edge_count_removal_identity G D.A₀ D.R
  have hid_r : |((G.edgeFinset.card : ℝ) - ((D.A₀.card.choose 2 + D.A₀ᶜ.card.choose 2 : ℕ) : ℝ)
      - (remX G D.A₀ D.R : ℝ) + (remH G D.A₀ D.R : ℝ)
      - ∑ z ∈ D.R, (etaVal G D.A₀ z : ℝ))| ≤ (D.R.card.choose 2 : ℝ) := by
    unfold remX remH
    have hcast : (((G.edgeFinset.card : ℤ) - ((D.A₀.card.choose 2 + D.A₀ᶜ.card.choose 2 : ℕ) : ℤ)
        - ((crossOn G (D.A₀ \ D.R) (D.A₀ᶜ \ D.R)).edgeFinset.card : ℤ)
        + (((missingOn G (D.A₀ \ D.R)).edgeFinset.card + (missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℕ) : ℤ)
        - ∑ z ∈ D.R, etaVal G D.A₀ z : ℤ) : ℝ) =
        (G.edgeFinset.card : ℝ) - ((D.A₀.card.choose 2 + D.A₀ᶜ.card.choose 2 : ℕ) : ℝ)
        - ((crossOn G (D.A₀ \ D.R) (D.A₀ᶜ \ D.R)).edgeFinset.card : ℝ)
        + (((missingOn G (D.A₀ \ D.R)).edgeFinset.card + (missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℕ) : ℝ)
        - ∑ z ∈ D.R, (etaVal G D.A₀ z : ℝ) := by push_cast; rfl
    rw [← hcast, ← Int.cast_abs]
    exact_mod_cast hid
  have hsum_card : D.A₀.card + D.A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (D.A₀.card : ℝ) + (D.A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hch := choose_two_add_real D.A₀.card D.A₀ᶜ.card
  rw [hsum_card] at hch
  have hdiff_eq : ((D.A₀.card : ℝ) - (D.A₀ᶜ.card : ℝ)) / 2 = (D.A₀.card : ℝ) - (n : ℝ) / 2 := by
    linarith
  have hsq_le : (((D.A₀.card : ℝ) - (D.A₀ᶜ.card : ℝ)) / 2) ^ 2 ≤ (C_d * s) ^ 2 := by
    rw [hdiff_eq]
    have h1 := abs_le.mp D.hbal
    nlinarith [sq_nonneg (C_d * s)]
  have hRch_le : (D.R.card.choose 2 : ℝ) ≤ (D.R.card : ℝ) ^ 2 := by
    have h1 : D.R.card.choose 2 ≤ D.R.card * D.R.card := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : (D.R.card.choose 2 : ℝ) ≤ (D.R.card : ℝ) * (D.R.card : ℝ) := by exact_mod_cast h1
    nlinarith
  have he_r : (n : ℝ) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) := by
    have hnat : n ^ 2 ≤ 4 * G.edgeFinset.card := by omega
    have hnat_r : (n : ℝ) ^ 2 ≤ 4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hupper := (abs_le.mp hid_r).2
  linarith

/-- `EXACT.md` §6 step 1: `T ≤ 2000 n` (using `two_sided_crossing_bound` with `useActive = true`). -/
private lemma remT_le_2000_n {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_tiny : (C_D + C_d + C_unm + 1) * ε ≤ 1 / (10 ^ 27 : ℝ))
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (he_gt : n ^ 2 / 4 < G.edgeFinset.card) :
    (remT G D.A₀ D.R : ℝ) ≤ 2000 * (n : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith only [this]
  have hε_le : ε ≤ 1 / (10 ^ 27 : ℝ) := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have h1 : C_d * ε ≤ 1 / 1000 := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
    have h2 : (C_d * ε) * ε ≤ 1 := by nlinarith only [h1, hε_le, hε_pos, hCd]
    calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have hε_eta : ((200 / (1 / 100 : ℝ)) ^ 2 + 1000) * (C_D + C_d + C_unm + 1) * ε ≤
      (1 / 100 : ℝ) / 1000 := by
    have h1 : ((200 / (1 / 100 : ℝ)) ^ 2 + 1000 : ℝ) = 400001000 := by norm_num
    rw [h1]; nlinarith only [hε_tiny]
  have hcross := two_sided_crossing_bound D true hs hε_pos hCD hCd hCunm hε_eq hn hℓ7 hℓn
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) ≤ 1) hε_eta
    (fun _ => by
      have h2000 : (20 / (1 / 100 : ℝ)) = 2000 := by norm_num
      rw [h2000]; linarith only [hgt])
  simp only [↓reduceIte] at hcross
  have hexcess := edge_excess_lower_bound_of_core D he_gt
  -- Split `∑ z ∈ R, etaVal` into `L`, `P₀`, and `P \ P₀`
  have hR_split : ∑ z ∈ D.R, (etaVal G D.A₀ z : ℝ) =
      (∑ z ∈ D.L, (etaVal G D.A₀ z : ℝ)) + (∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ)) := by
    have hu : D.L ∪ D.P = D.R := by
      rw [D.hP_eq]; exact Finset.union_sdiff_of_subset D.hL_sub
    have hd : Disjoint D.L D.P := by
      rw [D.hP_eq]; exact Finset.disjoint_sdiff
    rw [← hu, Finset.sum_union hd]
  have hP0_sub : D.P₀ ⊆ D.P := D.hP₀_eq ▸ Finset.filter_subset _ _
  have hP_split : ∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ) =
      (∑ z ∈ D.P₀, (etaVal G D.A₀ z : ℝ)) + (∑ z ∈ D.P \ D.P₀, (etaVal G D.A₀ z : ℝ)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP0_sub]
  have hL_sum : ∑ z ∈ D.L, (etaVal G D.A₀ z : ℝ) ≤ (n : ℝ) := by
    let Upos := D.L.filter (fun z => (0 : ℤ) < etaVal G D.A₀ z)
    have h1 : ∑ z ∈ D.L, (etaVal G D.A₀ z : ℝ) ≤ ∑ z ∈ Upos, (etaVal G D.A₀ z : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not D.L (fun z => (0 : ℤ) < etaVal G D.A₀ z)]
      have hneg : ∑ z ∈ D.L.filter (fun z => ¬ (0 : ℤ) < etaVal G D.A₀ z), (etaVal G D.A₀ z : ℝ) ≤ 0 :=
        Finset.sum_nonpos fun z hz => by
          have := (Finset.mem_filter.mp hz).2
          exact_mod_cast (by omega : etaVal G D.A₀ z ≤ 0)
      linarith
    have h2 := D.hlabel_bound Upos (Finset.filter_subset _ _)
    have h3 : max (0 : ℝ) (3 - (Upos.card : ℝ)) ≤ 3 :=
      max_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) Upos.card])
    have ha : (n : ℝ) / 4 * max (0 : ℝ) (3 - (Upos.card : ℝ)) ≤ 3 / 4 * (n : ℝ) := by
      nlinarith only [h3, hn_r]
    have hε2 : ε ^ 2 ≤ 1 / 1000000 := by nlinarith only [hε_le, hε_pos]
    have hb : 30 * ε ^ 2 * (n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hε2, hn_r]
    linarith only [h1, h2, ha, hb]
  have hP_sum : ∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ) ≤ -(D.P₀.card : ℝ) * D.Δ + (n : ℝ) / 10 := by
    have h1 : ∑ z ∈ D.P₀, (etaVal G D.A₀ z : ℝ) ≤
        -(D.P₀.card : ℝ) * D.Δ + (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) := by
      calc ∑ z ∈ D.P₀, (etaVal G D.A₀ z : ℝ)
          ≤ ∑ _z ∈ D.P₀, (-D.Δ + (D.R.card : ℝ) + 2) := Finset.sum_le_sum fun z hz => D.hP₀_eta z hz
        _ = (D.P₀.card : ℝ) * (-D.Δ + (D.R.card : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = -(D.P₀.card : ℝ) * D.Δ + (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) := by ring
    have h2 : ∑ z ∈ D.P \ D.P₀, (etaVal G D.A₀ z : ℝ) ≤
        ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) := by
      calc ∑ z ∈ D.P \ D.P₀, (etaVal G D.A₀ z : ℝ)
          ≤ ∑ _z ∈ D.P \ D.P₀, (Real.sqrt n + (D.R.card : ℝ)) :=
            Finset.sum_le_sum fun z hz => D.hP_eta z (Finset.sdiff_subset hz)
        _ = ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hP0_le_R : (D.P₀.card : ℝ) ≤ (D.R.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hP0_sub.trans (D.hP_eq ▸ Finset.sdiff_subset)))
    have hPP0_le_R : ((D.P \ D.P₀).card : ℝ) ≤ (D.R.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset.trans (D.hP_eq ▸ Finset.sdiff_subset)))
    have hRsq : (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) ≤ (n : ℝ) / 20 := by
      have hsqn_ge : (30000 : ℝ) ≤ Real.sqrt n := by
        have hsq : (30000 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hn_r]
        nlinarith only [hsq, hsqn_sq, hsqn_pos]
      have h3 : (D.R.card : ℝ) ≤ ε * Real.sqrt n := D.hr_le
      have h4 : Real.sqrt n + (D.R.card : ℝ) + 2 ≤ 2 * Real.sqrt n := by
        nlinarith only [h3, hε_le, hsqn_ge]
      have h5 : (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) ≤
          (ε * Real.sqrt n) * (2 * Real.sqrt n) :=
        mul_le_mul h3 h4
          (add_nonneg (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg _)) (by norm_num))
          (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos))
      have h6 : (ε * Real.sqrt n) * (2 * Real.sqrt n) = 2 * ε * (n : ℝ) := by
        calc (ε * Real.sqrt n) * (2 * Real.sqrt n) = 2 * ε * (Real.sqrt n ^ 2) := by ring
          _ = 2 * ε * (n : ℝ) := by rw [hsqn_sq]
      nlinarith only [h5, h6, hε_le, hn_r]
    have hm1 : (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) ≤
        (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) :=
      mul_le_mul hP0_le_R (by linarith only [hsqn_pos])
        (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
    have hm2 : ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) ≤
        (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) :=
      mul_le_mul hPP0_le_R (by norm_num)
        (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith only [hP_split, h1, h2, hm1, hm2, hRsq]
  have hsq_err : (C_d * s) ^ 2 + (D.R.card : ℝ) ^ 2 ≤ (n : ℝ) / 10 := by
    have h1 : (C_d * s) ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hCds_le 2
    have h2 : (D.R.card : ℝ) ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) D.hr_le 2
    have h3 : (ε * Real.sqrt n) ^ 2 = ε ^ 2 * (n : ℝ) := by
      calc (ε * Real.sqrt n) ^ 2 = ε ^ 2 * (Real.sqrt n ^ 2) := by ring
        _ = ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
    have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith only [hε_le, hε_pos]
    nlinarith only [h1, h2, h3, hε2, hn_r]
  have hT_eq : (remT G D.A₀ D.R : ℝ) = (n : ℝ) + (remH G D.A₀ D.R : ℝ) + (remX G D.A₀ D.R : ℝ) := by
    unfold remT; push_cast; ring
  have hP0Δ_nn : 0 ≤ (D.P₀.card : ℝ) * D.Δ := mul_nonneg (Nat.cast_nonneg _) D.hΔ_nn
  -- `0 ≤ -(1/4) H - (1/2) |P₀| Δ + (1/100) T + (6/5) n`, contradicting `T > 2000 n`!
  linarith

/-- `EXACT.md` §6 steps 2–3: once `T ≤ 2000 n`, applying `two_sided_crossing_bound` with
`useActive = false` forces `L = {v}` and uniform missing degree `≤ n / 100` in both
`insert v (A₀.erase v)` and `insert v (A₀ᶜ.erase v)`. -/
private lemma uniform_density_of_core {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_tiny : (C_D + C_d + C_unm + 1) * ε ≤ 1 / (10 ^ 27 : ℝ))
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (he_gt : n ^ 2 / 4 < G.edgeFinset.card)
    (hT_le : (remT G D.A₀ D.R : ℝ) ≤ 2000 * (n : ℝ)) :
    ∃ v : Fin n,
      let A' := D.A₀.erase v
      let B' := D.A₀ᶜ.erase v
      (∀ u ∈ insert v A', missingDeg G (insert v A') u ≤ n / 100) ∧
      (∀ u ∈ insert v B', missingDeg G (insert v B') u ≤ n / 100) := by
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith only [hn_r])
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith only [hn_r])
  have hsqn_ge : (30000 : ℝ) ≤ Real.sqrt n := by
    have hsq : (30000 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hn_r]
    nlinarith only [hsq, hsqn_sq, hsqn_pos]
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith only [this]
  have hε_le : ε ≤ 1 / (10 ^ 27 : ℝ) := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
  have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have h1 : C_d * ε ≤ 1 / 1000 := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
    have h2 : (C_d * ε) * ε ≤ 1 := by nlinarith only [h1, hε_le, hε_pos, hCd]
    calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have hCds_small : C_d * s ≤ (n : ℝ) / 10000 := by
    have h1 : ε * Real.sqrt n ≤ (n : ℝ) / 10000 := by nlinarith only [hε_le, hsqn_le_n, hε_pos, hsqn_pos]
    linarith only [hCds_le, h1]
  have hΔ_tiny : D.Δ ≤ (n : ℝ) / 10000 := by
    have h1 : (1 + 2 * C_D) * ε ≤ 1 / 10000 := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
    nlinarith only [D.hΔ_le_n, h1, hn_r]
  have hR_tiny : (D.R.card : ℝ) ≤ (n : ℝ) / 10000 := by
    have h1 : ε * Real.sqrt n ≤ (n : ℝ) / 10000 := by nlinarith only [hε_le, hsqn_le_n, hε_pos, hsqn_pos]
    linarith only [D.hr_le, h1]
  have hsqn_tiny : Real.sqrt n ≤ (n : ℝ) / 10000 := by
    have h1 : (10000 : ℝ) * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n := by nlinarith only [hsqn_ge, hsqn_pos]
    linarith only [h1, hsqn_sq]
  have hε2_tiny : ε ^ 2 ≤ 1 / 100000000 := by nlinarith only [hε_le, hε_pos]
  have h30ε2 : 30 * ε ^ 2 * (n : ℝ) ≤ (n : ℝ) / 10000 := by nlinarith only [hε2_tiny, hn_r]
  have hε_eta : ((200 / (1 / 2000000 : ℝ)) ^ 2 + 1000) * (C_D + C_d + C_unm + 1) * ε ≤
      (1 / 2000000 : ℝ) / 1000 := by
    have h1 : ((200 / (1 / 2000000 : ℝ)) ^ 2 + 1000 : ℝ) = 160000000000001000 := by norm_num
    rw [h1]; nlinarith only [hε_tiny]
  have hcross := two_sided_crossing_bound D false hs hε_pos hCD hCd hCunm hε_eq hn hℓ7 hℓn
    (by norm_num : (0 : ℝ) < 1 / 2000000) (by norm_num : (1 / 2000000 : ℝ) ≤ 1) hε_eta
    (fun h => absurd h Bool.false_ne_true)
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hcross
  have hXH : (remX G D.A₀ D.R : ℝ) - (remH G D.A₀ D.R : ℝ) ≤
      (1 / 2 : ℝ) * (D.P₀.card : ℝ) * D.Δ + (n : ℝ) / 1000 := by linarith
  have hexcess := edge_excess_lower_bound_of_core D he_gt
  have hR_split : ∑ z ∈ D.R, (etaVal G D.A₀ z : ℝ) =
      (∑ z ∈ D.L, (etaVal G D.A₀ z : ℝ)) + (∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ)) := by
    have hu : D.L ∪ D.P = D.R := by rw [D.hP_eq]; exact Finset.union_sdiff_of_subset D.hL_sub
    have hd : Disjoint D.L D.P := by rw [D.hP_eq]; exact Finset.disjoint_sdiff
    rw [← hu, Finset.sum_union hd]
  have hP0_sub : D.P₀ ⊆ D.P := D.hP₀_eq ▸ Finset.filter_subset _ _
  have hP_split : ∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ) =
      (∑ z ∈ D.P₀, (etaVal G D.A₀ z : ℝ)) + (∑ z ∈ D.P \ D.P₀, (etaVal G D.A₀ z : ℝ)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP0_sub]
  have hR_small : (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) ≤ (n : ℝ) / 10000 := by
    have h4 : Real.sqrt n + (D.R.card : ℝ) + 2 ≤ 2 * Real.sqrt n := by
      nlinarith only [D.hr_le, hε_le, hsqn_ge]
    have h5 : (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) ≤
        (ε * Real.sqrt n) * (2 * Real.sqrt n) :=
      mul_le_mul D.hr_le h4
        (add_nonneg (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg _)) (by norm_num))
        (mul_nonneg (le_of_lt hε_pos) (le_of_lt hsqn_pos))
    have h6 : (ε * Real.sqrt n) * (2 * Real.sqrt n) = 2 * ε * (n : ℝ) := by
      calc (ε * Real.sqrt n) * (2 * Real.sqrt n) = 2 * ε * (Real.sqrt n ^ 2) := by ring
        _ = 2 * ε * (n : ℝ) := by rw [hsqn_sq]
    nlinarith only [h5, h6, hε_le, hn_r]
  have hP_upper : ∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ) ≤ -(D.P₀.card : ℝ) * D.Δ + (n : ℝ) / 10000 := by
    have h1 : ∑ z ∈ D.P₀, (etaVal G D.A₀ z : ℝ) ≤
        -(D.P₀.card : ℝ) * D.Δ + (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) := by
      calc ∑ z ∈ D.P₀, (etaVal G D.A₀ z : ℝ)
          ≤ ∑ _z ∈ D.P₀, (-D.Δ + (D.R.card : ℝ) + 2) := Finset.sum_le_sum fun z hz => D.hP₀_eta z hz
        _ = (D.P₀.card : ℝ) * (-D.Δ + (D.R.card : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = -(D.P₀.card : ℝ) * D.Δ + (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) := by ring
    have h2 : ∑ z ∈ D.P \ D.P₀, (etaVal G D.A₀ z : ℝ) ≤
        ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) := by
      calc ∑ z ∈ D.P \ D.P₀, (etaVal G D.A₀ z : ℝ)
          ≤ ∑ _z ∈ D.P \ D.P₀, (Real.sqrt n + (D.R.card : ℝ)) :=
            Finset.sum_le_sum fun z hz => D.hP_eta z (Finset.sdiff_subset hz)
        _ = ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_add : (D.P₀.card : ℝ) + ((D.P \ D.P₀).card : ℝ) ≤ (D.R.card : ℝ) := by
      have hu : D.P₀ ∪ (D.P \ D.P₀) = D.P := Finset.union_sdiff_of_subset hP0_sub
      have hnat : D.P₀.card + (D.P \ D.P₀).card ≤ D.R.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, hu]
        exact Finset.card_le_card (D.hP_eq ▸ Finset.sdiff_subset)
      exact_mod_cast hnat
    have hcomb : (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) +
        ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) ≤
        (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) := by
      have ha : (D.P₀.card : ℝ) * ((D.R.card : ℝ) + 2) ≤
          (D.P₀.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hsqn_pos]) (Nat.cast_nonneg _)
      have hb : ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) ≤
          ((D.P \ D.P₀).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)
      have hc := mul_le_mul_of_nonneg_right hcard_add
        (add_nonneg (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg (α := ℝ) D.R.card))
          (by norm_num : (0 : ℝ) ≤ 2))
      linarith only [ha, hb, hc]
    linarith only [hP_split, h1, h2, hcomb, hR_small]
  have hsq_err : (C_d * s) ^ 2 + (D.R.card : ℝ) ^ 2 ≤ (n : ℝ) / 10000 := by
    have h1 : (C_d * s) ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hCds_le 2
    have h2 : (D.R.card : ℝ) ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) D.hr_le 2
    have h3 : (ε * Real.sqrt n) ^ 2 = ε ^ 2 * (n : ℝ) := by
      calc (ε * Real.sqrt n) ^ 2 = ε ^ 2 * (Real.sqrt n ^ 2) := by ring
        _ = ε ^ 2 * (n : ℝ) := by rw [hsqn_sq]
    nlinarith only [h1, h2, h3, hε2_tiny, hn_r]
  have hL_lower : (n : ℝ) / 2 + (1 / 2 : ℝ) * (D.P₀.card : ℝ) * D.Δ - (2 / 1000 : ℝ) * (n : ℝ) ≤
      ∑ z ∈ D.L, (etaVal G D.A₀ z : ℝ) := by
    linarith only [hexcess, hXH, hR_split, hP_upper, hsq_err]
  have hL_upper := D.hlabel_bound D.L Subset.rfl
  have hP0Δ_nn : 0 ≤ (D.P₀.card : ℝ) * D.Δ := mul_nonneg (Nat.cast_nonneg _) D.hΔ_nn
  have hL_card_eq_one : D.L.card = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h0 | hge2
    · have hL0 : D.L = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hL0, Finset.sum_empty] at hL_lower
      linarith only [hL_lower, hP0Δ_nn, hn_r]
    · have h2r : (2 : ℝ) ≤ (D.L.card : ℝ) := by exact_mod_cast hge2
      have hm1 : max (0 : ℝ) (3 - (D.L.card : ℝ)) ≤ 1 := max_le (by norm_num) (by linarith only [h2r])
      have hmul : (n : ℝ) / 4 * max (0 : ℝ) (3 - (D.L.card : ℝ)) ≤ (n : ℝ) / 4 := by
        nlinarith only [hm1, hn_r]
      linarith only [hL_lower, hL_upper, hmul, h30ε2, hP0Δ_nn, hn_r]
  obtain ⟨v, hvL⟩ := Finset.card_eq_one.mp hL_card_eq_one
  have heta_v_hi : (etaVal G D.A₀ v : ℝ) ≤ (n : ℝ) / 2 + 30 * ε ^ 2 * (n : ℝ) := by
    rw [hvL, Finset.sum_singleton, Finset.card_singleton] at hL_upper
    have hm2 : max (0 : ℝ) (3 - ((1 : ℕ) : ℝ)) = 2 := by norm_num
    rw [hm2] at hL_upper; linarith only [hL_upper]
  have heta_v_lo : (n : ℝ) / 2 + (1 / 2 : ℝ) * (D.P₀.card : ℝ) * D.Δ - (2 / 1000 : ℝ) * (n : ℝ) ≤
      (etaVal G D.A₀ v : ℝ) := by
    rw [hvL, Finset.sum_singleton] at hL_lower; exact hL_lower
  have hP0Δ_le : (D.P₀.card : ℝ) * D.Δ ≤ (5 / 1000 : ℝ) * (n : ℝ) := by
    linarith only [heta_v_lo, heta_v_hi, h30ε2]
  have hXH_le : (remX G D.A₀ D.R : ℝ) - (remH G D.A₀ D.R : ℝ) ≤ (7 / 2000 : ℝ) * (n : ℝ) := by
    linarith only [hXH, hP0Δ_le]
  have hP_sum_lo : -(4 / 1000 : ℝ) * (n : ℝ) ≤ ∑ z ∈ D.P, (etaVal G D.A₀ z : ℝ) := by
    rw [hvL, Finset.sum_singleton] at hR_split
    linarith only [hexcess, hXH_le, hR_split, heta_v_hi, h30ε2, hsq_err]
  have hP_each_lo : ∀ z ∈ D.P, -(5 / 1000 : ℝ) * (n : ℝ) ≤ (etaVal G D.A₀ z : ℝ) := fun z hzP => by
    have hsplit : ∑ w ∈ D.P, (etaVal G D.A₀ w : ℝ) =
        (etaVal G D.A₀ z : ℝ) + ∑ w ∈ D.P.erase z, (etaVal G D.A₀ w : ℝ) :=
      (Finset.add_sum_erase _ _ hzP).symm
    have hrest : ∑ w ∈ D.P.erase z, (etaVal G D.A₀ w : ℝ) ≤
        ((D.P.erase z).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) := by
      calc ∑ w ∈ D.P.erase z, (etaVal G D.A₀ w : ℝ)
          ≤ ∑ _w ∈ D.P.erase z, (Real.sqrt n + (D.R.card : ℝ)) :=
            Finset.sum_le_sum fun w hw => D.hP_eta w (Finset.erase_subset z D.P hw)
        _ = ((D.P.erase z).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hle_R : ((D.P.erase z).card : ℝ) ≤ (D.R.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card ((Finset.erase_subset _ _).trans (D.hP_eq ▸ Finset.sdiff_subset)))
    have hmul : ((D.P.erase z).card : ℝ) * (Real.sqrt n + (D.R.card : ℝ)) ≤
        (D.R.card : ℝ) * (Real.sqrt n + (D.R.card : ℝ) + 2) :=
      mul_le_mul hle_R (by norm_num)
        (add_nonneg (le_of_lt hsqn_pos) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith only [hP_sum_lo, hsplit, hrest, hmul, hR_small]
  have hsum_card : D.A₀.card + D.A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (D.A₀.card : ℝ) + (D.A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hA₀_hi : (D.A₀.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s := by linarith [(abs_le.mp D.hbal).2]
  have hB₀_hi : (D.A₀ᶜ.card : ℝ) ≤ (n : ℝ) / 2 + C_d * s := by linarith [(abs_le.mp D.hbal).1]
  have hv_miss_both :
      (((D.A₀.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) +
      (((D.A₀ᶜ.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) ≤ (3 / 1000 : ℝ) * (n : ℝ) := by
    have hsplit_nb : ∀ S : Finset (Fin n),
        ((S.erase v).filter (fun w => ¬ G.Adj v w)).card + (S.filter (G.Adj v)).card =
        (S.erase v).card := fun S => by
      have h1 : S.filter (G.Adj v) = (S.erase v).filter (G.Adj v) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hw, ha⟩ => ⟨⟨ha.ne.symm, hw⟩, ha⟩, fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha⟩⟩
      rw [h1]
      have hu : (S.erase v).filter (fun w => ¬ G.Adj v w) ∪ (S.erase v).filter (G.Adj v) = S.erase v := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint ((S.erase v).filter (fun w => ¬ G.Adj v w)) ((S.erase v).filter (G.Adj v)) :=
        Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      calc ((S.erase v).filter (fun w => ¬ G.Adj v w)).card + ((S.erase v).filter (G.Adj v)).card
          = (((S.erase v).filter (fun w => ¬ G.Adj v w)) ∪ ((S.erase v).filter (G.Adj v))).card :=
            (Finset.card_union_of_disjoint hd).symm
        _ = (S.erase v).card := congrArg Finset.card hu
    have heta_unfold : etaVal G D.A₀ v =
        if v ∈ D.A₀ then ((D.A₀ᶜ.filter (G.Adj v)).card : ℤ) - (missingDeg G D.A₀ v : ℤ)
        else ((D.A₀.filter (G.Adj v)).card : ℤ) - (missingDeg G D.A₀ᶜ v : ℤ) := rfl
    by_cases hvA : v ∈ D.A₀
    · simp only [hvA, ↓reduceIte] at heta_unfold
      have h1 : (((D.A₀ᶜ.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) +
          ((D.A₀ᶜ.filter (G.Adj v)).card : ℝ) = ((D.A₀ᶜ.erase v).card : ℝ) := by
        exact_mod_cast hsplit_nb D.A₀ᶜ
      have h2 : ((D.A₀ᶜ.erase v).card : ℝ) ≤ (D.A₀ᶜ.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
      have h3 : (etaVal G D.A₀ v : ℝ) =
          ((D.A₀ᶜ.filter (G.Adj v)).card : ℝ) - (((D.A₀.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) := by
        rw [heta_unfold]; unfold missingDeg; push_cast; rfl
      linarith only [heta_v_lo, hP0Δ_nn, hB₀_hi, hCds_small, h1, h2, h3]
    · simp only [hvA, ↓reduceIte] at heta_unfold
      have h1 : (((D.A₀.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) +
          ((D.A₀.filter (G.Adj v)).card : ℝ) = ((D.A₀.erase v).card : ℝ) := by
        exact_mod_cast hsplit_nb D.A₀
      have h2 : ((D.A₀.erase v).card : ℝ) ≤ (D.A₀.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
      have h3 : (etaVal G D.A₀ v : ℝ) =
          ((D.A₀.filter (G.Adj v)).card : ℝ) - (((D.A₀ᶜ.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) := by
        rw [heta_unfold]; unfold missingDeg; push_cast; rfl
      linarith only [heta_v_lo, hP0Δ_nn, hA₀_hi, hCds_small, h1, h2, h3]
  refine ⟨v, ?_, ?_⟩
  -- Goal 1: every `u ∈ insert v (D.A₀.erase v)` has `missingDeg ≤ n / 100`
  · intro u hu
    have hle_real : (missingDeg G (insert v (D.A₀.erase v)) u : ℝ) ≤ (n : ℝ) / 100 - 1 := by
      rcases Finset.mem_insert.mp hu with huv | huA'
      · rw [huv]
        have heq : ((insert v (D.A₀.erase v)).erase v) = D.A₀.erase v :=
          Finset.erase_insert (Finset.notMem_erase v D.A₀)
        unfold missingDeg; rw [heq]
        have hnn : (0 : ℝ) ≤ (((D.A₀ᶜ.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) := Nat.cast_nonneg _
        linarith
      · have huv : u ≠ v := (Finset.mem_erase.mp huA').1
        have huA0 : u ∈ D.A₀ := (Finset.mem_erase.mp huA').2
        have hsub1 : ((insert v (D.A₀.erase v)).erase u).filter (fun w => ¬ G.Adj u w) ⊆
            insert v (((D.A₀.erase u).filter (fun w => ¬ G.Adj u w))) := by
          intro w hw; rw [Finset.mem_filter, Finset.mem_erase] at hw
          rcases Finset.mem_insert.mp hw.1.2 with rfl | hwA'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hw.1.1, (Finset.mem_erase.mp hwA').2⟩, hw.2⟩)
        have hstep : (missingDeg G (insert v (D.A₀.erase v)) u : ℝ) ≤ (missingDeg G D.A₀ u : ℝ) + 1 := by
          have : missingDeg G (insert v (D.A₀.erase v)) u ≤ missingDeg G D.A₀ u + 1 := by
            unfold missingDeg
            exact (Finset.card_le_card hsub1).trans ((Finset.card_insert_le _ _).trans (by omega))
          exact_mod_cast this
        by_cases huR : u ∈ D.R
        · have huP : u ∈ D.P := D.hP_eq ▸ Finset.mem_sdiff.mpr ⟨huR, by simp [hvL, huv]⟩
          have hlo := hP_each_lo u huP
          have hcr := D.hP_cross u huP
          simp only [huA0, ↓reduceIte] at hcr
          have heta_eq : (etaVal G D.A₀ u : ℝ) =
              ((D.A₀ᶜ.filter (G.Adj u)).card : ℝ) - (missingDeg G D.A₀ u : ℝ) := by
            unfold etaVal; simp only [huA0, ↓reduceIte]; push_cast; rfl
          linarith only [hstep, hlo, hcr, heta_eq, hΔ_tiny, hR_tiny, hsqn_tiny, hn_r]
        · have huA : u ∈ D.A₀ \ D.R := Finset.mem_sdiff.mpr ⟨huA0, huR⟩
          have hsubR : (D.A₀.erase u).filter (fun w => ¬ G.Adj u w) ⊆
              (((D.A₀ \ D.R).erase u).filter (fun w => ¬ G.Adj u w)) ∪ D.R := by
            intro w hw; rw [Finset.mem_filter, Finset.mem_erase] at hw
            by_cases hwR : w ∈ D.R; exact Finset.mem_union_right _ hwR
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hw.1.1, Finset.mem_sdiff.mpr ⟨hw.1.2, hwR⟩⟩, hw.2⟩)
          have hleR : (missingDeg G D.A₀ u : ℝ) ≤ (missingDeg G (D.A₀ \ D.R) u : ℝ) + (D.R.card : ℝ) := by
            unfold missingDeg; exact_mod_cast (Finset.card_le_card hsubR).trans (Finset.card_union_le _ _)
          linarith only [hstep, hleR, D.hmiss_A u huA, hΔ_tiny, hR_tiny, hn_r]
    have hfloor : ((n / 100 : ℕ) : ℝ) ≥ (n : ℝ) / 100 - 1 := by
      have h1 : n < 100 * (n / 100 + 1) := by omega
      have h1_r : (n : ℝ) < 100 * (((n / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hnat_r : (missingDeg G (insert v (D.A₀.erase v)) u : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by linarith
    exact_mod_cast hnat_r
  -- Goal 2: every `u ∈ insert v (D.A₀ᶜ.erase v)` has `missingDeg ≤ n / 100`
  · intro u hu
    have hle_real : (missingDeg G (insert v (D.A₀ᶜ.erase v)) u : ℝ) ≤ (n : ℝ) / 100 - 1 := by
      rcases Finset.mem_insert.mp hu with huv | huB'
      · rw [huv]
        have heq : ((insert v (D.A₀ᶜ.erase v)).erase v) = D.A₀ᶜ.erase v :=
          Finset.erase_insert (Finset.notMem_erase v D.A₀ᶜ)
        unfold missingDeg; rw [heq]
        have hnn : (0 : ℝ) ≤ (((D.A₀.erase v).filter (fun w => ¬ G.Adj v w)).card : ℝ) := Nat.cast_nonneg _
        linarith
      · have huv : u ≠ v := (Finset.mem_erase.mp huB').1
        have huB0 : u ∈ D.A₀ᶜ := (Finset.mem_erase.mp huB').2
        have huNA0 : u ∉ D.A₀ := Finset.mem_compl.mp huB0
        have hsub1 : ((insert v (D.A₀ᶜ.erase v)).erase u).filter (fun w => ¬ G.Adj u w) ⊆
            insert v (((D.A₀ᶜ.erase u).filter (fun w => ¬ G.Adj u w))) := by
          intro w hw; rw [Finset.mem_filter, Finset.mem_erase] at hw
          rcases Finset.mem_insert.mp hw.1.2 with rfl | hwB'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hw.1.1, (Finset.mem_erase.mp hwB').2⟩, hw.2⟩)
        have hstep : (missingDeg G (insert v (D.A₀ᶜ.erase v)) u : ℝ) ≤ (missingDeg G D.A₀ᶜ u : ℝ) + 1 := by
          have : missingDeg G (insert v (D.A₀ᶜ.erase v)) u ≤ missingDeg G D.A₀ᶜ u + 1 := by
            unfold missingDeg
            exact (Finset.card_le_card hsub1).trans ((Finset.card_insert_le _ _).trans (by omega))
          exact_mod_cast this
        by_cases huR : u ∈ D.R
        · have huP : u ∈ D.P := D.hP_eq ▸ Finset.mem_sdiff.mpr ⟨huR, by simp [hvL, huv]⟩
          have hlo := hP_each_lo u huP
          have hcr := D.hP_cross u huP
          simp only [huNA0, ↓reduceIte] at hcr
          have heta_eq : (etaVal G D.A₀ u : ℝ) =
              ((D.A₀.filter (G.Adj u)).card : ℝ) - (missingDeg G D.A₀ᶜ u : ℝ) := by
            unfold etaVal; simp only [huNA0, ↓reduceIte]; push_cast; rfl
          linarith only [hstep, hlo, hcr, heta_eq, hΔ_tiny, hR_tiny, hsqn_tiny, hn_r]
        · have huB : u ∈ D.A₀ᶜ \ D.R := Finset.mem_sdiff.mpr ⟨huB0, huR⟩
          have hsubR : (D.A₀ᶜ.erase u).filter (fun w => ¬ G.Adj u w) ⊆
              (((D.A₀ᶜ \ D.R).erase u).filter (fun w => ¬ G.Adj u w)) ∪ D.R := by
            intro w hw; rw [Finset.mem_filter, Finset.mem_erase] at hw
            by_cases hwR : w ∈ D.R; exact Finset.mem_union_right _ hwR
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hw.1.1, Finset.mem_sdiff.mpr ⟨hw.1.2, hwR⟩⟩, hw.2⟩)
          have hleR : (missingDeg G D.A₀ᶜ u : ℝ) ≤ (missingDeg G (D.A₀ᶜ \ D.R) u : ℝ) + (D.R.card : ℝ) := by
            unfold missingDeg; exact_mod_cast (Finset.card_le_card hsubR).trans (Finset.card_union_le _ _)
          linarith only [hstep, hleR, D.hmiss_B u huB, hΔ_tiny, hR_tiny, hn_r]
    have hfloor : ((n / 100 : ℕ) : ℝ) ≥ (n : ℝ) / 100 - 1 := by
      have h1 : n < 100 * (n / 100 + 1) := by omega
      have h1_r : (n : ℝ) < 100 * (((n / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hnat_r : (missingDeg G (insert v (D.A₀ᶜ.erase v)) u : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by linarith
    exact_mod_cast hnat_r

/-- `EXACT.md` §6 step 4: if `A' ∪ {v}` and `B' ∪ {v}` both have uniform missing degree `≤ n / 100`
and balanced sizes, and `k_ℓ(G) ≤ n² / 8 + n² / 20`, then no edge crosses between `A'` and `B'`. -/
private lemma no_crossing_edge_of_dense_split {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} {A' B' : Finset (Fin n)}
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (hAB : Disjoint A' B') (hvA : v ∉ A') (hvB : v ∉ B')
    (hA'_lo : (n : ℝ) * 49 / 100 ≤ (A'.card : ℝ))
    (hB'_lo : (n : ℝ) * 49 / 100 ≤ (B'.card : ℝ))
    (hmissA : ∀ u ∈ insert v A', missingDeg G (insert v A') u ≤ n / 100)
    (hmissB : ∀ u ∈ insert v B', missingDeg G (insert v B') u ≤ n / 100)
    (hk_le : (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + (n : ℝ) ^ 2 / 20) :
    ∀ c ∈ A', ∀ d ∈ B', ¬ G.Adj c d := by
  intro c hcA d hdB hcd
  let Δ' := n / 100
  let A'' := (A'.erase c).filter (fun a => G.Adj a c ∧ G.Adj a v)
  let B'' := (B'.erase d).filter (fun b => G.Adj b d ∧ G.Adj b v)
  have hA''_sub : A'' ⊆ A' := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hB''_sub : B'' ⊆ B' := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hdenseA' : ∀ z ∈ A', A'.card ≤ (A'.filter (G.Adj z)).card + Δ' + 1 := fun z hz => by
    have hm := missingDeg_add_deg_eq G A' hz
    have hle : missingDeg G A' z ≤ Δ' :=
      (missingDeg_mono G (Finset.subset_insert v A') z).trans (hmissA z (Finset.mem_insert_of_mem hz))
    omega
  have hdenseA'' : ∀ z ∈ A'', A''.card ≤ (A''.filter (G.Adj z)).card + Δ' + 1 := fun z hz => by
    have hm := missingDeg_add_deg_eq G A'' hz
    have hle : missingDeg G A'' z ≤ Δ' :=
      (missingDeg_mono G (hA''_sub.trans (Finset.subset_insert v A')) z).trans
        (hmissA z (Finset.mem_insert_of_mem (hA''_sub hz)))
    omega
  have hdenseB'' : ∀ z ∈ B'', B''.card ≤ (B''.filter (G.Adj z)).card + Δ' + 1 := fun z hz => by
    have hm := missingDeg_add_deg_eq G B'' hz
    have hle : missingDeg G B'' z ≤ Δ' :=
      (missingDeg_mono G (hB''_sub.trans (Finset.subset_insert v B')) z).trans
        (hmissB z (Finset.mem_insert_of_mem (hB''_sub hz)))
    omega
  have hA''_card : (n : ℝ) * 46 / 100 ≤ (A''.card : ℝ) := by
    have hcov : A'.erase c ⊆ A'' ∪
        (((insert v A').erase c).filter (fun a => ¬ G.Adj c a)) ∪
        (((insert v A').erase v).filter (fun a => ¬ G.Adj v a)) := by
      intro a ha
      have hac : a ≠ c := (Finset.mem_erase.mp ha).1
      have haA : a ∈ A' := (Finset.mem_erase.mp ha).2
      have hav : a ≠ v := fun h => hvA (h ▸ haA)
      by_cases h1 : G.Adj a c
      · by_cases h2 : G.Adj a v
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hav, Finset.mem_insert_of_mem haA⟩, fun h => h2 h.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hac, Finset.mem_insert_of_mem haA⟩, fun h => h1 h.symm⟩))
    have h1 : A'.card - 1 ≤ A''.card + Δ' + Δ' := by
      rw [← Finset.card_erase_of_mem hcA]
      have h2 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h3 := Finset.card_union_le A'' (((insert v A').erase c).filter (fun a => ¬ G.Adj c a))
      have hmc : missingDeg G (insert v A') c ≤ Δ' := hmissA c (Finset.mem_insert_of_mem hcA)
      have hmv : missingDeg G (insert v A') v ≤ Δ' := hmissA v (Finset.mem_insert_self v A')
      unfold missingDeg at hmc hmv; omega
    have hΔ'_r : (Δ' : ℝ) ≤ (n : ℝ) / 100 := by
      have : 100 * Δ' ≤ n := Nat.mul_div_le n 100
      have : (100 * Δ' : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have h1_r : (A'.card : ℝ) - 1 ≤ (A''.card : ℝ) + 2 * (Δ' : ℝ) := by
      have hpos : 1 ≤ A'.card := Finset.card_pos.mpr ⟨c, hcA⟩
      have : ((A'.card - 1 : ℕ) : ℝ) ≤ ((A''.card + Δ' + Δ' : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hpos] at this; push_cast at this; linarith
    have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hB''_card : (n : ℝ) * 46 / 100 ≤ (B''.card : ℝ) := by
    have hcov : B'.erase d ⊆ B'' ∪
        (((insert v B').erase d).filter (fun b => ¬ G.Adj d b)) ∪
        (((insert v B').erase v).filter (fun b => ¬ G.Adj v b)) := by
      intro b hb
      have hbd : b ≠ d := (Finset.mem_erase.mp hb).1
      have hbB : b ∈ B' := (Finset.mem_erase.mp hb).2
      have hbv : b ≠ v := fun h => hvB (h ▸ hbB)
      by_cases h1 : G.Adj b d
      · by_cases h2 : G.Adj b v
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hbv, Finset.mem_insert_of_mem hbB⟩, fun h => h2 h.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hbd, Finset.mem_insert_of_mem hbB⟩, fun h => h1 h.symm⟩))
    have h1 : B'.card - 1 ≤ B''.card + Δ' + Δ' := by
      rw [← Finset.card_erase_of_mem hdB]
      have h2 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h3 := Finset.card_union_le B'' (((insert v B').erase d).filter (fun b => ¬ G.Adj d b))
      have hmd : missingDeg G (insert v B') d ≤ Δ' := hmissB d (Finset.mem_insert_of_mem hdB)
      have hmv : missingDeg G (insert v B') v ≤ Δ' := hmissB v (Finset.mem_insert_self v B')
      unfold missingDeg at hmd hmv; omega
    have hΔ'_r : (Δ' : ℝ) ≤ (n : ℝ) / 100 := by
      have : 100 * Δ' ≤ n := Nat.mul_div_le n 100
      have : (100 * Δ' : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have h1_r : (B'.card : ℝ) - 1 ≤ (B''.card : ℝ) + 2 * (Δ' : ℝ) := by
      have hpos : 1 ≤ B'.card := Finset.card_pos.mpr ⟨d, hdB⟩
      have : ((B'.card - 1 : ℕ) : ℝ) ≤ ((B''.card + Δ' + Δ' : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hpos] at this; push_cast at this; linarith
    have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΔ'_r : (Δ' : ℝ) ≤ (n : ℝ) / 100 := by
    have : 100 * Δ' ≤ n := Nat.mul_div_le n 100
    have : (100 * Δ' : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hsizeA' : 2 * Δ' + ℓ + 10 < A'.card := by
    have : ((2 * Δ' + ℓ + 10 : ℕ) : ℝ) < (A'.card : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsizeA'' : 2 * Δ' + ℓ + 12 < A''.card := by
    have : ((2 * Δ' + ℓ + 12 : ℕ) : ℝ) < (A''.card : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsizeB'' : 2 * Δ' + ℓ + 12 < B''.card := by
    have : ((2 * Δ' + ℓ + 12 : ℕ) : ℝ) < (B''.card : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let FA := (inducedOn G A'').edgeFinset
  let FB := (inducedOn G B'').edgeFinset
  have hcompA : IsCompatibleFamily G ℓ FA :=
    compatible_of_dense_core G A'' Δ' ℓ hℓ7 hdenseA'' hsizeA''
  have hcompB : IsCompatibleFamily G ℓ FB :=
    compatible_of_dense_core G B'' Δ' ℓ hℓ7 hdenseB'' hsizeB''
  have hcomp_union : IsCompatibleFamily G ℓ (FA ∪ FB) := by
    refine ⟨Finset.union_subset hcompA.1 hcompB.1, fun e₁ h1 e₂ h2 hne => ?_⟩
    have hcross_pair : ∀ eA ∈ FA, ∀ eB ∈ FB, Compatible G ℓ eA eB := by
      intro eA heA eB heB
      induction eA using Sym2.ind with | _ a a' =>
      induction eB using Sym2.ind with | _ b b' =>
        have hEA := (mem_inducedOn_edgeFinset G A'' a a').mp heA
        have hEB := (mem_inducedOn_edgeFinset G B'' b b').mp heB
        have haF := Finset.mem_filter.mp hEA.2.1
        have ha'F := Finset.mem_filter.mp hEA.2.2
        have hbF := Finset.mem_filter.mp hEB.2.1
        have hb'F := Finset.mem_filter.mp hEB.2.2
        exact compatible_across_cut_with_crossing G A' B' v c d Δ' ℓ hℓ7 hAB hvA hvB hcA hdB hcd
          hdenseA' hsizeA' (Finset.mem_erase.mp haF.1).2 (Finset.mem_erase.mp ha'F.1).2
          (Finset.mem_erase.mp haF.1).1 (Finset.mem_erase.mp ha'F.1).1
          (Finset.mem_erase.mp hbF.1).2 (Finset.mem_erase.mp hb'F.1).2
          (Finset.mem_erase.mp hbF.1).1 (Finset.mem_erase.mp hb'F.1).1
          hEA.1 ha'F.2.1 haF.2.2 hEB.1 hb'F.2.1 hbF.2.2
    rcases Finset.mem_union.mp h1 with h1A | h1B <;> rcases Finset.mem_union.mp h2 with h2A | h2B
    · exact hcompA.2 e₁ h1A e₂ h2A hne
    · exact hcross_pair e₁ h1A e₂ h2B
    · exact (hcross_pair e₂ h2A e₁ h1B).symm
    · exact hcompB.2 e₁ h1B e₂ h2B hne
  have hdisj_F : Disjoint FA FB := Finset.disjoint_left.mpr fun e h1 h2 => by
    induction e using Sym2.ind with | _ x y =>
      exact Finset.disjoint_left.mp hAB (hA''_sub ((mem_inducedOn_edgeFinset G A'' x y).mp h1).2.1)
        (hB''_sub ((mem_inducedOn_edgeFinset G B'' x y).mp h2).2.1)
  have hedge_lo : ∀ S : Finset (Fin n),
      (n : ℝ) * 46 / 100 ≤ (S.card : ℝ) →
      (∀ z ∈ S, S.card ≤ (S.filter (G.Adj z)).card + Δ' + 1) →
      (n : ℝ) ^ 2 / 10 ≤ ((inducedOn G S).edgeFinset.card : ℝ) := by
    intro S hSc hSd
    have hshake := (inducedOn G S).sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : Fin n, (inducedOn G S).degree u = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
      have hpw : ∀ u : Fin n, (inducedOn G S).degree u =
          if u ∈ S then (S.filter (G.Adj u)).card else 0 := fun u => by
        rw [inducedOn_degree]; by_cases hu : u ∈ S <;> simp [hu]
      simp_rw [hpw, ← Finset.sum_filter]; congr 1; ext u; simp
    have hge : ∑ u ∈ S, ((S.card : ℝ) - (Δ' : ℝ) - 1) ≤
        ((∑ u ∈ S, (S.filter (G.Adj u)).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have h1 : (S.card : ℝ) ≤ ((S.filter (G.Adj u)).card : ℝ) + (Δ' : ℝ) + 1 := by
        exact_mod_cast hSd u hu
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hge
    have h2e : ((∑ u ∈ S, (S.filter (G.Adj u)).card : ℕ) : ℝ) =
        2 * ((inducedOn G S).edgeFinset.card : ℝ) := by
      rw [← hsum]; exact_mod_cast hshake
    nlinarith only [hge, h2e, hSc, hΔ'_r, hn_r]
  have hFA_lo : (n : ℝ) ^ 2 / 10 ≤ (FA.card : ℝ) := hedge_lo A'' hA''_card hdenseA''
  have hFB_lo : (n : ℝ) ^ 2 / 10 ≤ (FB.card : ℝ) := hedge_lo B'' hB''_card hdenseB''
  have hcard_le_k : ((FA ∪ FB).card : ℝ) ≤ (maxCompatible G ℓ : ℝ) :=
    Nat.cast_le.mpr (card_le_maxCompatible hcomp_union)
  rw [Finset.card_union_of_disjoint hdisj_F, Nat.cast_add] at hcard_le_k
  nlinarith only [hFA_lo, hFB_lo, hcard_le_k, hk_le, hn_r]

/-- `EXACT.md` §6 cut-vertex assertion in the truncated regime `e(G) ≤ ⌊n²/4⌋ + n s`. -/
private lemma cut_vertex_assertion_truncated {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n)
    (hε_tiny : (C_D + C_d + C_unm + 1) * ε ≤ 1 / (10 ^ 27 : ℝ))
    (hn : 1000000000 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 100)
    (he_gt : n ^ 2 / 4 < G.edgeFinset.card)
    (hk_le : (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + (n : ℝ) ^ 2 / 20) :
    ∃ (v : Fin n) (A' B' : Finset (Fin n)),
      Disjoint A' B' ∧ v ∉ A' ∧ v ∉ B' ∧
      (∀ x : Fin n, x ∈ A' ∨ x ∈ B' ∨ x = v) ∧
      |(A'.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s + 1 ∧
      (∀ x ∈ A', ∀ y ∈ B', ¬ G.Adj x y) ∧
      IsCompatibleFamily G ℓ (blockEdges G (insert v A')) ∧
      IsCompatibleFamily G ℓ (blockEdges G (insert v B')) := by
  have hT_le := remT_le_2000_n D hs hε_pos hCD hCd hCunm hε_eq hε_tiny hn hℓ7 hℓn he_gt
  obtain ⟨v, hmissA, hmissB⟩ := uniform_density_of_core D hs hε_pos hCD hCd hCunm hε_eq hε_tiny
    hn hℓ7 hℓn he_gt hT_le
  let A' := D.A₀.erase v
  let B' := D.A₀ᶜ.erase v
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have hε_le : ε ≤ 1 / (10 ^ 27 : ℝ) := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
    have h1 : C_d * ε ≤ 1 / 1000 := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
    have h2 : (C_d * ε) * ε ≤ 1 := by nlinarith only [h1, hε_le, hε_pos, hCd]
    calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
  have hCds_small : C_d * s ≤ (n : ℝ) / 1000 := by
    have hε_le : ε ≤ 1 / 1000 := by nlinarith only [hε_tiny, hε_pos, hCD, hCd, hCunm]
    nlinarith only [hCds_le, hε_le, hsqn_le_n, hε_pos, hsqn_pos]
  have hsum_card : D.A₀.card + D.A₀ᶜ.card = n := by
    simp [Fintype.card_fin]
  have hsum_r : (D.A₀.card : ℝ) + (D.A₀ᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hA'_diff : |(A'.card : ℝ) - (n : ℝ) / 2| ≤ C_d * s + 1 := by
    have hle1 : (A'.card : ℝ) ≤ (D.A₀.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
    have hge1 : (D.A₀.card : ℝ) - 1 ≤ (A'.card : ℝ) := by
      by_cases hv : v ∈ D.A₀
      · have hpos : 1 ≤ D.A₀.card := Finset.card_pos.mpr ⟨v, hv⟩
        have h1 : A'.card = D.A₀.card - 1 := Finset.card_erase_of_mem hv
        rw [h1, Nat.cast_sub hpos]; simp
      · rw [show A' = D.A₀ from Finset.erase_eq_of_notMem hv]; linarith
    rw [abs_le]
    have hbal := abs_le.mp D.hbal
    constructor <;> linarith only [hle1, hge1, hbal.1, hbal.2]
  have hB'_lo : (n : ℝ) * 49 / 100 ≤ (B'.card : ℝ) := by
    have hge1 : (D.A₀ᶜ.card : ℝ) - 1 ≤ (B'.card : ℝ) := by
      by_cases hv : v ∈ D.A₀ᶜ
      · have hpos : 1 ≤ D.A₀ᶜ.card := Finset.card_pos.mpr ⟨v, hv⟩
        have h1 : B'.card = D.A₀ᶜ.card - 1 := Finset.card_erase_of_mem hv
        rw [h1, Nat.cast_sub hpos]; simp
      · rw [show B' = D.A₀ᶜ from Finset.erase_eq_of_notMem hv]; linarith
    have hbal := abs_le.mp D.hbal
    linarith only [hge1, hbal.2, hsum_r, hCds_small, hn_r]
  have hA'_lo : (n : ℝ) * 49 / 100 ≤ (A'.card : ℝ) := by
    have h1 := (abs_le.mp hA'_diff).1
    linarith only [h1, hCds_small, hn_r]
  have hAB : Disjoint A' B' := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_erase.mp h2).2) (Finset.mem_erase.mp h1).2
  have hvA : v ∉ A' := Finset.notMem_erase v D.A₀
  have hvB : v ∉ B' := Finset.notMem_erase v D.A₀ᶜ
  have hcov : ∀ x : Fin n, x ∈ A' ∨ x ∈ B' ∨ x = v := fun x => by
    by_cases hxv : x = v
    · exact Or.inr (Or.inr hxv)
    · by_cases hxA : x ∈ D.A₀
      · exact Or.inl (Finset.mem_erase.mpr ⟨hxv, hxA⟩)
      · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxv, Finset.mem_compl.mpr hxA⟩))
  have hno := no_crossing_edge_of_dense_split hn hℓ7 hℓn hAB hvA hvB hA'_lo hB'_lo hmissA hmissB hk_le
  let Δ' := n / 100
  have hΔ'_r : (Δ' : ℝ) ≤ (n : ℝ) / 100 := by
    have : 100 * Δ' ≤ n := Nat.mul_div_le n 100
    have : (100 * Δ' : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hcomp_block : ∀ S : Finset (Fin n),
      (n : ℝ) * 49 / 100 ≤ (S.card : ℝ) →
      (∀ u ∈ S, missingDeg G S u ≤ Δ') →
      IsCompatibleFamily G ℓ (blockEdges G S) := by
    intro S hSc hSm
    rw [← inducedOn_edgeFinset_eq_blockEdges]
    refine compatible_of_dense_core G S Δ' ℓ hℓ7 (fun z hz => ?_) ?_
    · have hm := missingDeg_add_deg_eq G S hz; have := hSm z hz; omega
    · have : ((2 * Δ' + ℓ + 12 : ℕ) : ℝ) < (S.card : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have hcard_insA : (n : ℝ) * 49 / 100 ≤ ((insert v A').card : ℝ) := by
    rw [Finset.card_insert_of_notMem hvA]; push_cast; linarith
  have hcard_insB : (n : ℝ) * 49 / 100 ≤ ((insert v B').card : ℝ) := by
    rw [Finset.card_insert_of_notMem hvB]; push_cast; linarith
  exact ⟨v, A', B', hAB, hvA, hvB, hcov, hA'_diff, hno,
    hcomp_block (insert v A') hcard_insA hmissA,
    hcomp_block (insert v B') hcard_insB hmissB⟩

/-- `EXACT.md` §§1–6 Cut Vertex Assertion (without upper edge cap, via truncation). -/
private theorem cut_vertex_assertion (hstab : UnifiedLinearStabilityProp) (K : ℝ) (hK : 0 < K) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1000000000 ≤ n₀ ∧
      ∀ (n ℓ : ℕ) (s : ℝ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ δ * (n : ℝ) →
        1 ≤ s → s ≤ δ * Real.sqrt n →
        n ^ 2 / 4 < G.edgeFinset.card →
        (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + K * (n : ℝ) * s →
        ∃ (v : Fin n) (A' B' : Finset (Fin n)),
          Disjoint A' B' ∧ v ∉ A' ∧ v ∉ B' ∧
          (∀ x : Fin n, x ∈ A' ∨ x ∈ B' ∨ x = v) ∧
          (∀ x ∈ A', ∀ y ∈ B', ¬ G.Adj x y) ∧
          IsCompatibleFamily G ℓ (blockEdges G (insert v A')) ∧
          IsCompatibleFamily G ℓ (blockEdges G (insert v B')) := by
  let ε₀ : ℝ := 1 / (10 ^ 27 : ℝ)
  obtain ⟨δ₁, C_D, C_d, C_unm, n₀, hδ₁, hCD, hCd, hCunm, hn₀, hrem⟩ :=
    exact_removal_structure hstab K ε₀ hK (by positivity)
  let δ : ℝ := min (min δ₁ (1 / 100)) (1 / (40 * K))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ (by norm_num)) (by positivity)
  refine ⟨δ, n₀, hδ_pos, hn₀, ?_⟩
  intro n ℓ s G hn hℓ7 hℓodd hℓδ hs1 hsδ he_gt hk_le
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_100 : δ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_K : δ ≤ 1 / (40 * K) := min_le_right _ _
  have hn_ge : 1000000000 ≤ n := hn₀.trans hn
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
  have hℓδ₁ : (ℓ : ℝ) ≤ δ₁ * (n : ℝ) := hℓδ.trans (mul_le_mul_of_nonneg_right hδ_le_δ₁ (by linarith only [hn_r]))
  have hℓ100 : (ℓ : ℝ) ≤ (n : ℝ) / 100 := by nlinarith only [hℓδ, hδ_le_100, hn_r]
  have hsδ₁ : s ≤ δ₁ * Real.sqrt n := hsδ.trans (mul_le_mul_of_nonneg_right hδ_le_δ₁ (le_of_lt hsqn_pos))
  have hKs_le : K * (n : ℝ) * s ≤ (n : ℝ) ^ 2 / 20 := by
    have h1 : K * δ ≤ 1 / 40 := by
      have := mul_le_mul_of_nonneg_left hδ_le_K (le_of_lt hK)
      have hsimp : K * (1 / (40 * K)) = 1 / 40 := by field_simp
      linarith only [this, hsimp]
    have h2 : K * s ≤ (n : ℝ) / 40 := by
      calc K * s ≤ K * (δ * Real.sqrt n) := mul_le_mul_of_nonneg_left hsδ (le_of_lt hK)
        _ = (K * δ) * Real.sqrt n := by ring
        _ ≤ (1 / 40) * (n : ℝ) := by nlinarith only [h1, hsqn_le_n, hsqn_pos, hK, hδ_pos]
        _ = (n : ℝ) / 40 := by ring
    nlinarith only [h2, hn_r]
  by_cases he_le : (G.edgeFinset.card : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) + (n : ℝ) * s
  · obtain ⟨hε_pos, _, hε_eq, hε_min, ⟨D⟩⟩ :=
      hrem n ℓ s G hn hℓ7 hℓodd hℓδ₁ hs1 hsδ₁ he_gt he_le hk_le
    have hε_tiny : (C_D + C_d + C_unm + 1) * Real.rpow (s / Real.sqrt n) (1 / 3 : ℝ) ≤ ε₀ :=
      hε_min.trans (min_le_right _ _)
    obtain ⟨v, A', B', hAB, hvA, hvB, hcov, _, hno, hcA, hcB⟩ :=
      cut_vertex_assertion_truncated D hs1 hε_pos hCD hCd hCunm hε_eq hε_tiny hn_ge hℓ7 hℓ100
        he_gt (by linarith only [hk_le, hKs_le])
    exact ⟨v, A', B', hAB, hvA, hvB, hcov, hno, hcA, hcB⟩
  · -- Truncate to `e_trunc = n² / 4 + ⌊n s⌋` and derive a contradiction to two-block capacity!
    exfalso
    push Not at he_le
    let e_trunc : ℕ := n ^ 2 / 4 + Nat.floor ((n : ℝ) * s)
    have hfloor_le : (Nat.floor ((n : ℝ) * s) : ℝ) ≤ (n : ℝ) * s := Nat.floor_le (by positivity)
    have hfloor_gt : (n : ℝ) * s - 1 < (Nat.floor ((n : ℝ) * s) : ℝ) := Nat.sub_one_lt_floor _
    have hns_ge_n : (n : ℝ) ≤ (n : ℝ) * s := by nlinarith only [hn_r, hs1]
    have he_trunc_le : e_trunc ≤ G.edgeFinset.card := by
      have : (e_trunc : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        dsimp only [e_trunc]; push_cast; linarith only [he_le, hfloor_le]
      exact_mod_cast this
    have he_trunc_gt : n ^ 2 / 4 < e_trunc := by
      have : (1 : ℝ) ≤ (Nat.floor ((n : ℝ) * s) : ℝ) := by linarith only [hfloor_gt, hns_ge_n, hn_r]
      have : 1 ≤ Nat.floor ((n : ℝ) * s) := by exact_mod_cast this
      dsimp only [e_trunc]; omega
    obtain ⟨H, hHG, hHcard⟩ := exists_spanning_subgraph_of_card_le G he_trunc_le
    have hH_gt : n ^ 2 / 4 < H.edgeFinset.card := hHcard ▸ he_trunc_gt
    have hH_le : (H.edgeFinset.card : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) + (n : ℝ) * s := by
      rw [hHcard]; dsimp only [e_trunc]; push_cast; linarith
    have hHk : (maxCompatible H ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + K * (n : ℝ) * s :=
      (Nat.cast_le.mpr (maxCompatible_mono hHG ℓ)).trans hk_le
    obtain ⟨hε_pos, _, hε_eq, hε_min, ⟨D⟩⟩ :=
      hrem n ℓ s H hn hℓ7 hℓodd hℓδ₁ hs1 hsδ₁ hH_gt hH_le hHk
    have hε_tiny : (C_D + C_d + C_unm + 1) * Real.rpow (s / Real.sqrt n) (1 / 3 : ℝ) ≤ ε₀ :=
      hε_min.trans (min_le_right _ _)
    obtain ⟨v, A', B', hAB, hvA, hvB, hcov, hA'_bal, hno, _, _⟩ :=
      cut_vertex_assertion_truncated D hs1 hε_pos hCD hCd hCunm hε_eq hε_tiny hn_ge hℓ7 hℓ100
        hH_gt (by linarith)
    have hsum_AB : A'.card + B'.card = n - 1 := by
      have huniv : insert v (A' ∪ B') = Finset.univ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hcov x with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl h3
      have hvAB : v ∉ A' ∪ B' := by simp [hvA, hvB]
      have htot := congrArg Finset.card huniv
      rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint hAB,
        Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hH_cap : H.edgeFinset.card ≤ (A'.card + 1).choose 2 + (B'.card + 1).choose 2 := by
      have hu := blockEdges_union (G := H) hcov hno
      have hd := blockEdges_disjoint (G := H) (v := v) hAB
      rw [insert_fin_eq_classical v A', insert_fin_eq_classical v B'] at hu hd
      have hu' : blockEdges H (insert v A') ∪ blockEdges H (insert v B') = H.edgeFinset := by
        ext e; rw [← hu]; simp only [Finset.mem_union]
      rw [← hu', Finset.card_union_of_disjoint hd]
      exact Nat.add_le_add
        (by simpa [Finset.card_insert_of_notMem hvA] using blockEdges_card_le_choose H (insert v A'))
        (by simpa [Finset.card_insert_of_notMem hvB] using blockEdges_card_le_choose H (insert v B'))
    have hcap_r : ((A'.card + 1).choose 2 + (B'.card + 1).choose 2 : ℕ) =
        ((A'.card + 1).choose 2 + (B'.card + 1).choose 2) := rfl
    have hch := choose_two_add_real (A'.card + 1) (B'.card + 1)
    have hsum_plus : A'.card + 1 + (B'.card + 1) = n + 1 := by omega
    rw [hsum_plus] at hch
    have hdiff_r : |(((A'.card + 1 : ℕ) : ℝ) - ((B'.card + 1 : ℕ) : ℝ)) / 2| ≤ C_d * s + 2 := by
      have hsum_AB_r : (A'.card : ℝ) + (B'.card : ℝ) = (n : ℝ) - 1 := by
        have h1 : A'.card + B'.card + 1 = n := by omega
        have h2 : (A'.card : ℝ) + (B'.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
        linarith
      have heq : (((A'.card + 1 : ℕ) : ℝ) - ((B'.card + 1 : ℕ) : ℝ)) / 2 =
          ((A'.card : ℝ) - (n : ℝ) / 2) + 1 / 2 := by push_cast; linarith
      rw [heq, abs_le]
      have hb := abs_le.mp hA'_bal
      constructor <;> linarith
    have hsq_le : ((((A'.card + 1 : ℕ) : ℝ) - ((B'.card + 1 : ℕ) : ℝ)) / 2) ^ 2 ≤ (C_d * s + 2) ^ 2 := by
      have hb := abs_le.mp hdiff_r
      nlinarith only [hb.1, hb.2, sq_nonneg (C_d * s + 2)]
    set ε := Real.rpow (s / Real.sqrt n) (1 / 3 : ℝ)
    have hs_eq : s = ε ^ 3 * Real.sqrt n := by
      have := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith only [this]
    have hε_le : ε ≤ 1 / 1000 := by
      have h1 : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000 := hε_min.trans (min_le_left _ _)
      nlinarith only [h1, hε_pos, hCD, hCd, hCunm]
    have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
      have h1 : C_d * ε ≤ 1 / 1000 := by
        have h0 : (C_D + C_d + C_unm + 1) * ε ≤ 1 / 1000 := hε_min.trans (min_le_left _ _)
        nlinarith only [h0, hε_pos, hCD, hCd, hCunm]
      have h2 : (C_d * ε) * ε ≤ 1 := by nlinarith only [h1, hε_le, hε_pos, hCd]
      calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
        _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε * Real.sqrt n := one_mul _
    have hcap_upper : (H.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 - 1 / 4 + (C_d * s + 2) ^ 2 := by
      have hH_cap_r : (H.edgeFinset.card : ℝ) ≤
          (((A'.card + 1).choose 2 + (B'.card + 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast hH_cap
      rw [hch] at hH_cap_r
      have hpoly : ((n + 1 : ℕ) : ℝ) ^ 2 / 4 - ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) ^ 2 / 4 - 1 / 4 := by
        push_cast; ring
      linarith only [hH_cap_r, hpoly, hsq_le]
    have hH_lower : (n : ℝ) ^ 2 / 4 - 1 + (n : ℝ) * s - 1 < (H.edgeFinset.card : ℝ) := by
      rw [hHcard]; dsimp only [e_trunc]; push_cast
      have hdiv : (n : ℝ) ^ 2 / 4 - 1 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
        have h1 : n ^ 2 < 4 * (n ^ 2 / 4 + 1) := by omega
        have h1_r : (n : ℝ) ^ 2 < 4 * (((n ^ 2 / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith only [h1_r]
      linarith only [hdiv, hfloor_gt]
    have hsmall_sq : (C_d * s + 2) ^ 2 ≤ (n : ℝ) / 2 := by
      have h1 : C_d * s + 2 ≤ ε * Real.sqrt n + 2 := by linarith only [hCds_le]
      have h1_nn : 0 ≤ C_d * s + 2 := by positivity
      have hpow : (C_d * s + 2) ^ 2 ≤ (ε * Real.sqrt n + 2) ^ 2 := pow_le_pow_left₀ h1_nn h1 2
      have h2 : (ε * Real.sqrt n + 2) ^ 2 = ε ^ 2 * (n : ℝ) + 4 * ε * Real.sqrt n + 4 := by
        calc (ε * Real.sqrt n + 2) ^ 2 = ε ^ 2 * (Real.sqrt n ^ 2) + 4 * ε * Real.sqrt n + 4 := by ring
          _ = ε ^ 2 * (n : ℝ) + 4 * ε * Real.sqrt n + 4 := by rw [hsqn_sq]
      have hε2 : ε ^ 2 ≤ 1 / 8 := by nlinarith only [hε_le, hε_pos]
      have ha : ε ^ 2 * (n : ℝ) ≤ (n : ℝ) / 8 := by nlinarith only [hε2, hn_r]
      have hb : 4 * ε * Real.sqrt n ≤ (n : ℝ) / 8 := by nlinarith only [hε_le, hε_pos, hsqn_le_n, hsqn_pos]
      linarith only [hpow, h2, ha, hb, hn_r]
    linarith only [hcap_upper, hH_lower, hsmall_sq, hns_ge_n, hn_r]

/-- `EXACT.md` §1 capacity table bounds: for minimal `(p, q)` with `p + q = n - 1`, `q ≤ p`,
and `E = n² / 4 + j ≤ twoBlockCapacity p q`, we have `2 * choose (q + 1) 2 ≤ E` (so the larger
block still dominates after deleting `C - E` edges) and
`E - choose (q + 1) 2 ≤ n² / 8 + 4 n √j`. -/
private lemma capacity_table_bounds {n j p q : ℕ}
    (hn : 1000 ≤ n) (hj1 : 1 ≤ j) (hjn : (j : ℝ) ≤ (n : ℝ) / 1000)
    (hpq : p + q = n - 1) (hqp : q ≤ p)
    (hE_cap : n ^ 2 / 4 + j ≤ twoBlockCapacity p q)
    (hcap_min : ∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' →
      n ^ 2 / 4 + j ≤ twoBlockCapacity p' q' → p ≤ p') :
    2 * (q + 1).choose 2 ≤ n ^ 2 / 4 + j ∧
    (((n ^ 2 / 4 + j) - (q + 1).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 8 + 4 * (n : ℝ) * Real.sqrt j := by
  let E := n ^ 2 / 4 + j
  have hs_pos : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < j))
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt j := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (j : ℝ) by positivity)]
  have hs_sq : Real.sqrt j ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_le_n : Real.sqrt j ≤ (n : ℝ) / 30 := by
    have : (Real.sqrt j) ^ 2 ≤ ((n : ℝ) / 30) ^ 2 := by rw [hs_sq]; nlinarith
    nlinarith
  have h2ch : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k => by
    rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self k with ⟨r, hr⟩; omega
  have ht_bounds : (p : ℝ) ≤ (n : ℝ) / 2 + 2 * Real.sqrt j ∧
      twoBlockCapacity p q - E < (p + 1).choose 2 - (q + 1).choose 2 := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_ge : 500 ≤ m := by omega
      have hdiv : n ^ 2 / 4 = m * m := by
        have : n ^ 2 = 4 * (m * m) := by subst hm; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      let t := p - m
      have hp_eq : p = m + t := by omega
      have hq_eq : q = m - 1 - t := by omega
      have ht_lt : t < m := by omega
      have hcap := exact_capacity_even m t ht_lt
      rw [← hp_eq, ← hq_eq] at hcap
      have hj_le : j ≤ t * (t + 1) := by rw [hdiv, hcap] at hE_cap; omega
      have ht_ge1 : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        rw [ht0] at hj_le; omega
      have hlt_prev : twoBlockCapacity (m + (t - 1)) (m - 1 - (t - 1)) < E := by
        by_contra hge; push Not at hge
        have := hcap_min (m + (t - 1)) (m - 1 - (t - 1)) (by omega) (by omega) hge
        omega
      have hcap_prev := exact_capacity_even m (t - 1) (by omega)
      have hprev_lt : (t - 1) * t < j := by
        rw [hcap_prev] at hlt_prev; dsimp only [E] at hlt_prev; rw [hdiv] at hlt_prev
        have : t - 1 + 1 = t := by omega
        rw [this] at hlt_prev; omega
      have ht_r : (t : ℝ) ≤ 2 * Real.sqrt j := by
        have h1 : ((t - 1 : ℕ) : ℝ) ^ 2 ≤ ((t - 1 : ℕ) : ℝ) * (t : ℝ) := by
          have : (t - 1 : ℕ) ≤ t := Nat.sub_le _ _
          have : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
          nlinarith [Nat.cast_nonneg (α := ℝ) (t - 1)]
        have h2 : ((t - 1 : ℕ) : ℝ) * (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_lt hprev_lt
        have h3 : ((t - 1 : ℕ) : ℝ) ≤ Real.sqrt j := by nlinarith
        have h4 : (t : ℝ) - 1 = ((t - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub ht_ge1]; simp
        linarith
      have hdiff_ch : (p + 1).choose 2 - (q + 1).choose 2 = m * (2 * t + 1) := by
        have h1 := h2ch (p + 1); have h2 := h2ch (q + 1)
        simp only [Nat.add_sub_cancel] at h1 h2
        have hident : (p + 1) * p = (q + 1) * q + 2 * (m * (2 * t + 1)) := by
          have hp_z : (p : ℤ) = (m : ℤ) + (t : ℤ) := by omega
          have hq_z : (q : ℤ) = (m : ℤ) - 1 - (t : ℤ) := by omega
          zify; rw [hp_z, hq_z]; ring
        omega
      constructor
      · have hp_r : (p : ℝ) = (m : ℝ) + (t : ℝ) := by exact_mod_cast hp_eq
        have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
        linarith only [hp_r, hn_eq, ht_r]
      · rw [hcap, hdiff_ch]; dsimp only [E]; rw [hdiv]
        have hsub : m * m + t * (t + 1) - (m * m + j) = t * (t + 1) - j := by omega
        have h1 : t * (t + 1) - j < 2 * t := by
          have : t * (t + 1) = (t - 1) * t + 2 * t := by zify [ht_ge1]; ring
          omega
        have h2 : 2 * t < m * (2 * t + 1) := by nlinarith only [hm_ge, ht_ge1]
        omega
    · have hm_ge : 499 ≤ m := by omega
      have hdiv : n ^ 2 / 4 = m * (m + 1) := by
        have : n ^ 2 = 4 * (m * (m + 1)) + 1 := by subst hm; ring
        rw [this]; omega
      let t := p - m
      have hp_eq : p = m + t := by omega
      have hq_eq : q = m - t := by omega
      have ht_le : t ≤ m := by omega
      have hcap := exact_capacity_odd m t ht_le
      rw [← hp_eq, ← hq_eq] at hcap
      have hj_le : j ≤ t * t := by rw [hdiv, hcap] at hE_cap; omega
      have ht_ge1 : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        rw [ht0] at hj_le; omega
      have hlt_prev : twoBlockCapacity (m + (t - 1)) (m - (t - 1)) < E := by
        by_contra hge; push Not at hge
        have := hcap_min (m + (t - 1)) (m - (t - 1)) (by omega) (by omega) hge
        omega
      have hcap_prev := exact_capacity_odd m (t - 1) (by omega)
      have hprev_lt : (t - 1) * (t - 1) < j := by
        rw [hcap_prev] at hlt_prev; dsimp only [E] at hlt_prev; rw [hdiv] at hlt_prev; omega
      have ht_r : (t : ℝ) ≤ 2 * Real.sqrt j := by
        have h2 : ((t - 1 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) := by
          have : (t - 1) * (t - 1) ≤ j := le_of_lt hprev_lt
          have hcast : ((t - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
          nlinarith
        have h3 : ((t - 1 : ℕ) : ℝ) ≤ Real.sqrt j := by nlinarith
        have h4 : (t : ℝ) - 1 = ((t - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub ht_ge1]; simp
        linarith
      have hdiff_ch : (p + 1).choose 2 - (q + 1).choose 2 = (2 * m + 1) * t := by
        have h1 := h2ch (p + 1); have h2 := h2ch (q + 1)
        simp only [Nat.add_sub_cancel] at h1 h2
        have hident : (p + 1) * p = (q + 1) * q + 2 * ((2 * m + 1) * t) := by
          have hp_z : (p : ℤ) = (m : ℤ) + (t : ℤ) := by omega
          have hq_z : (q : ℤ) = (m : ℤ) - (t : ℤ) := by omega
          zify; rw [hp_z, hq_z]; ring
        omega
      constructor
      · have hp_r : (p : ℝ) = (m : ℝ) + (t : ℝ) := by exact_mod_cast hp_eq
        have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        linarith only [hp_r, hn_eq, ht_r]
      · rw [hcap, hdiff_ch]; dsimp only [E]; rw [hdiv]
        have hsub : m * (m + 1) + t * t - (m * (m + 1) + j) = t * t - j := by omega
        have h1 : t * t - j < 2 * t := by
          have h2t : 1 ≤ 2 * t := by omega
          have : t * t = (t - 1) * (t - 1) + (2 * t - 1) := by zify [ht_ge1, h2t]; ring
          omega
        have h2 : 2 * t < (2 * m + 1) * t := by nlinarith only [hm_ge, ht_ge1]
        omega
  rcases ht_bounds with ⟨hp_le, hgap⟩
  have hdom : 2 * (q + 1).choose 2 ≤ E := by
    have hq_le_p : (q + 1).choose 2 ≤ (p + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    unfold twoBlockCapacity at hE_cap hgap; omega
  refine ⟨hdom, ?_⟩
  have hle_p : E - (q + 1).choose 2 ≤ (p + 1).choose 2 := by
    unfold twoBlockCapacity at hE_cap; omega
  have hp_ch_r : (((p + 1).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 8 + 4 * (n : ℝ) * Real.sqrt j := by
    have h1 : 2 * ((p + 1).choose 2 : ℝ) = ((p : ℝ) + 1) * (p : ℝ) := by
      have := h2ch (p + 1); simp only [Nat.add_sub_cancel] at this
      have hcast : (2 * (p + 1).choose 2 : ℝ) = (((p + 1) * p : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
    have h2 : ((p : ℝ) + 1) * (p : ℝ) ≤ ((n : ℝ) / 2 + 2 * Real.sqrt j + 1) * ((n : ℝ) / 2 + 2 * Real.sqrt j) :=
      mul_le_mul (by linarith) hp_le hp_nn (by positivity)
    nlinarith
  exact (Nat.cast_le.mpr hle_p).trans hp_ch_r

/-- Construction of an extremal two-block graph `G₀` on `Fin n` with `E` edges by taking
a full clique on `insert v B` of order `q + 1` together with `E - choose (q + 1) 2` edges
inside `insert v A` of order `p + 1`. -/
private lemma exists_extremalTwoBlockGraph {n p q E : ℕ}
    (hpq : p + q = n - 1) (hn1 : 1 ≤ n)
    (hE_cap : E ≤ twoBlockCapacity p q) (hqE : (q + 1).choose 2 ≤ E) :
    ∃ G₀ : SimpleGraph (Fin n), IsExtremalTwoBlockGraph G₀ p q E := by
  let v : Fin n := ⟨0, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val ≤ p)
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => p < x.val)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hvA : v ∉ A := by simp [A, v]
  have hvB : v ∉ B := by simp [B, v]
  have hcov : ∀ x : Fin n, x ∈ A ∨ x ∈ B ∨ x = v := fun x => by
    by_cases h0 : x.val = 0; exact Or.inr (Or.inr (Fin.ext h0))
    by_cases hp : x.val ≤ p
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hp⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  have hA_card : A.card = p := by
    have himg : A.image Fin.val = Finset.Ico 1 (p + 1) := by
      ext k; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨x, ⟨h1, h2⟩, hxk⟩ => by subst hxk; exact ⟨h1, by omega⟩,
        fun ⟨h1, h2⟩ => ⟨⟨k, by omega⟩, ⟨h1, by dsimp only; omega⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
  have hB_card : B.card = q := by
    have himg : B.image Fin.val = Finset.Ico (p + 1) n := by
      ext k; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨x, h1, hxk⟩ => ⟨hxk ▸ h1, hxk ▸ x.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨k, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
  let KA := (completeOn (insert v A)).edgeFinset
  let KB := (completeOn (insert v B)).edgeFinset
  have hKA_card : KA.card = (p + 1).choose 2 := by
    rw [completeOn_card_edgeFinset, Finset.card_insert_of_notMem hvA, hA_card]
  have hKB_card : KB.card = (q + 1).choose 2 := by
    rw [completeOn_card_edgeFinset, Finset.card_insert_of_notMem hvB, hB_card]
  have hdisj_K : Disjoint KA KB := Finset.disjoint_left.mpr fun e h1 h2 => by
    induction e using Sym2.ind with | _ x y =>
      rw [mem_completeOn_edgeFinset] at h1 h2
      rcases Finset.mem_insert.mp h1.2.1 with rfl | hxA <;>
      rcases Finset.mem_insert.mp h1.2.2 with rfl | hyA
      · exact h1.1 rfl
      · rcases Finset.mem_insert.mp h2.2.2 with rfl | hyB
        · exact h1.1 rfl
        · exact Finset.disjoint_left.mp hAB hyA hyB
      · rcases Finset.mem_insert.mp h2.2.1 with rfl | hxB
        · exact h1.1 rfl
        · exact Finset.disjoint_left.mp hAB hxA hxB
      · rcases Finset.mem_insert.mp h2.2.1 with rfl | hxB
        · exact hvA hxA
        · exact Finset.disjoint_left.mp hAB hxA hxB
  have htarget_le : E - (q + 1).choose 2 ≤ KA.card := by
    rw [hKA_card]; unfold twoBlockCapacity at hE_cap; omega
  obtain ⟨SA, hSA_sub, hSA_card⟩ := Finset.exists_subset_card_eq htarget_le
  let E0 := SA ∪ KB
  have hE0_nd : ∀ e ∈ E0, ¬ e.IsDiag := fun e he => by
    induction e using Sym2.ind with | _ x y =>
      rcases Finset.mem_union.mp he with h1 | h2
      · simp [(mem_completeOn_edgeFinset _ x y |>.mp (hSA_sub h1)).1]
      · simp [(mem_completeOn_edgeFinset _ x y |>.mp h2).1]
  let G₀ := graphOfEdges E0
  have hG₀_card : G₀.edgeFinset.card = E0.card := congrArg Finset.card (by
    ext e; induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (x ≠ y ∧ s(x, y) ∈ E0) ↔ s(x, y) ∈ E0
      exact ⟨fun h => h.2, fun h => ⟨by have := hE0_nd s(x, y) h; simpa using this, h⟩⟩)
  refine ⟨G₀, ?_, v, A, B, hAB, hvA, hvB, hcov, hA_card, hB_card, ?_, ?_⟩
  · rw [hG₀_card, Finset.card_union_of_disjoint (hdisj_K.mono_left hSA_sub), hSA_card, hKB_card]
    omega
  · intro x hxA y hyB hadj
    rcases Finset.mem_union.mp hadj.2 with h1 | h2
    · have hyI := (mem_completeOn_edgeFinset _ x y |>.mp (hSA_sub h1)).2.2
      rcases Finset.mem_insert.mp hyI with rfl | hyA
      · exact hvB hyB
      · exact Finset.disjoint_left.mp hAB hyA hyB
    · have hxI := (mem_completeOn_edgeFinset _ x y |>.mp h2).2.1
      rcases Finset.mem_insert.mp hxI with rfl | hxB
      · exact hvA hxA
      · exact Finset.disjoint_left.mp hAB hxA hxB
  · intro x hx y hy hxy
    rw [insert_fin_eq_classical v B] at hx hy
    exact ⟨hxy, Finset.mem_union_right _ ((mem_completeOn_edgeFinset _ x y).mpr ⟨hxy, hx, hy⟩)⟩

/-- Every extremal two-block graph `IsExtremalTwoBlockGraph G p q E` (with `1 ≤ E` and
`2 * choose (q + 1) 2 ≤ E`) admits a rainbow `ℓ`-cycle coloring with `E - choose (q + 1) 2` colors. -/
private lemma extremalTwoBlockGraph_minRainbowColors_le {n p q E ℓ : ℕ}
    {G : SimpleGraph (Fin n)} (hext : IsExtremalTwoBlockGraph G p q E)
    (hE_pos : 1 ≤ E) (hdom : 2 * (q + 1).choose 2 ≤ E) :
    minRainbowColors G ℓ ≤ E - (q + 1).choose 2 := by
  rcases hext with ⟨hGcard, v, A, B, hAB, _, hvB, hcov, _, hBq, hno, hBclique⟩
  rw [insert_fin_eq_classical v B] at hBclique
  have hpos : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hcut := cut_vertex_minRainbowColors_le hAB hcov hno hpos ℓ
  rw [insert_fin_eq_classical v A, insert_fin_eq_classical v B] at hcut
  have hEB_card : (blockEdges G (insert v B)).card = (q + 1).choose 2 := by
    have heq : blockEdges G (insert v B) = (completeOn (insert v B)).edgeFinset := by
      rw [← inducedOn_edgeFinset_eq_blockEdges]; ext e
      induction e using Sym2.ind with | _ x y =>
        rw [mem_inducedOn_edgeFinset, mem_completeOn_edgeFinset]
        exact ⟨fun ⟨hadj, hx, hy⟩ => ⟨hadj.ne, hx, hy⟩,
          fun ⟨hne, hx, hy⟩ => ⟨hBclique x hx y hy hne, hx, hy⟩⟩
    rw [heq, completeOn_card_edgeFinset, Finset.card_insert_of_notMem hvB, hBq]
  have hEA_card : (blockEdges G (insert v A)).card = E - (q + 1).choose 2 := by
    have hu := blockEdges_union (G := G) hcov hno
    have hd := blockEdges_disjoint (G := G) (v := v) hAB
    rw [insert_fin_eq_classical v A, insert_fin_eq_classical v B] at hu hd
    have hu' : blockEdges G (insert v A) ∪ blockEdges G (insert v B) = G.edgeFinset := by
      ext e; rw [← hu]; simp only [Finset.mem_union]
    have h1 := congrArg Finset.card hu'
    rw [Finset.card_union_of_disjoint hd, hGcard, hEB_card] at h1
    omega
  rw [hEA_card, hEB_card] at hcut
  exact hcut.trans (max_le le_rfl (by omega))

/-- `EXACT.md` Theorem: exact odd-cycle threshold and full extremal characterization for
both `k_ℓ(G)` and `χ_ℓ(G)` over all `n`-vertex graphs with at least `E = ⌊n²/4⌋ + j` edges. -/
theorem exact_odd_cycle_threshold_of_stability (hstab : UnifiedLinearStabilityProp) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (n ℓ j : ℕ), n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c * (n : ℝ) →
        1 ≤ j → (j : ℝ) ≤ c * (n : ℝ) →
        let E := n ^ 2 / 4 + j
        ∀ p q : ℕ, p + q = n - 1 → q ≤ p → E ≤ twoBlockCapacity p q →
          (∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → p ≤ p') →
          minMaxCompatibleGe n E ℓ = E - (q + 1).choose 2 ∧
          minRainbowPaletteGe n E ℓ = E - (q + 1).choose 2 ∧
          (∀ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card →
            (maxCompatible G ℓ = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E)) ∧
          (∀ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card →
            (minRainbowColors G ℓ = E - (q + 1).choose 2 ↔ IsExtremalTwoBlockGraph G p q E)) := by
  obtain ⟨δ, n₀, hδ, hn₀, hcut⟩ := cut_vertex_assertion hstab 4 (by norm_num)
  let c : ℝ := min (min δ (δ ^ 2)) (1 / 1000)
  have hc_pos : 0 < c := lt_min (lt_min hδ (pow_pos hδ 2)) (by norm_num)
  refine ⟨c, n₀, hc_pos, ?_⟩
  intro n ℓ j hn hℓ7 hℓodd hℓc hj1 hjc E p q hpq hqp hE_cap hcap_min
  have hn_ge : 1000000000 ≤ n := hn₀.trans hn
  have hc_le_δ : c ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_δ2 : c ≤ δ ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_1000 : c ≤ 1 / 1000 := min_le_right _ _
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hℓδ : (ℓ : ℝ) ≤ δ * (n : ℝ) := hℓc.trans (mul_le_mul_of_nonneg_right hc_le_δ (by linarith))
  have hjn : (j : ℝ) ≤ (n : ℝ) / 1000 := by
    have : c * (n : ℝ) ≤ (1 / 1000) * (n : ℝ) := mul_le_mul_of_nonneg_right hc_le_1000 (by linarith)
    linarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt j := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (j : ℝ) by positivity), Real.sqrt_nonneg j]
  have hsδ : Real.sqrt j ≤ δ * Real.sqrt n := by
    have h1 : (Real.sqrt j) ^ 2 ≤ (δ * Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
      exact hjc.trans (mul_le_mul_of_nonneg_right hc_le_δ2 (by linarith))
    have hnn : 0 ≤ δ * Real.sqrt n := by positivity
    nlinarith
  obtain ⟨hdom, htarget_ub⟩ := capacity_table_bounds (by omega) hj1 hjn hpq hqp hE_cap hcap_min
  let target := E - (q + 1).choose 2
  have hE_pos : 1 ≤ E := by dsimp only [E]; omega
  have hqE : (q + 1).choose 2 ≤ E := by omega
  -- Key lower bound + forward extremal implication for EVERY `G` with `E ≤ e(G)`
  have hlb_all : ∀ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card →
      target ≤ maxCompatible G ℓ ∧
      (maxCompatible G ℓ = target → IsExtremalTwoBlockGraph G p q E) := by
    intro G hGE
    by_cases hgt : target < maxCompatible G ℓ
    · exact ⟨le_of_lt hgt, fun h => absurd h (ne_of_gt hgt)⟩
    · have hle : maxCompatible G ℓ ≤ target := by omega
      have hk_r : (maxCompatible G ℓ : ℝ) ≤ (n : ℝ) ^ 2 / 8 + 4 * (n : ℝ) * Real.sqrt j :=
        (Nat.cast_le.mpr hle).trans htarget_ub
      have he_gt : n ^ 2 / 4 < G.edgeFinset.card := by dsimp only [E] at hGE; omega
      obtain ⟨v, A', B', hAB, hvA, hvB, hcov, hno, hcA, hcB⟩ :=
        hcut n ℓ (Real.sqrt j) G hn hℓ7 hℓodd hℓδ hs1 hsδ he_gt hk_r
      rw [← insert_fin_eq_classical v A'] at hcA
      rw [← insert_fin_eq_classical v B'] at hcB
      by_cases hord : B'.card ≤ A'.card
      · have hcv := cut_vertex_lower_bound_and_extremal (Fintype.card_fin n) hGE hpq hqp hcap_min
          hAB hvA hvB hcov hno hord hcA
        exact ⟨hcv.1, fun heq => hcv.2 heq hqE⟩
      · have hord' : A'.card ≤ B'.card := by omega
        have hcv := cut_vertex_lower_bound_and_extremal (Fintype.card_fin n) hGE hpq hqp hcap_min
          hAB.symm hvB hvA (fun x => by rcases hcov x with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3))
          (fun x hx y hy hadj => hno y hy x hx hadj.symm) hord' hcB
        exact ⟨hcv.1, fun heq => hcv.2 heq hqE⟩
  -- Every extremal graph achieves BOTH `maxCompatible = target` and `minRainbowColors = target`
  have hext_eq : ∀ G : SimpleGraph (Fin n), IsExtremalTwoBlockGraph G p q E →
      maxCompatible G ℓ = target ∧ minRainbowColors G ℓ = target := by
    intro G hext
    have hGE : E ≤ G.edgeFinset.card := le_of_eq hext.1.symm
    have h1 := (hlb_all G hGE).1
    have h2 := maxCompatible_le_minRainbowColors G ℓ
    have h3 := extremalTwoBlockGraph_minRainbowColors_le (ℓ := ℓ) hext hE_pos hdom
    omega
  -- Witness extremal graph `G₀`
  obtain ⟨G₀, hG₀_ext⟩ := exists_extremalTwoBlockGraph hpq (by omega) hE_cap hqE
  have hG₀_E : E ≤ G₀.edgeFinset.card := le_of_eq hG₀_ext.1.symm
  have hG₀_eq := hext_eq G₀ hG₀_ext
  have hmin_k_le : minMaxCompatibleGe n E ℓ ≤ target :=
    Nat.sInf_le ⟨G₀, hG₀_E, hG₀_eq.1⟩
  have hmin_chi_le : minRainbowPaletteGe n E ℓ ≤ target :=
    Nat.sInf_le ⟨G₀, hG₀_E, hG₀_eq.2⟩
  have hmin_k_ge : target ≤ minMaxCompatibleGe n E ℓ := by
    have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n), E ≤ G.edgeFinset.card ∧ maxCompatible G ℓ = k}.Nonempty :=
      ⟨target, G₀, hG₀_E, hG₀_eq.1⟩
    obtain ⟨G, hGE, hGk⟩ := Nat.sInf_mem hne
    unfold minMaxCompatibleGe; rw [← hGk]; exact (hlb_all G hGE).1
  have hmin_le := minMaxCompatibleGe_le_minRainbowPaletteGe (n := n) (E := E) (ℓ := ℓ) ⟨G₀, hG₀_E⟩
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro G hGE
    exact ⟨(hlb_all G hGE).2, fun hext => (hext_eq G hext).1⟩
  · intro G hGE
    refine ⟨fun hchi => ?_, fun hext => (hext_eq G hext).2⟩
    have h1 := (hlb_all G hGE).1
    have h2 := maxCompatible_le_minRainbowColors G ℓ
    exact (hlb_all G hGE).2 (by omega)

/-- `EXACT.md` one-extra-edge corollary (`j = 1`, `E = ⌊n²/4⌋ + 1`):
`M_ℓ(n, ⌊n²/4⌋ + 1) = χ_S(n, ⌊n²/4⌋ + 1, C_ℓ) = choose (m + 2) 2 - 1` for `n = 2m` and
`choose (m + 2) 2` for `n = 2m + 1`. -/
theorem exact_one_extra_edge_threshold_of_stability (hstab : UnifiedLinearStabilityProp) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (n ℓ : ℕ), n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c * (n : ℝ) →
        let E := n ^ 2 / 4 + 1
        let target := if Even n then (n / 2 + 2).choose 2 - 1 else (n / 2 + 2).choose 2
        minMaxCompatibleGe n E ℓ = target ∧ minRainbowPaletteGe n E ℓ = target := by
  obtain ⟨c, n₀, hc, hmain⟩ := exact_odd_cycle_threshold_of_stability hstab
  refine ⟨c, max n₀ (Nat.ceil (1 / c) + 10), hc, ?_⟩
  intro n ℓ hn hℓ7 hℓodd hℓc E target
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hnc : Nat.ceil (1 / c) + 10 ≤ n := (le_max_right _ _).trans hn
  have h1c : (1 : ℝ) ≤ c * (n : ℝ) := by
    have h1 : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / c) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / c) ≤ n)
    have h3 : 1 / c ≤ (n : ℝ) := h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hc)
    have hsimp : c * (1 / c) = 1 := by field_simp
    linarith
  by_cases hev : Even n
  · rcases hev with ⟨m, hm⟩
    have hm_ge : 5 ≤ m := by omega
    have hdiv : n ^ 2 / 4 = m * m := by
      have : n ^ 2 = 4 * (m * m) := by subst hm; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have hcap1 : E ≤ twoBlockCapacity (m + 1) (m - 2) := by
      have hc1 := exact_capacity_even m 1 (by omega)
      have hq : m - 1 - 1 = m - 2 := by omega
      rw [hq] at hc1; dsimp only [E]; rw [hdiv, hc1]; omega
    have hmin : ∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → m + 1 ≤ p' := by
      intro p' q' hpq' hqp' hcap'
      by_contra hlt
      have hp' : p' = m := by omega
      have hq' : q' = m - 1 := by omega
      have hc0 := exact_capacity_even m 0 (by omega)
      simp only [add_zero, Nat.sub_zero] at hc0
      rw [hp', hq', hc0] at hcap'; dsimp only [E] at hcap'; rw [hdiv] at hcap'; omega
    have hres := hmain n ℓ 1 hn0 hℓ7 hℓodd hℓc le_rfl (by simpa using h1c)
      (m + 1) (m - 2) (by omega) (by omega) hcap1 hmin
    have ht_eq : E - (m - 2 + 1).choose 2 = target := by
      have hev' : Even n := ⟨m, hm⟩
      dsimp only [target, E]; simp only [hev', ↓reduceIte]
      have hhalf : n / 2 = m := by omega
      have hq : m - 2 + 1 = m - 1 := by omega
      have hn_eq : n = 2 * m := by omega
      rw [hhalf, hq, hn_eq]
      exact exact_one_extra_edge_even m (by omega)
    rw [ht_eq] at hres
    exact ⟨hres.1, hres.2.1⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨m, hm⟩
    have hm_ge : 4 ≤ m := by omega
    have hdiv : n ^ 2 / 4 = m * (m + 1) := by
      have : n ^ 2 = 4 * (m * (m + 1)) + 1 := by subst hm; ring
      rw [this]; omega
    have hcap1 : E ≤ twoBlockCapacity (m + 1) (m - 1) := by
      have hc1 := exact_capacity_odd m 1 (by omega)
      dsimp only [E]; rw [hdiv, hc1]
    have hmin : ∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → m + 1 ≤ p' := by
      intro p' q' hpq' hqp' hcap'
      by_contra hlt
      have hp' : p' = m := by omega
      have hq' : q' = m := by omega
      have hc0 := exact_capacity_odd m 0 (by omega)
      simp only [add_zero, Nat.sub_zero] at hc0
      rw [hp', hq', hc0] at hcap'; dsimp only [E] at hcap'; rw [hdiv] at hcap'; omega
    have hres := hmain n ℓ 1 hn0 hℓ7 hℓodd hℓc le_rfl (by simpa using h1c)
      (m + 1) (m - 1) (by omega) (by omega) hcap1 hmin
    have ht_eq : E - (m - 1 + 1).choose 2 = target := by
      dsimp only [target, E]; simp only [hev, ↓reduceIte]
      have hhalf : n / 2 = m := by omega
      have hq : m - 1 + 1 = m := by omega
      rw [hhalf, hq, hm]
      exact exact_one_extra_edge_odd m (by omega)
    rw [ht_eq] at hres
    exact ⟨hres.1, hres.2.1⟩

end RainbowSevenCycle
