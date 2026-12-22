import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanSymplectic
import Conjectures.DensityFolkmanLinesTools

/-!
# First Probabilistic Bound: Incidence Coloring on `SpectralGQ` (`lines.md` §4)

Proves `exists_good_star_coloring`: on any `SpectralGQ Pt Ln q`, there exists
an incidence coloring `col : Pt → Fin (q + 1) → Fin r` such that for every line
profile `k : Ln → Fin (s + 1)` of density `ρ ≥ T / (q + 1)`, at least `t / 2`
points have every color receiving weight at least `ρ (q + 1) / (4 r)`.
-/

namespace DensityFolkman

open Finset

noncomputable section

/-- First probabilistic stage (`lines.md` §4): existence of an incidence coloring
`col : Pt → Fin (q + 1) → Fin r` simultaneously balanced across all heavy profiles. -/
theorem exists_good_star_coloring
    {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] [DecidableEq Pt] [DecidableEq Ln]
    {q r s : ℕ} (G : SpectralGQ Pt Ln q)
    (starEqv : ∀ P : Pt, Fin (q + 1) ≃ {ℓ : Ln // G.inc P ℓ})
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s) :
    let d : ℕ := q + 1
    let t : ℕ := (q + 1) * (q ^ 2 + 1)
    let T : ℝ := 10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))
    let η : ℝ := T / (d : ℝ)
    ∃ col : Pt → Fin d → Fin r,
      ∀ k : Ln → Fin (s + 1),
        η ≤ (∑ ℓ : Ln, ((k ℓ).1 : ℝ)) / ((t : ℝ) * (s : ℝ)) →
        let a : Ln → ℝ := fun ℓ => ((k ℓ).1 : ℝ) / (s : ℝ)
        let ρ : ℝ := (∑ ℓ : Ln, ((k ℓ).1 : ℝ)) / ((t : ℝ) * (s : ℝ))
        t / 2 ≤ (Finset.univ.filter (fun P : Pt =>
          ∀ i : Fin r,
            ρ * (d : ℝ) / (4 * (r : ℝ)) ≤
              ∑ m : Fin d, if col P m = i then a (starEqv P m).1 else 0)).card := by
  classical
  let _ := G.incDec
  let d : ℕ := q + 1
  let t : ℕ := (q + 1) * (q ^ 2 + 1)
  have ht_pt : Fintype.card Pt = t := G.card_pt
  have ht_ln : Fintype.card Ln = t := G.card_ln
  have ht_pos : 0 < t := by positivity
  have hd_pos : 0 < d := by positivity
  have ht_ge15 : 15 ≤ t := by
    have hq2 : 5 ≤ q ^ 2 + 1 := by nlinarith
    dsimp only [t]; nlinarith
  let T : ℝ := 10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))
  let η : ℝ := T / (d : ℝ)
  have hlog_ge : 1 < Real.log (2 * (r : ℝ) * (s : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (r : ℝ) * (s : ℝ) := by
      have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hs' : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    have hexp : Real.exp 1 < 2 * (r : ℝ) * (s : ℝ) :=
      lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h4
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp
  have hT_ge : 10000 ≤ T := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    dsimp only [T]; nlinarith
  have hT_pos : 0 < T := by linarith
  have hη_pos : 0 < η := div_pos hT_pos (by exact_mod_cast hd_pos)
  let Ω₁ := Pt → Fin d → Fin r
  have hcard_Ω₁ : (Fintype.card Ω₁ : ℝ) = ((r : ℝ) ^ d) ^ t := by
    simp only [Ω₁, Fintype.card_fun, Fintype.card_fin, ht_pt]
    push_cast; rfl
  have hcard_Ω₁_pos : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by
    rw [hcard_Ω₁]; positivity
  let profDens : (Ln → Fin (s + 1)) → ℝ :=
    fun k => (∑ ℓ : Ln, ((k ℓ).1 : ℝ)) / ((t : ℝ) * (s : ℝ))
  let BadProfiles := (Finset.univ : Finset (Ln → Fin (s + 1))).filter (fun k => η ≤ profDens k)
  let BadFor : (Ln → Fin (s + 1)) → Finset Ω₁ := fun k =>
    Finset.univ.filter (fun col : Ω₁ =>
      let a : Ln → ℝ := fun ℓ => ((k ℓ).1 : ℝ) / (s : ℝ)
      let ρ := profDens k
      (Finset.univ.filter (fun P : Pt =>
        ∀ i : Fin r,
          ρ * (d : ℝ) / (4 * (r : ℝ)) ≤
            ∑ m : Fin d, if col P m = i then a (starEqv P m).1 else 0)).card < t / 2)
  let p₀ : ℝ := (r : ℝ) * Real.exp (-T / (16 * (r : ℝ)))
  have hbad_prof : ∀ k ∈ BadProfiles,
      ((BadFor k).card : ℝ) ≤
        (2 : ℝ) ^ t * p₀ ^ (t / 4 + 1) * (Fintype.card Ω₁ : ℝ) := by
    intro k hk
    have hρ_ge : η ≤ profDens k := (Finset.mem_filter.mp hk).2
    let a : Ln → ℝ := fun ℓ => ((k ℓ).1 : ℝ) / (s : ℝ)
    let ρ := profDens k
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hη_pos hρ_ge
    have ha0 : ∀ ℓ, 0 ≤ a ℓ := fun ℓ => by dsimp only [a]; positivity
    have ha1 : ∀ ℓ, a ℓ ≤ 1 := fun ℓ => by
      dsimp only [a]
      rw [div_le_one (by exact_mod_cast (show 0 < s by omega))]
      exact_mod_cast Nat.lt_succ_iff.mp (k ℓ).2
    have havg : ∑ ℓ : Ln, a ℓ = ρ * (Fintype.card Ln : ℝ) := by
      dsimp only [a, ρ, profDens]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ht_ln]
      have hs0 : (s : ℝ) ≠ 0 := by positivity
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [hs0, ht0]
    let Elig : Finset Pt := Finset.univ.filter (fun P : Pt =>
      ρ * (d : ℝ) / 2 ≤ ∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0)
    have hbad_elig : ((Finset.univ.filter (fun P : Pt =>
        (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) < ρ * (d : ℝ) / 2)).card : ℝ) ≤
        (t : ℝ) / 8 := by
      have hspec := G.bad_points_of_profile a ha0 ha1 ρ hρ_pos havg
      have hd_cast : ((q : ℝ) + 1) = (d : ℝ) := by push_cast [d]; rfl
      rw [hd_cast, ht_pt] at hspec
      have hq_le_d : (q : ℝ) ≤ (d : ℝ) := by dsimp only [d]; push_cast; linarith
      have hT_le_ρd : T ≤ ρ * (d : ℝ) := by
        have := (div_le_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)).mp hρ_ge
        linarith
      have h8 : 8 * (q : ℝ) * (t : ℝ) / (ρ * (d : ℝ) ^ 2) ≤ (t : ℝ) / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h64 : 64 * (q : ℝ) ≤ ρ * (d : ℝ) ^ 2 := by nlinarith
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      exact le_trans hspec h8
    have hElig_card : t - t / 8 ≤ Elig.card := by
      have hcomp : Elig.card +
          (Finset.univ.filter (fun P : Pt =>
            (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) < ρ * (d : ℝ) / 2)).card = t := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Pt))
          (p := fun P : Pt => ρ * (d : ℝ) / 2 ≤ ∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0)
        simp only [not_le, Finset.card_univ, ht_pt] at h
        exact h
      have hbad_nat : (Finset.univ.filter (fun P : Pt =>
          (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) < ρ * (d : ℝ) / 2)).card ≤ t / 8 := by
        have h8 : ((Finset.univ.filter (fun P : Pt =>
            (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) < ρ * (d : ℝ) / 2)).card : ℝ) * 8 ≤
            (t : ℝ) := by linarith
        have h8n : (Finset.univ.filter (fun P : Pt =>
            (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) < ρ * (d : ℝ) / 2)).card * 8 ≤ t := by
          exact_mod_cast h8
        omega
      omega
    let BadP : Pt → Finset (Fin d → Fin r) := fun P =>
      Finset.univ.filter (fun c : Fin d → Fin r =>
        ∃ i : Fin r, (∑ m : Fin d, if c m = i then a (starEqv P m).1 else 0) <
          ρ * (d : ℝ) / (4 * (r : ℝ)))
    have hp₀_nonneg : 0 ≤ p₀ := by positivity
    have hBadP_le : ∀ P : Pt, P ∈ Elig →
        ((BadP P).card : ℝ) ≤ p₀ * (Fintype.card (Fin d → Fin r) : ℝ) := by
      intro P hP
      have hsum_eq : ∑ m : Fin d, a (starEqv P m).1 =
          ∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun m _ => (starEqv P m).1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (starEqv P m).2⟩
        · intro m₁ _ m₂ _ h; exact (starEqv P).injective (Subtype.ext h)
        · intro ℓ hℓ
          refine ⟨(starEqv P).symm ⟨ℓ, (Finset.mem_filter.mp hℓ).2⟩, Finset.mem_univ _, ?_⟩
          simp
      have hμ_ge : ρ * (d : ℝ) / (2 * (r : ℝ)) ≤
          (∑ m : Fin d, a (starEqv P m).1) / (r : ℝ) := by
        have hP' := (Finset.mem_filter.mp hP).2
        rw [← hsum_eq] at hP'
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hT_le_μ : T / (2 * (r : ℝ)) ≤ (∑ m : Fin d, a (starEqv P m).1) / (r : ℝ) := by
        have hT_le_ρd : T ≤ ρ * (d : ℝ) := by
          have := (div_le_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)).mp hρ_ge
          linarith
        have h1 : T / (2 * (r : ℝ)) ≤ ρ * (d : ℝ) / (2 * (r : ℝ)) := by gcongr
        exact le_trans h1 hμ_ge
      have hsub_union : BadP P ⊆ (Finset.univ : Finset (Fin r)).biUnion (fun i =>
          Finset.univ.filter (fun c : Fin d → Fin r =>
            (∑ m : Fin d, if c m = i then a (starEqv P m).1 else 0) <
              ((∑ m : Fin d, a (starEqv P m).1) / (r : ℝ)) / 2)) := by
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨i, hi⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have : ρ * (d : ℝ) / (4 * (r : ℝ)) = (ρ * (d : ℝ) / (2 * (r : ℝ))) / 2 := by ring
        linarith
      calc ((BadP P).card : ℝ)
          ≤ ∑ i : Fin r, ((Finset.univ.filter (fun c : Fin d → Fin r =>
              (∑ m : Fin d, if c m = i then a (starEqv P m).1 else 0) <
                ((∑ m : Fin d, a (starEqv P m).1) / (r : ℝ)) / 2)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin r, ((r : ℝ) ^ d *
              Real.exp (-((∑ m : Fin d, a (starEqv P m).1) / (r : ℝ)) / 8)) :=
            Finset.sum_le_sum fun i _ =>
              chernoff_lower_tail_fin (by omega) (fun m => a (starEqv P m).1)
                (fun m => ha0 _) (fun m => ha1 _) i
        _ ≤ ∑ _i : Fin r, ((r : ℝ) ^ d * Real.exp (-T / (16 * (r : ℝ)))) := by
            refine Finset.sum_le_sum fun _ _ =>
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have : -T / (16 * (r : ℝ)) = -(T / (2 * (r : ℝ))) / 8 := by ring
            linarith
        _ = p₀ * (Fintype.card (Fin d → Fin r) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
              nsmul_eq_mul, p₀]
            push_cast; ring
    let m := t / 4 + 1
    have hBadFor_sub : BadFor k ⊆ Finset.univ.filter (fun col : Ω₁ =>
        m ≤ (Elig.filter (fun P => col P ∈ BadP P)).card) := by
      intro col hcol
      have hlt := (Finset.mem_filter.mp hcol).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hgood_sub : Elig.filter (fun P => col P ∉ BadP P) ⊆
          Finset.univ.filter (fun P : Pt =>
            ∀ i : Fin r, ρ * (d : ℝ) / (4 * (r : ℝ)) ≤
              ∑ m : Fin d, if col P m = i then a (starEqv P m).1 else 0) := by
        intro P hP
        have hnot : col P ∉ BadP P := (Finset.mem_filter.mp hP).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        by_contra hlti
        push Not at hlti
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hlti⟩)
      have hsplit := Finset.card_filter_add_card_filter_not (s := Elig)
        (p := fun P => col P ∈ BadP P)
      have hgood_lt : (Elig.filter (fun P => col P ∉ BadP P)).card < t / 2 :=
        lt_of_le_of_lt (Finset.card_le_card hgood_sub) hlt
      omega
    have hmany := card_many_bad_coords
      (Bad := fun P : Pt => if P ∈ Elig then BadP P else ∅)
      (p := fun P : Pt => if P ∈ Elig then p₀ else 1)
      (fun P => by split_ifs <;> linarith)
      (fun P => by
        split_ifs with hP
        · exact hBadP_le P hP
        · simp)
      Elig m
    have hfilt_eq : ∀ col : Ω₁,
        Elig.filter (fun P => col P ∈ (if P ∈ Elig then BadP P else ∅)) =
          Elig.filter (fun P => col P ∈ BadP P) := by
      intro col; ext P; simp only [Finset.mem_filter]; by_cases hP : P ∈ Elig <;> simp [hP]
    simp_rw [hfilt_eq] at hmany
    have hprod_sum : (∑ B ∈ Elig.powersetCard m,
        ∏ P ∈ B, (if P ∈ Elig then p₀ else 1)) ≤ (2 : ℝ) ^ t * p₀ ^ m := by
      have heachB : ∀ B ∈ Elig.powersetCard m,
          ∏ P ∈ B, (if P ∈ Elig then p₀ else 1) = p₀ ^ m := by
        intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
        rw [Finset.prod_congr rfl (g := fun _ => p₀) (fun P hP => by simp [hBsub hP]),
          Finset.prod_const, hBcard]
      rw [Finset.sum_congr rfl heachB, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Elig.powersetCard m).card : ℝ) ≤ (2 : ℝ) ^ t := by
        have h1 : (Elig.powersetCard m).card ≤ (Finset.univ : Finset Pt).powerset.card :=
          Finset.card_le_card (fun B _ => Finset.mem_powerset.mpr (Finset.subset_univ B))
        rw [Finset.card_powerset, Finset.card_univ, ht_pt] at h1
        exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    calc ((BadFor k).card : ℝ)
        ≤ ((Finset.univ.filter (fun col : Ω₁ =>
            m ≤ (Elig.filter (fun P => col P ∈ BadP P)).card)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hBadFor_sub
      _ ≤ (∑ B ∈ Elig.powersetCard m, ∏ P ∈ B, (if P ∈ Elig then p₀ else 1)) *
            (Fintype.card Ω₁ : ℝ) := hmany
      _ ≤ ((2 : ℝ) ^ t * p₀ ^ m) * (Fintype.card Ω₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_sum (le_of_lt hcard_Ω₁_pos)
  -- Union bound over all `≤ (s + 1)^t` profiles.
  have htotal_lt : ((BadProfiles.biUnion BadFor).card : ℝ) < (Fintype.card Ω₁ : ℝ) := by
    have hp₀_lt : p₀ ≤ Real.exp (-8 * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
      have hr_le : (r : ℝ) ≤ Real.exp (Real.log (2 * (r : ℝ) * (s : ℝ))) := by
        rw [Real.exp_log (by positivity)]
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        nlinarith
      have hT_rate : Real.log (2 * (r : ℝ) * (s : ℝ)) - T / (16 * (r : ℝ)) ≤
          -8 * Real.log (2 * (r : ℝ) * (s : ℝ)) := by
        dsimp only [T]
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hdiv : 10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ)) / (16 * (r : ℝ)) =
            625 * (r : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) := by
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < r)]; ring
        rw [hdiv]
        nlinarith
      calc p₀ = (r : ℝ) * Real.exp (-T / (16 * (r : ℝ))) := rfl
        _ ≤ Real.exp (Real.log (2 * (r : ℝ) * (s : ℝ))) * Real.exp (-T / (16 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hr_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (Real.log (2 * (r : ℝ) * (s : ℝ)) + (-T / (16 * (r : ℝ)))) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (-8 * Real.log (2 * (r : ℝ) * (s : ℝ))) :=
            Real.exp_le_exp.mpr (by rw [neg_div, ← sub_eq_add_neg]; exact hT_rate)
    have hfactor_lt : ((s + 1 : ℕ) : ℝ) ^ t * ((2 : ℝ) ^ t * p₀ ^ (t / 4 + 1)) < 1 := by
      have hbase : ((s + 1 : ℕ) : ℝ) * 2 ≤ (2 * (r : ℝ) * (s : ℝ)) ^ 2 := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hrs : 2 * (s : ℝ) ≤ 2 * (r : ℝ) * (s : ℝ) := by nlinarith
        push_cast; nlinarith
      have h2s : ((s + 1 : ℕ) : ℝ) ^ t * (2 : ℝ) ^ t ≤
          Real.exp (2 * (t : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
        calc ((s + 1 : ℕ) : ℝ) ^ t * (2 : ℝ) ^ t
            = (((s + 1 : ℕ) : ℝ) * 2) ^ t := (mul_pow _ _ t).symm
          _ ≤ ((2 * (r : ℝ) * (s : ℝ)) ^ 2) ^ t := pow_le_pow_left₀ (by positivity) hbase t
          _ = (Real.exp (Real.log (2 * (r : ℝ) * (s : ℝ)))) ^ (2 * t) := by
              rw [Real.exp_log (by positivity), ← pow_mul]
          _ = Real.exp (2 * (t : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
              rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have hp_pow : p₀ ^ (t / 4 + 1) ≤
          Real.exp (-2 * (t : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) - 1) := by
        calc p₀ ^ (t / 4 + 1)
            ≤ (Real.exp (-8 * Real.log (2 * (r : ℝ) * (s : ℝ)))) ^ (t / 4 + 1) :=
              pow_le_pow_left₀ (by positivity) hp₀_lt _
          _ = Real.exp (((t / 4 + 1 : ℕ) : ℝ) * (-8 * Real.log (2 * (r : ℝ) * (s : ℝ)))) :=
              (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-2 * (t : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) - 1) := by
              apply Real.exp_le_exp.mpr
              have hm_ge_strict : (t : ℝ) / 4 + 1 / 4 ≤ ((t / 4 + 1 : ℕ) : ℝ) := by
                have : t + 1 ≤ 4 * (t / 4 + 1) := by omega
                have : (t : ℝ) + 1 ≤ 4 * ((t / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              nlinarith
      calc ((s + 1 : ℕ) : ℝ) ^ t * ((2 : ℝ) ^ t * p₀ ^ (t / 4 + 1))
          = (((s + 1 : ℕ) : ℝ) ^ t * (2 : ℝ) ^ t) * p₀ ^ (t / 4 + 1) := by ring
        _ ≤ Real.exp (2 * (t : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ))) *
              Real.exp (-2 * (t : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) - 1) :=
            mul_le_mul h2s hp_pow (by positivity) (by positivity)
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
        _ = 1 := Real.exp_zero
    have hcard_BP : (BadProfiles.card : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ t := by
      have h1 : BadProfiles.card ≤ Fintype.card (Ln → Fin (s + 1)) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, ht_ln] at h1
      exact_mod_cast h1
    calc ((BadProfiles.biUnion BadFor).card : ℝ)
        ≤ ∑ k ∈ BadProfiles, ((BadFor k).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ BadProfiles, ((2 : ℝ) ^ t * p₀ ^ (t / 4 + 1) * (Fintype.card Ω₁ : ℝ)) :=
          Finset.sum_le_sum hbad_prof
      _ = (BadProfiles.card : ℝ) * ((2 : ℝ) ^ t * p₀ ^ (t / 4 + 1) * (Fintype.card Ω₁ : ℝ)) := by
          simp
      _ ≤ ((s + 1 : ℕ) : ℝ) ^ t * ((2 : ℝ) ^ t * p₀ ^ (t / 4 + 1) * (Fintype.card Ω₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_BP (by positivity)
      _ = (((s + 1 : ℕ) : ℝ) ^ t * ((2 : ℝ) ^ t * p₀ ^ (t / 4 + 1))) * (Fintype.card Ω₁ : ℝ) := by
          ring
      _ < 1 * (Fintype.card Ω₁ : ℝ) :=
          mul_lt_mul_of_pos_right hfactor_lt hcard_Ω₁_pos
      _ = (Fintype.card Ω₁ : ℝ) := one_mul _
  have hlt_nat : (BadProfiles.biUnion BadFor).card < Fintype.card Ω₁ := by
    exact_mod_cast htotal_lt
  have hne : ((Finset.univ : Finset Ω₁) \ (BadProfiles.biUnion BadFor)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω₁) ⊆ BadProfiles.biUnion BadFor :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨col, hcol⟩ := hne
  have hnot_in : col ∉ BadProfiles.biUnion BadFor := (Finset.mem_sdiff.mp hcol).2
  refine ⟨col, fun k hk => ?_⟩
  by_contra hlt
  dsimp only at hlt
  push Not at hlt
  exact hnot_in (Finset.mem_biUnion.mpr ⟨k,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)

end

end DensityFolkman
