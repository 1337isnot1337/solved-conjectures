import Mathlib.Combinatorics.SimpleGraph.Clique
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
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanSymplectic
import Conjectures.DensityFolkmanLinesTools
import Conjectures.DensityFolkmanLinesColor

/-!
# Second Probabilistic Bound & Lifted Graph Existence (`lines.md` §5)

Combines `exists_good_star_coloring` (`lines.md` §4) with independent uniform
permutations `π : Pt → Fin (q + 1) → Equiv.Perm (Fin s)` (`lines.md` §5) to
prove `exists_gq_lifted_graph`: on any `SpectralGQ Pt Ln q`, there exists a
lifted graph `G₀` on `Ln × Fin s` with `α(G₀) = s` and every `s`-avoiding
subset `W` satisfying `(W.card : ℝ) ≤ (T / d) * (t * s)`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

/-- Main probabilistic lifting theorem (`lines.md` §§4–5):
Given a `SpectralGQ Pt Ln q` (`q ≥ 2`), an equalized base graph `base` on
`Fin r × Fin s` (`r ≥ 1`, `s ≥ 2`, `s ≤ r * h`), and `T ≤ q + 1`, there exists
a graph `G₀` on `Ln × Fin s` with `α(G₀) = s` such that every subset `W` avoiding
independent `s`-sets has `(W.card : ℝ) ≤ (T / (q + 1)) * (t * s)`. -/
theorem exists_gq_lifted_graph
    {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] [DecidableEq Pt] [DecidableEq Ln]
    {q r s h : ℕ} (G : SpectralGQ Pt Ln q) (base : EqualizedBaseGraph r s h)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s) (hh : s ≤ r * h)
    (_hT_le : (10000 : ℝ) * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ)) ≤ (q : ℝ) + 1) :
    ∃ G₀ : SimpleGraph (Ln × Fin s),
      HasIndepNum G₀ s ∧
      ∀ W : Finset (Ln × Fin s), AvoidsMaxIndep G₀ s W →
        (W.card : ℝ) ≤
          ((10000 : ℝ) * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ)) / ((q : ℝ) + 1)) *
            (Fintype.card (Ln × Fin s) : ℝ) := by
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
  let starEqv : ∀ P : Pt, Fin d ≃ {ℓ : Ln // G.inc P ℓ} := fun P =>
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype, G.pt_deg P])).symm
  -- Step 1: Fix a balanced incidence coloring from `exists_good_star_coloring`.
  obtain ⟨col, hcol⟩ := exists_good_star_coloring (s := s) (r := r) G starEqv hq hr hs
  -- Step 2: Choose bijections `π : Pt → Fin d → Equiv.Perm (Fin s)` uniformly.
  let Ω₂ := Pt → Fin d → Equiv.Perm (Fin s)
  have hcard_Ω₂_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := by
    have : 0 < Fintype.card Ω₂ := Fintype.card_pos_iff.mpr ⟨fun _ _ => Equiv.refl _⟩
    exact_mod_cast this
  let mkPhi : Ω₂ → Pt → Ln → Fin s → Fin r × Fin s := fun π P ℓ a =>
    if hinc : G.inc P ℓ then
      let m := (starEqv P).symm ⟨ℓ, hinc⟩
      (col P m, π P m a)
    else (⟨0, by omega⟩, a)
  let u : ℕ := (s + r - 1) / r
  have hu_pos : 0 < u := by
    have : r ≤ s + r - 1 := by omega
    exact Nat.div_pos this (by omega)
  have hu_le_h : u ≤ h := by
    have h1 : s + r - 1 < r * (h + 1) := by
      have : r * (h + 1) = r * h + r := by ring
      omega
    have h2 : (s + r - 1) / r < h + 1 := Nat.div_lt_of_lt_mul h1
    omega
  have hu_ge_sr : (s : ℝ) / (r : ℝ) ≤ (u : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < r by omega))]
    have h1 : s ≤ u * r := by
      have hmod := Nat.div_add_mod (s + r - 1) r
      have hlt := Nat.mod_lt (s + r - 1) (show 0 < r by omega)
      rw [Nat.mul_comm] at hmod
      dsimp only [u]; omega
    exact_mod_cast h1
  let profDens : (Ln → Fin (s + 1)) → ℝ :=
    fun k => (∑ ℓ : Ln, ((k ℓ).1 : ℝ)) / ((t : ℝ) * (s : ℝ))
  let HeavyW := (Finset.univ : Finset (Finset (Ln × Fin s))).filter
    (fun W => η * ((t : ℝ) * (s : ℝ)) ≤ (W.card : ℝ))
  let BadW : Finset (Ln × Fin s) → Finset Ω₂ := fun W =>
    Finset.univ.filter (fun π : Ω₂ =>
      AvoidsMaxIndep (gqLiftGraph G.toGQIncidence base.graph s (mkPhi π)) s W)
  have hBadW_le : ∀ W ∈ HeavyW,
      ((BadW W).card : ℝ) ≤
        Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) * (Fintype.card Ω₂ : ℝ) := by
    intro W hW
    have hW_big : η * ((t : ℝ) * (s : ℝ)) ≤ (W.card : ℝ) := (Finset.mem_filter.mp hW).2
    let Wline : Ln → Finset (Fin s) := fun ℓ => Finset.univ.filter (fun a => (ℓ, a) ∈ W)
    let k : Ln → Fin (s + 1) := fun ℓ =>
      ⟨(Wline ℓ).card, Nat.lt_succ_of_le (by
        have h := Finset.card_le_univ (Wline ℓ); rwa [Fintype.card_fin] at h)⟩
    have hsum_k : ∑ ℓ : Ln, ((k ℓ).1 : ℝ) = (W.card : ℝ) := by
      have hnat : ∑ ℓ : Ln, (Wline ℓ).card = W.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := Prod.fst) (s := W) (t := (Finset.univ : Finset Ln))
          (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        refine Finset.card_bij (fun a _ => (ℓ, a)) ?_ ?_ ?_
        · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩
        · intro a₁ _ a₂ _ h; exact congrArg Prod.snd h
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxW, hfst⟩
          exact ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            convert hxW using 1; exact Prod.ext hfst.symm rfl⟩,
            Prod.ext hfst.symm rfl⟩
      exact_mod_cast hnat
    have hρ_ge : η ≤ profDens k := by
      dsimp only [profDens]
      rw [hsum_k, le_div_iff₀ (by positivity)]
      exact hW_big
    let a : Ln → ℝ := fun ℓ => ((k ℓ).1 : ℝ) / (s : ℝ)
    let ρ := profDens k
    let GoodPts : Finset Pt := Finset.univ.filter (fun P : Pt =>
      ∀ i : Fin r,
        ρ * (d : ℝ) / (4 * (r : ℝ)) ≤
          ∑ m : Fin d, if col P m = i then a (starEqv P m).1 else 0)
    have hGoodPts_card : t / 2 ≤ GoodPts.card := hcol k hρ_ge
    let FailP : Pt → Finset (Fin d → Equiv.Perm (Fin s)) := fun P =>
      Finset.univ.filter (fun πP : Fin d → Equiv.Perm (Fin s) =>
        ∃ U ∈ (Finset.univ : Finset (Fin r × Fin s)).powersetCard u,
          ∀ m : Fin d, ∀ x ∈ Wline (starEqv P m).1, (col P m, πP m x) ∉ U)
    have hBadW_sub : BadW W ⊆ Finset.univ.filter (fun π : Ω₂ =>
        ∀ P ∈ GoodPts, π P ∈ FailP P) := by
      intro π hπ
      have havoid := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P _ => ?_⟩
      let Hit : Finset (Fin r × Fin s) :=
        (W.filter (fun x => G.inc P x.1)).image (fun x => mkPhi π P x.1 x.2)
      have hMiss_hit : HittingSet base.graph s Hitᶜ := by
        intro I_F hIF hcardF
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hpre : ∀ y ∈ I_F, ∃ x ∈ W, G.inc P x.1 ∧ mkPhi π P x.1 x.2 = y := by
          intro y hy
          have hyHit : y ∈ Hit := by
            by_contra hnot
            have : y ∈ I_F ∩ Hitᶜ := Finset.mem_inter.mpr ⟨hy, Finset.mem_compl.mpr hnot⟩
            rw [hemp] at this
            exact Finset.notMem_empty y this
          rcases Finset.mem_image.mp hyHit with ⟨x, hx, rfl⟩
          rcases Finset.mem_filter.mp hx with ⟨hxW, hxinc⟩
          exact ⟨x, hxW, hxinc, rfl⟩
        obtain ⟨I, hIsub, hIind, hIcard⟩ :=
          gqLiftGraph_indep_lift G.toGQIncidence base.graph s (mkPhi π) P W I_F hIF hpre
        have hlt := havoid I hIsub hIind
        omega
      have hMiss_ge : u ≤ Hitᶜ.card := le_trans hu_le_h (base.hitting Hitᶜ hMiss_hit)
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hMiss_ge
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, U,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩, ?_⟩
      intro m x hx hmemU
      have hxW : ((starEqv P m).1, x) ∈ W := (Finset.mem_filter.mp hx).2
      have hinc : G.inc P (starEqv P m).1 := (starEqv P m).2
      have hphi_eq : mkPhi π P (starEqv P m).1 x = (col P m, π P m x) := by
        simp only [mkPhi, hinc, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      have hhit : (col P m, π P m x) ∈ Hit := by
        rw [← hphi_eq]
        exact Finset.mem_image.mpr
          ⟨((starEqv P m).1, x), Finset.mem_filter.mpr ⟨hxW, hinc⟩, rfl⟩
      exact (Finset.mem_compl.mp (hUsub hmemU)) hhit
    let q₀ : ℝ := Real.exp (-T * (s : ℝ) / (8 * (r : ℝ) ^ 2))
    have hFailP_le : ∀ P ∈ GoodPts,
        ((FailP P).card : ℝ) ≤ q₀ * (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ) := by
      intro P hP
      have hP_good := (Finset.mem_filter.mp hP).2
      let Ev : Finset (Fin r × Fin s) → Finset (Fin d → Equiv.Perm (Fin s)) := fun U =>
        Finset.univ.filter (fun πP =>
          ∀ m : Fin d, ∀ x ∈ Wline (starEqv P m).1, (col P m, πP m x) ∉ U)
      have hFail_sub : FailP P ⊆
          ((Finset.univ : Finset (Fin r × Fin s)).powersetCard u).biUnion Ev := by
        intro πP hπP
        rcases (Finset.mem_filter.mp hπP).2 with ⟨U, hU, hmiss⟩
        exact Finset.mem_biUnion.mpr ⟨U, hU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss⟩⟩
      have hEv_le : ∀ U ∈ (Finset.univ : Finset (Fin r × Fin s)).powersetCard u,
          ((Ev U).card : ℝ) ≤
            Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) *
              (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ) := by
        intro U hU
        have hUcard : U.card = u := (Finset.mem_powersetCard.mp hU).2
        let Urow : Fin r → Finset (Fin s) := fun i =>
          Finset.univ.filter (fun b : Fin s => (i, b) ∈ U)
        have hsum_U : ∑ i : Fin r, ((Urow i).card : ℝ) = (u : ℝ) := by
          have hnat : ∑ i : Fin r, (Urow i).card = U.card := by
            have hfib := Finset.card_eq_sum_card_fiberwise
              (f := Prod.fst) (s := U) (t := (Finset.univ : Finset (Fin r)))
              (fun _ _ => Finset.mem_univ _)
            rw [hfib]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.card_bij (fun b _ => (i, b)) ?_ ?_ ?_
            · intro b hb; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
            · intro b₁ _ b₂ _ h; exact congrArg Prod.snd h
            · intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyU, hfst⟩
              exact ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                convert hyU using 1; exact Prod.ext hfst.symm rfl⟩,
                Prod.ext hfst.symm rfl⟩
          rw [← hUcard]; exact_mod_cast hnat
        let fset : Fin d → Finset (Equiv.Perm (Fin s)) := fun m =>
          Finset.univ.filter (fun σ : Equiv.Perm (Fin s) =>
            ∀ x ∈ Wline (starEqv P m).1, σ x ∉ Urow (col P m))
        have hEv_eq : Ev U = Fintype.piFinset fset := by
          ext πP
          simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
            fset, Urow]
        rw [hEv_eq, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
        push_cast
        have hprod_le : ∏ m : Fin d, ((fset m).card : ℝ) ≤
            ∏ m : Fin d, ((s.factorial : ℝ) *
              Real.exp (-a (starEqv P m).1 * ((Urow (col P m)).card : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun m _ => Nat.cast_nonneg _) fun m _ => ?_
          simpa [fset, a, k] using card_perm_avoiding_le_exp (by omega)
            (Wline (starEqv P m).1) (Urow (col P m))
        have hsum_exp : ∑ m : Fin d, a (starEqv P m).1 * ((Urow (col P m)).card : ℝ) ≥
            T * (u : ℝ) / (4 * (r : ℝ)) := by
          have hT_le_ρd : T ≤ ρ * (d : ℝ) := by
            have := (div_le_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)).mp hρ_ge
            linarith
          have hrew : ∑ m : Fin d, a (starEqv P m).1 * ((Urow (col P m)).card : ℝ) =
              ∑ i : Fin r, ((Urow i).card : ℝ) *
                (∑ m : Fin d, if col P m = i then a (starEqv P m).1 else 0) := by
            have h1 : ∀ m : Fin d, a (starEqv P m).1 * ((Urow (col P m)).card : ℝ) =
                ∑ i : Fin r, if col P m = i then
                  ((Urow i).card : ℝ) * a (starEqv P m).1 else 0 := by
              intro m
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
          rw [hrew]
          calc ∑ i : Fin r, ((Urow i).card : ℝ) *
                (∑ m : Fin d, if col P m = i then a (starEqv P m).1 else 0)
              ≥ ∑ i : Fin r, ((Urow i).card : ℝ) * (ρ * (d : ℝ) / (4 * (r : ℝ))) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (hP_good i) (Nat.cast_nonneg _)
            _ = (u : ℝ) * (ρ * (d : ℝ) / (4 * (r : ℝ))) := by
                rw [← Finset.sum_mul, hsum_U]
            _ ≥ (u : ℝ) * (T / (4 * (r : ℝ))) := by gcongr
            _ = T * (u : ℝ) / (4 * (r : ℝ)) := by ring
        calc ∏ m : Fin d, ((fset m).card : ℝ)
            ≤ ∏ m : Fin d, ((s.factorial : ℝ) *
                Real.exp (-a (starEqv P m).1 * ((Urow (col P m)).card : ℝ))) := hprod_le
          _ = (s.factorial : ℝ) ^ d *
                Real.exp (∑ m : Fin d, -a (starEqv P m).1 * ((Urow (col P m)).card : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Real.exp_sum]
          _ ≤ (s.factorial : ℝ) ^ d * Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : ∑ m : Fin d, -a (starEqv P m).1 * ((Urow (col P m)).card : ℝ) =
                  -(∑ m : Fin d, a (starEqv P m).1 * ((Urow (col P m)).card : ℝ)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun m _ => by ring
              rw [this, neg_mul, neg_div]
              linarith
          _ = Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) * (s.factorial : ℝ) ^ Fintype.card (Fin d) := by
              rw [Fintype.card_fin, mul_comm]
      have hcount_U : (((Finset.univ : Finset (Fin r × Fin s)).powersetCard u).card : ℝ) ≤
          (Real.exp 1 * (r : ℝ) ^ 2) ^ u := by
        have h1 : ((Finset.univ : Finset (Fin r × Fin s)).powersetCard u).card =
            (r * s).choose u := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
        rw [h1]
        have hch := choose_le_exp_pow (r * s) u hu_pos
        have hbase : Real.exp 1 * ((r * s : ℕ) : ℝ) / (u : ℝ) ≤ Real.exp 1 * (r : ℝ) ^ 2 := by
          push_cast
          rw [div_le_iff₀ (by exact_mod_cast hu_pos : (0 : ℝ) < u)]
          have hsr : (s : ℝ) ≤ (u : ℝ) * (r : ℝ) :=
            (div_le_iff₀ (by exact_mod_cast (show 0 < r by omega))).mp hu_ge_sr
          have he : 0 < Real.exp 1 := Real.exp_pos 1
          have h1 : (r : ℝ) * (s : ℝ) ≤ (r : ℝ) ^ 2 * (u : ℝ) := by nlinarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt he)
          linarith
        exact le_trans hch (pow_le_pow_left₀ (by positivity) hbase u)
      have hcomb_U : (Real.exp 1 * (r : ℝ) ^ 2) ^ u *
          Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) ≤ q₀ := by
        have hbase_exp : Real.exp 1 * (r : ℝ) ^ 2 ≤
            Real.exp (3 * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
          have hr_le : (r : ℝ) ≤ 2 * (r : ℝ) * (s : ℝ) := by
            have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
            nlinarith
          have hr2_le : (r : ℝ) ^ 2 ≤ Real.exp (2 * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
            calc (r : ℝ) ^ 2 ≤ (2 * (r : ℝ) * (s : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hr_le 2
              _ = (Real.exp (Real.log (2 * (r : ℝ) * (s : ℝ)))) ^ 2 := by
                  rw [Real.exp_log (by positivity)]
              _ = Real.exp (2 * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
                  rw [← Real.exp_nat_mul]; push_cast; ring_nf
          calc Real.exp 1 * (r : ℝ) ^ 2
              ≤ Real.exp (Real.log (2 * (r : ℝ) * (s : ℝ))) *
                  Real.exp (2 * Real.log (2 * (r : ℝ) * (s : ℝ))) :=
                mul_le_mul (Real.exp_le_exp.mpr (le_of_lt hlog_ge)) hr2_le
                  (by positivity) (by positivity)
            _ = Real.exp (3 * Real.log (2 * (r : ℝ) * (s : ℝ))) := by
                rw [← Real.exp_add]; ring_nf
        calc (Real.exp 1 * (r : ℝ) ^ 2) ^ u * Real.exp (-T * (u : ℝ) / (4 * (r : ℝ)))
            ≤ (Real.exp (3 * Real.log (2 * (r : ℝ) * (s : ℝ)))) ^ u *
                Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase_exp u)
                (by positivity)
          _ = Real.exp ((u : ℝ) * (3 * Real.log (2 * (r : ℝ) * (s : ℝ))) +
                (-T * (u : ℝ) / (4 * (r : ℝ)))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-T * (u : ℝ) / (8 * (r : ℝ))) := by
              apply Real.exp_le_exp.mpr
              dsimp only [T]
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
              have hneg1 : -(10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))) * (u : ℝ) /
                  (4 * (r : ℝ)) = -2500 * (r : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) * (u : ℝ) := by
                field_simp [ne_of_gt (by positivity : (0 : ℝ) < r)]; ring
              have hneg2 : -(10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))) * (u : ℝ) /
                  (8 * (r : ℝ)) = -1250 * (r : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) * (u : ℝ) := by
                field_simp [ne_of_gt (by positivity : (0 : ℝ) < r)]; ring
              rw [hneg1, hneg2]
              have h1 : (3 : ℝ) ≤ 1250 * (r : ℝ) := by linarith
              have h2 : 0 ≤ (u : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) := by positivity
              have h3 := mul_le_mul_of_nonneg_right h1 h2
              linarith
          _ ≤ q₀ := by
              dsimp only [q₀]
              apply Real.exp_le_exp.mpr
              have h1 : T * (s : ℝ) / (8 * (r : ℝ) ^ 2) ≤ T * (u : ℝ) / (8 * (r : ℝ)) := by
                have heq : T * (s : ℝ) / (8 * (r : ℝ) ^ 2) =
                    (T / (8 * (r : ℝ))) * ((s : ℝ) / (r : ℝ)) := by ring
                have heq2 : T * (u : ℝ) / (8 * (r : ℝ)) = (T / (8 * (r : ℝ))) * (u : ℝ) := by ring
                rw [heq, heq2]
                exact mul_le_mul_of_nonneg_left hu_ge_sr (by positivity)
              rw [neg_mul, neg_div, neg_mul, neg_div]
              linarith
      calc ((FailP P).card : ℝ)
          ≤ ∑ U ∈ (Finset.univ : Finset (Fin r × Fin s)).powersetCard u, ((Ev U).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hFail_sub) Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin r × Fin s)).powersetCard u,
              (Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) *
                (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ)) :=
            Finset.sum_le_sum hEv_le
        _ = (((Finset.univ : Finset (Fin r × Fin s)).powersetCard u).card : ℝ) *
              Real.exp (-T * (u : ℝ) / (4 * (r : ℝ))) *
                (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ) := by
            simp [mul_assoc]
        _ ≤ ((Real.exp 1 * (r : ℝ) ^ 2) ^ u * Real.exp (-T * (u : ℝ) / (4 * (r : ℝ)))) *
              (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ) := by
            gcongr
        _ ≤ q₀ * (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ) :=
            mul_le_mul_of_nonneg_right hcomb_U (Nat.cast_nonneg _)
    let fsetP : Pt → Finset (Fin d → Equiv.Perm (Fin s)) := fun P =>
      if P ∈ GoodPts then FailP P else Finset.univ
    have hprod_eq : Finset.univ.filter (fun π : Ω₂ => ∀ P ∈ GoodPts, π P ∈ FailP P) =
        Fintype.piFinset fsetP := by
      ext π
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and, fsetP]
      constructor
      · intro h P; split_ifs with hP
        · exact h P hP
        · exact Finset.mem_univ _
      · intro h P hP; have := h P; simpa [hP] using this
    have hq_pow : q₀ ^ GoodPts.card ≤ Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) := by
      dsimp only [q₀]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hgood_ge : (t : ℝ) / 3 ≤ (GoodPts.card : ℝ) := by
        have hnat : t ≤ 3 * GoodPts.card := by omega
        have hreal : (t : ℝ) ≤ 3 * (GoodPts.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hpos : 0 ≤ T * (s : ℝ) / (8 * (r : ℝ) ^ 2) := by positivity
      have hmul : (t : ℝ) / 3 * (T * (s : ℝ) / (8 * (r : ℝ) ^ 2)) ≤
          (GoodPts.card : ℝ) * (T * (s : ℝ) / (8 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hgood_ge hpos
      have hlhs : (GoodPts.card : ℝ) * (-T * (s : ℝ) / (8 * (r : ℝ) ^ 2)) =
          -((GoodPts.card : ℝ) * (T * (s : ℝ) / (8 * (r : ℝ) ^ 2))) := by ring
      have hrhs : -T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2) =
          -((t : ℝ) / 3 * (T * (s : ℝ) / (8 * (r : ℝ) ^ 2))) := by ring
      linarith
    calc ((BadW W).card : ℝ)
        ≤ ((Fintype.piFinset fsetP).card : ℝ) := by
          rw [← hprod_eq]; exact_mod_cast Finset.card_le_card hBadW_sub
      _ = ∏ P : Pt, ((fsetP P).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
      _ ≤ ∏ P : Pt, ((if P ∈ GoodPts then q₀ else 1) *
            (Fintype.card (Fin d → Equiv.Perm (Fin s)) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun P _ => Nat.cast_nonneg _) fun P _ => ?_
          dsimp only [fsetP]
          split_ifs with hP
          · exact hFailP_le P hP
          · simp
      _ = q₀ ^ GoodPts.card * (Fintype.card Ω₂ : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.prod_const, show (Finset.univ.filter (fun P => P ∈ GoodPts)) = GoodPts by
              ext P; simp, Finset.prod_const, Finset.card_univ]
          simp only [Ω₂, Fintype.card_fun]
          push_cast; rfl
      _ ≤ Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) * (Fintype.card Ω₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hq_pow (le_of_lt hcard_Ω₂_pos)
  have htotal_W : ((HeavyW.biUnion BadW).card : ℝ) < (Fintype.card Ω₂ : ℝ) := by
    have hcard_HW : (HeavyW.card : ℝ) ≤ (2 : ℝ) ^ (t * s) := by
      have h1 : HeavyW.card ≤ Fintype.card (Finset (Ln × Fin s)) := Finset.card_le_univ _
      rw [Fintype.card_finset, Fintype.card_prod, ht_ln, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hprod_lt : (2 : ℝ) ^ (t * s) *
        Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) < 1 := by
      have h2_exp : (2 : ℝ) ^ (t * s) = Real.exp (((t * s : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2_exp, ← Real.exp_add]
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      dsimp only [T]
      push_cast
      have hdiv : -(10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))) * (s : ℝ) * (t : ℝ) /
          (24 * (r : ℝ) ^ 2) =
          -(1250 / 3) * Real.log (2 * (r : ℝ) * (s : ℝ)) * (s : ℝ) * (t : ℝ) := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < r)]; ring
      rw [hdiv]
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hst : 0 < (t : ℝ) * (s : ℝ) := by positivity
      have h1 : Real.log 2 < (1250 / 3 : ℝ) * Real.log (2 * (r : ℝ) * (s : ℝ)) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hst
      linarith
    calc ((HeavyW.biUnion BadW).card : ℝ)
        ≤ ∑ W ∈ HeavyW, ((BadW W).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ HeavyW, (Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) *
            (Fintype.card Ω₂ : ℝ)) := Finset.sum_le_sum hBadW_le
      _ = (HeavyW.card : ℝ) * (Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) *
            (Fintype.card Ω₂ : ℝ)) := by simp
      _ ≤ (2 : ℝ) ^ (t * s) * (Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2)) *
            (Fintype.card Ω₂ : ℝ)) := mul_le_mul_of_nonneg_right hcard_HW (by positivity)
      _ = ((2 : ℝ) ^ (t * s) * Real.exp (-T * (s : ℝ) * (t : ℝ) / (24 * (r : ℝ) ^ 2))) *
            (Fintype.card Ω₂ : ℝ) := by ring
      _ < 1 * (Fintype.card Ω₂ : ℝ) := mul_lt_mul_of_pos_right hprod_lt hcard_Ω₂_pos
      _ = (Fintype.card Ω₂ : ℝ) := one_mul _
  have hlt_nat : (HeavyW.biUnion BadW).card < Fintype.card Ω₂ := by exact_mod_cast htotal_W
  have hne : ((Finset.univ : Finset Ω₂) \ (HeavyW.biUnion BadW)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨π, hπ⟩ := hne
  have hnot_in : π ∉ HeavyW.biUnion BadW := (Finset.mem_sdiff.mp hπ).2
  let G₀ := gqLiftGraph G.toGQIncidence base.graph s (mkPhi π)
  refine ⟨G₀, ?_, ?_⟩
  · have hφ_inj : ∀ P ℓ, G.inc P ℓ → Function.Injective (mkPhi π P ℓ) := by
      intro P ℓ hinc a b hab
      simp only [mkPhi, hinc, ↓reduceDIte, Prod.mk.injEq] at hab
      exact (π P _).injective hab.2
    have hφ_ind : ∀ P ℓ, G.inc P ℓ → base.graph.IsIndepSet (Set.range (mkPhi π P ℓ)) := by
      intro P ℓ hinc x hx y hy hxy hadj
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      simp only [mkPhi, hinc, ↓reduceDIte] at hxy hadj
      exact base.row_indep (col P ((starEqv P).symm ⟨ℓ, hinc⟩))
        ⟨π P _ a, rfl⟩ ⟨π P _ b, rfl⟩ hxy hadj
    constructor
    · have hLn_ne : Nonempty Ln := Fintype.card_pos_iff.mp (by rw [ht_ln]; exact ht_pos)
      obtain ⟨ℓ₀⟩ := hLn_ne
      refine ⟨(Finset.univ : Finset (Fin s)).image (fun a => (ℓ₀, a)), ?_, ?_⟩
      · rintro _ hx _ hy _ hadj
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact hadj.1 rfl
      · rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
          Finset.card_univ, Fintype.card_fin]
    · intro I hI
      by_cases hIne : I.Nonempty
      · obtain ⟨P, _, hinj, himg⟩ :=
          gqLiftGraph_indep_le G.toGQIncidence base.graph s (mkPhi π) hφ_inj hφ_ind I hI hIne
        rw [← Finset.card_image_of_injOn hinj]
        exact base.indep_num.2 _ himg
      · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.card_empty]
        exact Nat.zero_le s
  · intro W hW
    by_contra hgt
    push Not at hgt
    have hW_mem : W ∈ HeavyW := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard_prod : (Fintype.card (Ln × Fin s) : ℝ) = (t : ℝ) * (s : ℝ) := by
        rw [Fintype.card_prod, ht_ln, Fintype.card_fin]; push_cast; rfl
      have hd_cast : ((q : ℝ) + 1) = (d : ℝ) := by push_cast [d]; rfl
      rw [hcard_prod, hd_cast] at hgt
      exact le_of_lt hgt
    exact hnot_in (Finset.mem_biUnion.mpr ⟨W, hW_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩)

end

end DensityFolkman
