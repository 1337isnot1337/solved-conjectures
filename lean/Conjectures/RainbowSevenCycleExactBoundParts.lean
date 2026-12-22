import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleExactHelpers
import Conjectures.RainbowSevenCycleExactSetup
import Conjectures.RainbowSevenCycleExactRemoval
import Conjectures.RainbowSevenCycleExactBoundAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core-data sub-bounds for small-M and large-M crossing estimates (`EXACT.md` §5)
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-- Splitting `∑ e ∈ E(A), (p a + p a')` into unmatched edges (bounded by `4 C_unm ε n T`)
and matched pairs `M_EA`. -/
lemma split_EA_unmatched_and_matched {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hCunm : 1 ≤ C_unm) (Z : Fin n → Finset (Fin n))
    (hZ_sub : ∀ a ∈ D.A₀ \ D.R, Z a ⊆ (D.A₀ᶜ \ D.R).filter (G.Adj a)) :
    let EA := (inducedOn G (D.A₀ \ D.R)).edgeFinset
    let pairSum : Sym2 (Fin n) → ℝ :=
      Sym2.lift ⟨fun a a' => ((Z a).card : ℝ) + ((Z a').card : ℝ), fun _ _ => add_comm _ _⟩
    ∑ e ∈ EA, pairSum e ≤
      4 * C_unm * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) +
      ∑ q ∈ D.M.filter (fun q => q.1 ∈ EA), pairSum q.1 := by
  intro EA pairSum
  let E_unm := EA \ D.M.image Prod.fst
  let M_EA := D.M.filter (fun q => q.1 ∈ EA)
  have hEA_split : ∑ e ∈ EA, pairSum e =
      (∑ e ∈ E_unm, pairSum e) + (∑ q ∈ M_EA, pairSum q.1) := by
    have h1 : EA = E_unm ∪ (EA ∩ D.M.image Prod.fst) := by
      ext e; simp only [E_unm, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint E_unm (EA ∩ D.M.image Prod.fst) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have himg_eq : M_EA.image Prod.fst = EA ∩ D.M.image Prod.fst := by
      ext e; simp only [M_EA, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨q, ⟨hqM, hqEA⟩, rfl⟩; exact ⟨hqEA, q, hqM, rfl⟩
      · rintro ⟨heEA, q, hqM, rfl⟩; exact ⟨q, ⟨hqM, heEA⟩, rfl⟩
    have hinj : Set.InjOn Prod.fst (M_EA : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hf => D.hM_match.2.1 (Finset.filter_subset _ _ h1) (Finset.filter_subset _ _ h2) hf
    rw [h1, Finset.sum_union hdisj, ← himg_eq, Finset.sum_image hinj]
  have hcard_le : (E_unm.card : ℝ) ≤ C_unm * (n : ℝ) * s := by
    have hsub : E_unm ⊆ D.FA \ D.M.image Prod.fst :=
      Finset.sdiff_subset_sdiff D.hEA_sub_FA Subset.rfl
    have himg_sub : D.M.image Prod.fst ⊆ D.FA := fun e he => by
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩; exact (D.hM_match.1 q hq).1
    have himg_card : (D.M.image Prod.fst).card = D.M.card :=
      Finset.card_image_of_injOn fun q₁ h1 q₂ h2 hf => D.hM_match.2.1 h1 h2 hf
    have h1 : E_unm.card ≤ D.FA.card - D.M.card := by
      calc E_unm.card ≤ (D.FA \ D.M.image Prod.fst).card := Finset.card_le_card hsub
        _ = D.FA.card - (D.M.image Prod.fst).card := Finset.card_sdiff_of_subset himg_sub
        _ = D.FA.card - D.M.card := by rw [himg_card]
    have hMle : D.M.card ≤ D.FA.card := himg_card ▸ Finset.card_le_card himg_sub
    have h2 : (E_unm.card : ℝ) ≤ (D.FA.card : ℝ) - (D.M.card : ℝ) := by
      rw [← Nat.cast_sub hMle]; exact_mod_cast h1
    linarith [D.hFA_unm]
  have hpw : ∀ e ∈ E_unm, pairSum e ≤ 2 * (D.Δ + Real.sqrt n) := fun e he => by
    have heEA : e ∈ EA := (Finset.mem_sdiff.mp he).1
    induction e using Sym2.ind with | _ a a' =>
      have haA : a ∈ D.A₀ \ D.R := ((mem_inducedOn_edgeFinset G (D.A₀ \ D.R) a a').mp heEA).2.1
      have ha'A : a' ∈ D.A₀ \ D.R := ((mem_inducedOn_edgeFinset G (D.A₀ \ D.R) a a').mp heEA).2.2
      have hpa : ((Z a).card : ℝ) ≤ D.Δ + Real.sqrt n :=
        (Nat.cast_le.mpr (Finset.card_le_card (hZ_sub a haA))).trans (D.hcross_A a haA)
      have hpa' : ((Z a').card : ℝ) ≤ D.Δ + Real.sqrt n :=
        (Nat.cast_le.mpr (Finset.card_le_card (hZ_sub a' ha'A))).trans (D.hcross_A a' ha'A)
      simp only [pairSum, Sym2.lift_mk]; linarith
  have hunm : ∑ e ∈ E_unm, pairSum e ≤ 4 * C_unm * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) := by
    calc ∑ e ∈ E_unm, pairSum e
        ≤ ∑ _e ∈ E_unm, (2 * (D.Δ + Real.sqrt n)) := Finset.sum_le_sum hpw
      _ = (E_unm.card : ℝ) * (2 * (D.Δ + Real.sqrt n)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_unm * (n : ℝ) * s) * (2 * (D.Δ + Real.sqrt n)) :=
          mul_le_mul_of_nonneg_right hcard_le (by linarith [D.hΔ_nn, Real.sqrt_nonneg n])
      _ = 2 * C_unm * (n : ℝ) * (s * (D.Δ + Real.sqrt n)) := by ring
      _ ≤ 2 * C_unm * (n : ℝ) * (2 * ε * (remT G D.A₀ D.R : ℝ)) :=
          mul_le_mul_of_nonneg_left D.hcap_excl (by positivity)
      _ = 4 * C_unm * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) := by ring
  linarith

/-- `EXACT.md` §5 bounded-`M` good-pairs bound using 6 disjoint crossing edges `x i y i`. -/
lemma small_M_good_pairs_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hℓ7 : 7 ≤ ℓ) (Z : Fin n → Finset (Fin n))
    (hZ_sub : ∀ a ∈ D.A₀ \ D.R, Z a ⊆ (D.A₀ᶜ \ D.R).filter (G.Adj a))
    {x y : Fin 6 → Fin n}
    (hxy : ∀ i, x i ∈ D.A₀ \ D.R ∧ y i ∈ D.A₀ᶜ \ D.R ∧ G.Adj (x i) (y i))
    (hyin : Function.Injective y)
    {Δn : ℕ}
    (hdenseA : ∀ z ∈ D.A₀ \ D.R, (D.A₀ \ D.R).card ≤ ((D.A₀ \ D.R).filter (G.Adj z)).card + Δn + 1)
    (hdenseB : ∀ z ∈ D.A₀ᶜ \ D.R, (D.A₀ᶜ \ D.R).card ≤ ((D.A₀ᶜ \ D.R).filter (G.Adj z)).card + Δn + 1)
    (hsizeA : 2 * Δn + ℓ + 10 < (D.A₀ \ D.R).card)
    (hsizeB : 2 * Δn + ℓ + 10 < (D.A₀ᶜ \ D.R).card)
    {M_good : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hMg_sub : M_good ⊆ D.M.filter (fun q => q.1 ∈ (inducedOn G (D.A₀ \ D.R)).edgeFinset))
    (hMg_ok : ∀ q ∈ M_good,
      (¬ ∃ a ∈ (D.A₀ \ D.R).filter (fun a => ∃ i : Fin 6, a = x i ∨ ¬ G.Adj a (x i)), a ∈ q.1) ∧
      (¬ ∃ v ∈ ((D.A₀ᶜ \ D.R).filter (fun b => ∃ i : Fin 6, b = y i ∨ ¬ G.Adj b (y i))) ∪ D.R, v ∈ q.2)) :
    ∑ q ∈ M_good,
      Sym2.lift ⟨fun a a' => ((Z a).card : ℝ) + ((Z a').card : ℝ), fun _ _ => add_comm _ _⟩ q.1 ≤
      ((D.A₀ᶜ \ D.R).card : ℝ) * ((missingOn G (D.A₀ᶜ \ D.R)).edgeFinset.card : ℝ) +
      (D.Δ + Real.sqrt n) * (remX G D.A₀ D.R : ℝ) := by
  let A := D.A₀ \ D.R
  let B := D.A₀ᶜ \ D.R
  let EA := (inducedOn G A).edgeFinset
  let ExclA := A.filter (fun a => ∃ i : Fin 6, a = x i ∨ ¬ G.Adj a (x i))
  let ExclB := B.filter (fun b => ∃ i : Fin 6, b = y i ∨ ¬ G.Adj b (y i))
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  let pairSum : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => ((Z a).card : ℝ) + ((Z a').card : ℝ), fun _ _ => add_comm _ _⟩
  let halfH : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun b b' => ((missingDeg G B b : ℝ) + (missingDeg G B b' : ℝ)) / 2, fun _ _ => by ring⟩
  let ovl : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ), fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩
  have hgood_pw : ∀ q ∈ M_good, q.2 ∈ (inducedOn G B).edgeFinset ∧
      pairSum q.1 ≤ halfH q.2 + ovl q.1 := by
    intro q hq
    have hqM_EA := hMg_sub hq
    have hqM : q ∈ D.M := (Finset.mem_filter.mp hqM_EA).1
    have hqEA : q.1 ∈ EA := (Finset.mem_filter.mp hqM_EA).2
    have hqNA := (hMg_ok q hq).1
    have hqNB := (hMg_ok q hq).2
    have hqFB : q.2 ∈ D.FB := (D.hM_match.1 q hqM).2.1
    have hqInc : ¬ Compatible G ℓ q.1 q.2 := (D.hM_match.1 q hqM).2.2
    have hq2_EB : q.2 ∈ (inducedOn G B).edgeFinset := by
      rcases D.hFB_end q.2 hqFB with ⟨b, hbB, u, _, heq, huB | huR⟩
      · rw [heq, mem_inducedOn_edgeFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.mp (D.hFB_sub_G (heq ▸ hqFB)), hbB, huB⟩
      · exfalso; exact hqNB ⟨u, Finset.mem_union_right _ (Finset.mem_inter.mp huR).1,
          heq ▸ Sym2.mem_mk_right b u⟩
    refine ⟨hq2_EB, ?_⟩
    rcases q with ⟨e₁, e₂⟩
    dsimp only at hqEA hq2_EB hqNA hqNB hqInc ⊢
    induction e₁ using Sym2.ind with | _ a a' =>
    induction e₂ using Sym2.ind with | _ b b' =>
      have haa' : G.Adj a a' := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).1
      have haA : a ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.1
      have ha'A : a' ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.2
      have hbb' : G.Adj b b' := ((mem_inducedOn_edgeFinset G B b b').mp hq2_EB).1
      have hbB : b ∈ B := ((mem_inducedOn_edgeFinset G B b b').mp hq2_EB).2.1
      have hb'B : b' ∈ B := ((mem_inducedOn_edgeFinset G B b b').mp hq2_EB).2.2
      have ha_ok : ∀ i : Fin 6, a ≠ x i ∧ G.Adj a (x i) := fun i => by
        by_contra h; push Not at h
        refine hqNA ⟨a, Finset.mem_filter.mpr ⟨haA, i, ?_⟩, Sym2.mem_mk_left a a'⟩
        by_cases h1 : a = x i; exact Or.inl h1; exact Or.inr (h h1)
      have ha'_ok : ∀ i : Fin 6, a' ≠ x i ∧ G.Adj a' (x i) := fun i => by
        by_contra h; push Not at h
        refine hqNA ⟨a', Finset.mem_filter.mpr ⟨ha'A, i, ?_⟩, Sym2.mem_mk_right a a'⟩
        by_cases h1 : a' = x i; exact Or.inl h1; exact Or.inr (h h1)
      have hb_ok : ∀ i : Fin 6, b ≠ y i ∧ G.Adj b (y i) := fun i => by
        by_contra h; push Not at h
        refine hqNB ⟨b, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, i, ?_⟩), Sym2.mem_mk_left b b'⟩
        by_cases h1 : b = y i; exact Or.inl h1; exact Or.inr (h h1)
      have hb'_ok : ∀ i : Fin 6, b' ≠ y i ∧ G.Adj b' (y i) := fun i => by
        by_contra h; push Not at h
        refine hqNB ⟨b', Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb'B, i, ?_⟩), Sym2.mem_mk_right b b'⟩
        by_cases h1 : b' = y i; exact Or.inl h1; exact Or.inr (h h1)
      have htest : ∀ (u u' w w' z : Fin n),
          u ∈ A → u' ∈ A → G.Adj u u' → w ∈ B → w' ∈ B → G.Adj w w' →
          (∀ i, u ≠ x i ∧ G.Adj u (x i)) → (∀ i, u' ≠ x i ∧ G.Adj u' (x i)) →
          (∀ i, w ≠ y i ∧ G.Adj w (y i)) → (∀ i, w' ≠ y i ∧ G.Adj w' (y i)) →
          ¬ Compatible G ℓ s(u, u') s(w, w') → z ∈ Z u →
          z ∈ (B.erase w).filter (fun t => ¬ G.Adj w t) := by
        intro u u' w w' z huA hu'A huu' hwB hw'B hww' huok hu'ok hwok hw'ok hinc' hz
        have hzF := Finset.mem_filter.mp (hZ_sub u huA hz)
        have hex_i : ∃ i : Fin 6, y i ≠ z := by
          by_contra hall; push Not at hall
          exact absurd (hyin ((hall 0).trans (hall 1).symm)) (by decide)
        obtain ⟨i, hyiz⟩ := hex_i
        have hnuw : ¬ G.Adj u w :=
          cycle_test_endpoint G A B Δn ℓ hℓ7 hAB hdenseB hsizeB
            huA hu'A hwB hw'B (hxy i).1 (huok i).1.symm (hu'ok i).1.symm
            (hxy i).2.1 (hwok i).1.symm (hw'ok i).1.symm
            huu' hww' (hu'ok i).2 (hxy i).2.2 hinc'
        have hnuw' : ¬ G.Adj u w' :=
          cycle_test_endpoint G A B Δn ℓ hℓ7 hAB hdenseB hsizeB
            huA hu'A hw'B hwB (hxy i).1 (huok i).1.symm (hu'ok i).1.symm
            (hxy i).2.1 (hw'ok i).1.symm (hwok i).1.symm
            huu' hww'.symm (hu'ok i).2 (hxy i).2.2 (by rwa [Sym2.eq_swap (a := w') (b := w)])
        have hzw : z ≠ w := fun h => hnuw (h ▸ hzF.2)
        have hzw' : z ≠ w' := fun h => hnuw' (h ▸ hzF.2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzw, hzF.1⟩, fun hwz => ?_⟩
        exact cycle_test_crossing G A B Δn ℓ hℓ7 hAB hdenseA hsizeA
          huA hu'A hwB hw'B hzF.1 hzw hzw' (hxy i).1 (huok i).1.symm (hu'ok i).1.symm
          (hxy i).2.1 (hwok i).1.symm (hw'ok i).1.symm hyiz
          huu' hww' hzF.2 hwz (hu'ok i).2 (hxy i).2.2 (hw'ok i).2 hinc'
      have hsub_b : Z a ∪ Z a' ⊆ (B.erase b).filter (fun t => ¬ G.Adj b t) :=
        Finset.union_subset
          (fun z hz => htest a a' b b' z haA ha'A haa' hbB hb'B hbb' ha_ok ha'_ok hb_ok hb'_ok hqInc hz)
          (fun z hz => htest a' a b b' z ha'A haA haa'.symm hbB hb'B hbb' ha'_ok ha_ok hb_ok hb'_ok
            (by rwa [Sym2.eq_swap (a := a') (b := a)]) hz)
      have hsub_b' : Z a ∪ Z a' ⊆ (B.erase b').filter (fun t => ¬ G.Adj b' t) :=
        Finset.union_subset
          (fun z hz => htest a a' b' b z haA ha'A haa' hb'B hbB hbb'.symm ha_ok ha'_ok hb'_ok hb_ok
            (by rwa [Sym2.eq_swap (a := b') (b := b)]) hz)
          (fun z hz => htest a' a b' b z ha'A haA haa'.symm hb'B hbB hbb'.symm ha'_ok ha_ok hb'_ok hb_ok
            (by rwa [Sym2.eq_swap (a := a') (b := a), Sym2.eq_swap (a := b') (b := b)]) hz)
      have hu_add : (Z a ∪ Z a').card + (Z a ∩ Z a').card = (Z a).card + (Z a').card :=
        Finset.card_union_add_card_inter (Z a) (Z a')
      simp only [pairSum, halfH, ovl, Sym2.lift_mk]
      have h1 : ((Z a ∪ Z a').card : ℝ) ≤ (missingDeg G B b : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_b)
      have h2 : ((Z a ∪ Z a').card : ℝ) ≤ (missingDeg G B b' : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_b')
      have h3 : ((Z a ∪ Z a').card : ℝ) + ((Z a ∩ Z a').card : ℝ) =
          ((Z a).card : ℝ) + ((Z a').card : ℝ) := by exact_mod_cast hu_add
      linarith
  have h1 : ∑ q ∈ M_good, pairSum q.1 ≤ (∑ q ∈ M_good, halfH q.2) + (∑ q ∈ M_good, ovl q.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq => (hgood_pw q hq).2
  have hH_sum : ∑ q ∈ M_good, halfH q.2 ≤
      (B.card : ℝ) * ((missingOn G B).edgeFinset.card : ℝ) := by
    have hinj : Set.InjOn Prod.snd (M_good : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
        (Finset.filter_subset _ _ (hMg_sub h1)) (Finset.filter_subset _ _ (hMg_sub h2)) hs
    have himg_sub : M_good.image Prod.snd ⊆ (inducedOn G B).edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩; exact (hgood_pw q hq).1
    rw [← Finset.sum_image hinj]
    calc ∑ e ∈ M_good.image Prod.snd, halfH e
        ≤ ∑ e ∈ (inducedOn G B).edgeFinset, halfH e :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => by
            induction e using Sym2.ind with | _ b b' =>
              simp only [halfH, Sym2.lift_mk]
              exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ e ∈ (inducedOn G B).edgeFinset,
            Sym2.lift ⟨fun b b' => (missingDeg G B b : ℝ) + (missingDeg G B b' : ℝ),
              fun _ _ => add_comm _ _⟩ e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          induction e using Sym2.ind with | _ b b' => simp only [halfH, Sym2.lift_mk]; ring
      _ = (1 / 2 : ℝ) * ∑ v : Fin n, (missingDeg G B v : ℝ) * ((inducedOn G B).degree v : ℝ) := by
          rw [sum_edgeFinset_add_real (inducedOn G B) (fun b => (missingDeg G B b : ℝ))]
      _ ≤ (1 / 2 : ℝ) * ∑ b ∈ B, (missingDeg G B b : ℝ) * (B.card : ℝ) := by
          have hrew : ∑ v : Fin n, (missingDeg G B v : ℝ) * ((inducedOn G B).degree v : ℝ) =
              ∑ b ∈ B, (missingDeg G B b : ℝ) * ((B.filter (G.Adj b)).card : ℝ) := by
            have hpw : ∀ v : Fin n, (missingDeg G B v : ℝ) * ((inducedOn G B).degree v : ℝ) =
                if v ∈ B then (missingDeg G B v : ℝ) * ((B.filter (G.Adj v)).card : ℝ) else 0 := fun v => by
              rw [inducedOn_degree]; by_cases hv : v ∈ B <;> simp [hv]
            simp_rw [hpw, ← Finset.sum_filter]; congr 1; ext v; simp
          rw [hrew]
          have hle : ∑ b ∈ B, (missingDeg G B b : ℝ) * ((B.filter (G.Adj b)).card : ℝ) ≤
              ∑ b ∈ B, (missingDeg G B b : ℝ) * (B.card : ℝ) :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
                (Nat.cast_nonneg (missingDeg G B b))
          linarith only [hle]
      _ = (B.card : ℝ) * ((missingOn G B).edgeFinset.card : ℝ) := by
          rw [← Finset.sum_mul]
          have hsm : (∑ b ∈ B, (missingDeg G B b : ℝ)) = 2 * ((missingOn G B).edgeFinset.card : ℝ) := by
            exact_mod_cast sum_missingDeg G B
          rw [hsm]; ring
  have hovl_sum : ∑ q ∈ M_good, ovl q.1 ≤ (D.Δ + Real.sqrt n) * (remX G D.A₀ D.R : ℝ) := by
    have hinj : Set.InjOn Prod.fst (M_good : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hf => D.hM_match.2.1
        (Finset.filter_subset _ _ (hMg_sub h1)) (Finset.filter_subset _ _ (hMg_sub h2)) hf
    have himg_sub : M_good.image Prod.fst ⊆ EA := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.mp (hMg_sub hq)).2
    rw [← Finset.sum_image hinj]
    calc ∑ e ∈ M_good.image Prod.fst, ovl e
        ≤ ∑ e ∈ EA, ovl e :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => by
            induction e using Sym2.ind with | _ a a' => simp only [ovl, Sym2.lift_mk]; exact Nat.cast_nonneg _
      _ ≤ (D.Δ + Real.sqrt n) * (remX G D.A₀ D.R : ℝ) := sum_overlap_Z_le G hAB Z hZ_sub D.hcross_B
  linarith


/-- `EXACT.md` §5 large-`M` bound for `M_P0` (larger summands touching `P₀ ∩ B₀`). -/
lemma large_M_bad_P0_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm M_r : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (Z : Fin n → Finset (Fin n))
    (hM_pos : 0 < M_r) (hM_le : M_r ≤ D.Δ + Real.sqrt n)
    (hp_le_M : ∀ a ∈ D.A₀ \ D.R, ((Z a).card : ℝ) ≤ M_r)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ))
    (hCds_le : C_d * s ≤ ε * Real.sqrt n) (hsqn_le_εn : Real.sqrt n ≤ ε * (n : ℝ))
    (hB_hi : ((D.A₀ᶜ \ D.R).card : ℝ) ≤ (n : ℝ) / 2 + C_d * s)
    (hTn : (n : ℝ) ≤ (remT G D.A₀ D.R : ℝ))
    (hε_le : ε ≤ 1 / 1000)
    {M_P0 : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hsub : M_P0 ⊆ D.M.filter (fun q => q.1 ∈ (inducedOn G (D.A₀ \ D.R)).edgeFinset))
    (htouch : ∀ q ∈ M_P0, ∃ u ∈ D.P₀ ∩ D.A₀ᶜ, u ∈ q.2) :
    ∑ q ∈ M_P0,
      Sym2.lift ⟨fun a a' => max ((Z a).card : ℝ) ((Z a').card : ℝ), fun _ _ => max_comm _ _⟩ q.1 ≤
      (n : ℝ) / 2 * (((D.P₀ ∩ D.A₀ᶜ).card : ℝ) * D.Δ) + 7 * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) := by
  let A := D.A₀ \ D.R
  let B := D.A₀ᶜ \ D.R
  let P0B := D.P₀ ∩ D.A₀ᶜ
  let T_r : ℝ := (remT G D.A₀ D.R : ℝ)
  let fmax : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => max ((Z a).card : ℝ) ((Z a').card : ℝ), fun _ _ => max_comm _ _⟩
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinj : Set.InjOn Prod.snd (M_P0 : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
    fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
      (Finset.filter_subset _ _ (hsub h1)) (Finset.filter_subset _ _ (hsub h2)) hs
  have hcard_P0 : M_P0.card ≤ P0B.card * B.card := by
    rw [← Finset.card_image_of_injOn hinj]
    have himg : M_P0.image Prod.snd ⊆ D.FB.filter (fun e => ∃ u ∈ P0B, u ∈ e) := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(D.hM_match.1 q (Finset.filter_subset _ _ (hsub hq))).2.1, htouch q hq⟩
    refine (Finset.card_le_card himg).trans (card_edges_touching_set_within D.FB P0B B ?_)
    intro e heFB v hvP0 hve
    have hvR : v ∈ D.R := by
      have := (Finset.mem_inter.mp hvP0).1
      rw [D.hP₀_eq] at this
      exact (Finset.mem_sdiff.mp (D.hP_eq ▸ (Finset.mem_filter.mp this).1)).1
    rcases D.hFB_end e heFB with ⟨b, hbB, u, _, rfl, huB | _⟩
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact absurd hvR (Finset.mem_sdiff.mp hbB).2
      · exact absurd hvR (Finset.mem_sdiff.mp huB).2
    · rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact absurd hvR (Finset.mem_sdiff.mp hbB).2
      · exact ⟨b, hbB, Sym2.eq_swap⟩
  have hpw : ∀ q ∈ M_P0, fmax q.1 ≤ M_r := fun q hq => by
    have hqEA := (Finset.mem_filter.mp (hsub hq)).2
    rcases q with ⟨e₁, e₂⟩; dsimp only at hqEA ⊢
    induction e₁ using Sym2.ind with | _ a a' =>
      simp only [fmax, Sym2.lift_mk]
      exact max_le (hp_le_M a ((mem_inducedOn_edgeFinset G (D.A₀ \ D.R) a a').mp hqEA).2.1)
        (hp_le_M a' ((mem_inducedOn_edgeFinset G (D.A₀ \ D.R) a a').mp hqEA).2.2)
  have hsum1 : ∑ q ∈ M_P0, fmax q.1 ≤ (B.card : ℝ) * (P0B.card : ℝ) * (D.Δ + Real.sqrt n) := by
    have hcr : (M_P0.card : ℝ) ≤ (P0B.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hcard_P0
    calc ∑ q ∈ M_P0, fmax q.1
        ≤ (M_P0.card : ℝ) * M_r := by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpw
      _ ≤ ((P0B.card : ℝ) * (B.card : ℝ)) * (D.Δ + Real.sqrt n) :=
          mul_le_mul hcr hM_le (le_of_lt hM_pos) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (B.card : ℝ) * (P0B.card : ℝ) * (D.Δ + Real.sqrt n) := by ring
  have hP0B_le_P0 : (P0B.card : ℝ) ≤ (D.P₀.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hP0_le_R : (D.P₀.card : ℝ) ≤ (D.R.card : ℝ) := by
    have hsubR : D.P₀ ⊆ D.R := by
      rw [D.hP₀_eq]; exact (Finset.filter_subset _ _).trans (D.hP_eq ▸ Finset.sdiff_subset)
    exact Nat.cast_le.mpr (Finset.card_le_card hsubR)
  have h1 : (P0B.card : ℝ) * Real.sqrt n ≤ ε * (n : ℝ) := by
    have hRsq : (D.R.card : ℝ) * Real.sqrt n ≤ ε * (n : ℝ) := by
      calc (D.R.card : ℝ) * Real.sqrt n ≤ ε * Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_right D.hr_le (le_of_lt hsqn_pos)
        _ = ε * (Real.sqrt n ^ 2) := by ring
        _ = ε * (n : ℝ) := by rw [hsqn_sq]
    have hle := mul_le_mul_of_nonneg_right (hP0B_le_P0.trans hP0_le_R) (le_of_lt hsqn_pos)
    linarith only [hle, hRsq]
  have hε_nn : 0 ≤ ε := by
    have : (0 : ℝ) ≤ (P0B.card : ℝ) * Real.sqrt n := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hsqn_pos)
    nlinarith only [this, h1, hn_pos]
  have hCds_n : C_d * s ≤ ε * (n : ℝ) := by
    have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_le_εn, hε_le, hn_pos]
    have hε_mul : ε * Real.sqrt n ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hsqn_le_n hε_nn
    linarith only [hCds_le, hε_mul]
  have h2 : C_d * s * ((P0B.card : ℝ) * D.Δ) ≤ 5 * ε * (n : ℝ) * T_r := by
    have hle1 : (P0B.card : ℝ) * D.Δ ≤ 5 * T_r := by
      have hm := mul_le_mul_of_nonneg_right hP0B_le_P0 D.hΔ_nn
      linarith only [hm, D.hP₀_Delta]
    have hm := mul_le_mul hCds_n hle1 (mul_nonneg (Nat.cast_nonneg _) D.hΔ_nn)
      (mul_nonneg hε_nn (le_of_lt hn_pos))
    linarith only [hm]
  have h3 : C_d * s * ((P0B.card : ℝ) * Real.sqrt n) ≤ ε * (n : ℝ) * T_r := by
    have hCds_le_T : C_d * s ≤ T_r := by
      have hεn_le_n : ε * (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hε_le, hn_pos]
      linarith only [hCds_n, hεn_le_n, hTn]
    have hm := mul_le_mul hCds_le_T h1 (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hsqn_pos))
      (by linarith only [hTn, hn_pos])
    linarith only [hm]
  have h4 : (n : ℝ) / 2 * ((P0B.card : ℝ) * Real.sqrt n) ≤ (1 / 2 : ℝ) * ε * (n : ℝ) * T_r := by
    have h1' : (P0B.card : ℝ) * Real.sqrt n ≤ ε * T_r := by
      have := mul_le_mul_of_nonneg_left hTn hε_nn
      linarith only [h1, this]
    have hm := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
    linarith only [hm]
  have h5 : (B.card : ℝ) * (P0B.card : ℝ) * (D.Δ + Real.sqrt n) ≤
      ((n : ℝ) / 2 + C_d * s) * (P0B.card : ℝ) * (D.Δ + Real.sqrt n) := by
    have hnn : 0 ≤ (P0B.card : ℝ) * (D.Δ + Real.sqrt n) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg D.hΔ_nn (le_of_lt hsqn_pos))
    have hm := mul_le_mul_of_nonneg_right hB_hi hnn
    linarith only [hm]
  have hεnT_nn : 0 ≤ ε * (n : ℝ) * T_r := mul_nonneg (mul_nonneg hε_nn (le_of_lt hn_pos)) (by linarith only [hTn, hn_pos])
  linarith only [hsum1, h5, h2, h3, h4, hεnT_nn]

/-- `EXACT.md` §5 large-`M` bound for `M_W` (larger summands touching `W`). -/
lemma large_M_bad_W_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm M_r Θ : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (Z : Fin n → Finset (Fin n)) (W Y : Finset (Fin n)) (x : Fin n)
    (hΘ_pos : 0 < Θ) (hM_ge_Θ : Θ ≤ M_r)
    (hp_le_M : ∀ a ∈ D.A₀ \ D.R, ((Z a).card : ℝ) ≤ M_r)
    (hhY_ge : ∀ b ∈ W, M_r - 3 ≤ (((Y.erase b).filter (fun y => ¬ G.Adj b y)).card : ℝ))
    (hW_card : (W.card : ℝ) ≤ 4 * (remT G D.A₀ D.R : ℝ) / M_r)
    {M_W : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hsub : M_W ⊆ D.M.filter (fun q => q.1 ∈ (inducedOn G (D.A₀ \ D.R)).edgeFinset))
    (htouch : ∀ q ∈ M_W, ∃ b ∈ W, b ∈ q.2) :
    ∑ q ∈ M_W,
      Sym2.lift ⟨fun a a' => max ((Z a).card : ℝ) ((Z a').card : ℝ), fun _ _ => max_comm _ _⟩ q.1 ≤
      (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, (((Y.erase b).filter (fun y => ¬ G.Adj b y)).card : ℝ)) +
      (12 / Θ) * (n : ℝ) * (remT G D.A₀ D.R : ℝ) := by
  let T_r : ℝ := (remT G D.A₀ D.R : ℝ)
  let hY_cnt : Fin n → ℕ := fun b => ((Y.erase b).filter (fun y => ¬ G.Adj b y)).card
  let fmax : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => max ((Z a).card : ℝ) ((Z a').card : ℝ), fun _ _ => max_comm _ _⟩
  let pickW : Sym2 (Fin n) × Sym2 (Fin n) → Fin n := fun q =>
    if h : ∃ b ∈ W, b ∈ q.2 then Classical.choose h else x
  have hpick_mem : ∀ q ∈ M_W, pickW q ∈ W ∧ pickW q ∈ q.2 := fun q hq => by
    have hex := htouch q hq
    dsimp only [pickW]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hfib : ∀ b ∈ W, (M_W.filter (fun q => pickW q = b)).card ≤ D.A₀ᶜ.card := by
    intro b _
    let Fb := M_W.filter (fun q => pickW q = b)
    have hinj : Set.InjOn Prod.snd (Fb : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
        (Finset.filter_subset _ _ (hsub (Finset.filter_subset _ _ h1)))
        (Finset.filter_subset _ _ (hsub (Finset.filter_subset _ _ h2))) hs
    rw [← Finset.card_image_of_injOn hinj]
    have himg : Fb.image Prod.snd ⊆ D.A₀ᶜ.image (fun u => s(b, u)) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      have hqW : q ∈ M_W := (Finset.mem_filter.mp hq).1
      have hqp : pickW q = b := (Finset.mem_filter.mp hq).2
      have hb_in : b ∈ q.2 := hqp ▸ (hpick_mem q hqW).2
      have hqFB : q.2 ∈ D.FB := (D.hM_match.1 q (Finset.filter_subset _ _ (hsub hqW))).2.1
      rcases D.hFB_end q.2 hqFB with ⟨b1, hb1B, u, huB0, heq, _⟩
      rw [heq] at hb_in ⊢; rw [Sym2.mem_iff] at hb_in
      rcases hb_in with rfl | rfl
      · exact Finset.mem_image.mpr ⟨u, huB0, rfl⟩
      · exact Finset.mem_image.mpr ⟨b1, (Finset.mem_sdiff.mp hb1B).1, Sym2.eq_swap⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hpw : ∀ q ∈ M_W, fmax q.1 ≤ (hY_cnt (pickW q) : ℝ) + 3 := fun q hq => by
    have hqEA := (Finset.mem_filter.mp (hsub hq)).2
    have hleM : fmax q.1 ≤ M_r := by
      rcases q with ⟨e₁, e₂⟩; dsimp only at hqEA ⊢
      induction e₁ using Sym2.ind with | _ a a' =>
        simp only [fmax, Sym2.lift_mk]
        exact max_le (hp_le_M a ((mem_inducedOn_edgeFinset G (D.A₀ \ D.R) a a').mp hqEA).2.1)
          (hp_le_M a' ((mem_inducedOn_edgeFinset G (D.A₀ \ D.R) a a').mp hqEA).2.2)
    linarith [hhY_ge (pickW q) (hpick_mem q hq).1]
  have hsum_grp : ∑ q ∈ M_W, ((hY_cnt (pickW q) : ℝ) + 3) ≤
      (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, ((hY_cnt b : ℝ) + 3)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pickW) (fun q hq => (hpick_mem q hq).1), Finset.mul_sum]
    refine Finset.sum_le_sum fun b hbW => ?_
    rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2],
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib b hbW))
      (add_nonneg (Nat.cast_nonneg _) (by norm_num))
  have h3W : (D.A₀ᶜ.card : ℝ) * (3 * (W.card : ℝ)) ≤ (12 / Θ) * (n : ℝ) * T_r := by
    have hB0_le_n : (D.A₀ᶜ.card : ℝ) ≤ (n : ℝ) := by
      have : D.A₀ᶜ.card ≤ n := (Finset.card_le_univ D.A₀ᶜ).trans_eq (Fintype.card_fin n)
      exact_mod_cast this
    have hinv : 1 / M_r ≤ 1 / Θ := one_div_le_one_div_of_le hΘ_pos hM_ge_Θ
    have h1 : 3 * (W.card : ℝ) ≤ 12 * T_r * (1 / Θ) := by
      have : 4 * T_r / M_r = 4 * T_r * (1 / M_r) := by ring
      have : 4 * T_r * (1 / M_r) ≤ 4 * T_r * (1 / Θ) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      linarith
    calc (D.A₀ᶜ.card : ℝ) * (3 * (W.card : ℝ))
        ≤ (n : ℝ) * (12 * T_r * (1 / Θ)) :=
          mul_le_mul hB0_le_n h1 (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = (12 / Θ) * (n : ℝ) * T_r := by ring
  have hdist : ∑ b ∈ W, ((hY_cnt b : ℝ) + 3) = (∑ b ∈ W, (hY_cnt b : ℝ)) + 3 * (W.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ q ∈ M_W, fmax q.1
      ≤ ∑ q ∈ M_W, ((hY_cnt (pickW q) : ℝ) + 3) := Finset.sum_le_sum hpw
    _ ≤ (D.A₀ᶜ.card : ℝ) * ((∑ b ∈ W, (hY_cnt b : ℝ)) + 3 * (W.card : ℝ)) := by rw [← hdist]; exact hsum_grp
    _ = (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, (hY_cnt b : ℝ)) + (D.A₀ᶜ.card : ℝ) * (3 * (W.card : ℝ)) := by ring
    _ ≤ (D.A₀ᶜ.card : ℝ) * (∑ b ∈ W, (hY_cnt b : ℝ)) + (12 / Θ) * (n : ℝ) * T_r := by linarith

/-- `EXACT.md` §5 large-`M` bound for `M_R` (mates `s(b, u)` with `b ∈ B`, `u ∈ (R ∩ B₀) \ P₀`). -/
lemma large_M_MR_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hℓ7 : 7 ≤ ℓ) (Z : Fin n → Finset (Fin n)) (x : Fin n)
    (hZ_sub : ∀ a ∈ D.A₀ \ D.R, Z a ⊆ (D.A₀ᶜ \ D.R).filter (G.Adj a))
    (hR_le : (D.R.card : ℝ) ≤ ε * (n : ℝ))
    {Δn : ℕ}
    (hdenseA : ∀ z ∈ D.A₀ \ D.R, (D.A₀ \ D.R).card ≤ ((D.A₀ \ D.R).filter (G.Adj z)).card + Δn + 1)
    (hsizeA : 2 * Δn + ℓ + 10 < (D.A₀ \ D.R).card)
    {M_R : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hsub : M_R ⊆ D.M.filter (fun q => q.1 ∈ (inducedOn G (D.A₀ \ D.R)).edgeFinset))
    (htouchR : ∀ q ∈ M_R, ∃ u ∈ D.R, u ∈ q.2)
    (hnoP0 : ∀ q ∈ M_R, ¬ ∃ u ∈ D.P₀ ∩ D.A₀ᶜ, u ∈ q.2) :
    ∑ q ∈ M_R,
      Sym2.lift ⟨fun a a' => ((Z a).card : ℝ) + ((Z a').card : ℝ), fun _ _ => add_comm _ _⟩ q.1 ≤
      2 * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) +
      ∑ q ∈ M_R, Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ), fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ q.1 := by
  let A := D.A₀ \ D.R
  let B := D.A₀ᶜ \ D.R
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  let pairSum : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => ((Z a).card : ℝ) + ((Z a').card : ℝ), fun _ _ => add_comm _ _⟩
  let ovl : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ), fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩
  have hMR_end : ∀ q ∈ M_R, ∃ b ∈ B, ∃ u ∈ D.R ∩ D.A₀ᶜ, q.2 = s(b, u) ∧
      3 ≤ (A.filter (G.Adj u)).card := by
    intro q hq
    have hqFB : q.2 ∈ D.FB := (D.hM_match.1 q (Finset.filter_subset _ _ (hsub hq))).2.1
    rcases D.hFB_end q.2 hqFB with ⟨b, hbB, u, huB0, heq, huB | huR⟩
    · exfalso
      rcases htouchR q hq with ⟨w, hwR, hwq⟩
      rw [heq, Sym2.mem_iff] at hwq
      rcases hwq with rfl | rfl
      · exact (Finset.mem_sdiff.mp hbB).2 hwR
      · exact (Finset.mem_sdiff.mp huB).2 hwR
    · refine ⟨b, hbB, u, huR, heq, ?_⟩
      by_cases huL : u ∈ D.L
      · have := D.hL_degA u huL; dsimp only [A]; omega
      · have huP : u ∈ D.P := D.hP_eq ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp huR).1, huL⟩
        have huNP0 : u ∉ D.P₀ := fun h => hnoP0 q hq ⟨u, Finset.mem_inter.mpr ⟨h, huB0⟩,
          heq ▸ Sym2.mem_mk_right b u⟩
        rw [D.hP₀_eq] at huNP0
        have hnotle : ¬ ((if u ∈ D.A₀ then (B.filter (G.Adj u)).card else (A.filter (G.Adj u)).card) ≤ 2) :=
          fun h => huNP0 (Finset.mem_filter.mpr ⟨huP, h⟩)
        have huNA0 : u ∉ D.A₀ := Finset.mem_compl.mp huB0
        simp only [huNA0, ↓reduceIte] at hnotle; omega
  let pickB : Sym2 (Fin n) × Sym2 (Fin n) → Fin n := fun q =>
    if h : ∃ b ∈ B, ∃ u ∈ D.R ∩ D.A₀ᶜ, q.2 = s(b, u) ∧ 3 ≤ (A.filter (G.Adj u)).card
    then Classical.choose h else x
  have hpw : ∀ q ∈ M_R, pairSum q.1 ≤ (missingDeg G B (pickB q) : ℝ) + ovl q.1 := by
    intro q hq
    have hex := hMR_end q hq
    have hpb_eq : pickB q = Classical.choose hex := by dsimp only [pickB]; simp only [hex, ↓reduceDIte]
    rw [hpb_eq]
    set b := Classical.choose hex
    rcases Classical.choose_spec hex with ⟨hbB, u, huR, hq2eq, hu_deg⟩
    have hqEA := (Finset.mem_filter.mp (hsub hq)).2
    have hqM := (Finset.mem_filter.mp (hsub hq)).1
    have hqInc : ¬ Compatible G ℓ q.1 q.2 := (D.hM_match.1 q hqM).2.2
    have hbu_adj : G.Adj b u :=
      SimpleGraph.mem_edgeFinset.mp (D.hFB_sub_G (hq2eq ▸ (D.hM_match.1 q hqM).2.1))
    have huNA : u ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp huR).1
    have huNB : u ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp huR).1
    rw [hq2eq] at hqInc
    revert hqEA hqInc
    induction q.1 using Sym2.ind with | _ a a' =>
      intro hqEA hqInc
      have haa' : G.Adj a a' := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).1
      have haA : a ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.1
      have ha'A : a' ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.2
      have hsub_m : Z a ∪ Z a' ⊆ (B.erase b).filter (fun t => ¬ G.Adj b t) := by
        refine Finset.union_subset ?_ ?_
        · intro z hz
          have hzF := Finset.mem_filter.mp (hZ_sub a haA hz)
          have hact := cycle_test_active G A B Δn ℓ hℓ7 hAB hdenseA hsizeA
            haA ha'A hbB huNA hzF.1 (fun h => huNB (h ▸ hzF.1)) haa' hbu_adj hzF.2 hu_deg hqInc
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hact.1, hzF.1⟩, hact.2⟩
        · intro z hz
          have hzF := Finset.mem_filter.mp (hZ_sub a' ha'A hz)
          have hact := cycle_test_active G A B Δn ℓ hℓ7 hAB hdenseA hsizeA
            ha'A haA hbB huNA hzF.1 (fun h => huNB (h ▸ hzF.1)) haa'.symm hbu_adj hzF.2 hu_deg
            (by rwa [Sym2.eq_swap (a := a') (b := a)])
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hact.1, hzF.1⟩, hact.2⟩
      have hu_add : (Z a ∪ Z a').card + (Z a ∩ Z a').card = (Z a).card + (Z a').card :=
        Finset.card_union_add_card_inter (Z a) (Z a')
      simp only [pairSum, ovl, Sym2.lift_mk]
      have h1 : ((Z a ∪ Z a').card : ℝ) ≤ (missingDeg G B b : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_m)
      have h2 : ((Z a ∪ Z a').card : ℝ) + ((Z a ∩ Z a').card : ℝ) =
          ((Z a).card : ℝ) + ((Z a').card : ℝ) := by exact_mod_cast hu_add
      linarith
  have hfib : ∀ b ∈ B, (M_R.filter (fun q => pickB q = b)).card ≤ D.R.card := by
    intro b _
    let Fb := M_R.filter (fun q => pickB q = b)
    have hinj : Set.InjOn Prod.snd (Fb : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
        (Finset.filter_subset _ _ (hsub (Finset.filter_subset _ _ h1)))
        (Finset.filter_subset _ _ (hsub (Finset.filter_subset _ _ h2))) hs
    rw [← Finset.card_image_of_injOn hinj]
    have himg : Fb.image Prod.snd ⊆ D.R.image (fun u => s(b, u)) := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      have hqR : q ∈ M_R := (Finset.mem_filter.mp hq).1
      have hqp : pickB q = b := (Finset.mem_filter.mp hq).2
      have hex := hMR_end q hqR
      dsimp only [pickB] at hqp; simp only [hex, ↓reduceDIte] at hqp
      rcases Classical.choose_spec hex with ⟨_, u, huR, hq2eq, _⟩
      exact Finset.mem_image.mpr ⟨u, (Finset.mem_inter.mp huR).1, by rw [hq2eq, hqp]⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hpick_mem : ∀ q ∈ M_R, pickB q ∈ B := fun q hq => by
    have hex := hMR_end q hq
    dsimp only [pickB]; simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).1
  have hHBT : ((missingOn G B).edgeFinset.card : ℝ) ≤ (remT G D.A₀ D.R : ℝ) := by
    unfold remT remH
    exact_mod_cast (by omega : (missingOn G B).edgeFinset.card ≤
      n + ((missingOn G A).edgeFinset.card + (missingOn G B).edgeFinset.card) + remX G D.A₀ D.R)
  have hsum_h : ∑ q ∈ M_R, (missingDeg G B (pickB q) : ℝ) ≤ 2 * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pickB) hpick_mem]
    calc ∑ b ∈ B, ∑ q ∈ M_R.filter (fun q => pickB q = b), (missingDeg G B (pickB q) : ℝ)
        ≤ ∑ b ∈ B, (D.R.card : ℝ) * (missingDeg G B b : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2],
            Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib b hb)) (Nat.cast_nonneg _)
      _ = (D.R.card : ℝ) * ∑ b ∈ B, (missingDeg G B b : ℝ) := by rw [← Finset.mul_sum]
      _ = (D.R.card : ℝ) * (2 * ((missingOn G B).edgeFinset.card : ℝ)) := by
          congr 1; exact_mod_cast sum_missingDeg G B
      _ ≤ (ε * (n : ℝ)) * (2 * (remT G D.A₀ D.R : ℝ)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (missingOn G B).edgeFinset.card, Nat.cast_nonneg (α := ℝ) D.R.card]
      _ = 2 * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) := by ring
  calc ∑ q ∈ M_R, pairSum q.1
      ≤ ∑ q ∈ M_R, ((missingDeg G B (pickB q) : ℝ) + ovl q.1) := Finset.sum_le_sum hpw
    _ = (∑ q ∈ M_R, (missingDeg G B (pickB q) : ℝ)) + ∑ q ∈ M_R, ovl q.1 := Finset.sum_add_distrib
    _ ≤ 2 * ε * (n : ℝ) * (remT G D.A₀ D.R : ℝ) + ∑ q ∈ M_R, ovl q.1 := by linarith


/-- `EXACT.md` §5 large-`M` bound for kept summands over `M_int_nx` (internal mates in `B \ W`, `x ∉ e_A`). -/
lemma large_M_kept_bound {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {s ε C_D C_d C_unm : ℝ} (D : ExactCoreData G ℓ s ε C_D C_d C_unm)
    (hℓ7 : 7 ≤ ℓ) (Z : Fin n → Finset (Fin n)) (x : Fin n) (W : Finset (Fin n))
    (hxA : x ∈ D.A₀ \ D.R)
    (hZ_sub : ∀ a ∈ D.A₀ \ D.R, Z a ⊆ (D.A₀ᶜ \ D.R).filter (G.Adj a))
    (hY_card_ge3 : 3 ≤ (Z x).card)
    (hW_def : W = (D.A₀ᶜ \ D.R).filter (fun b =>
      ¬ (3 ≤ ((D.A₀ \ D.R).filter (G.Adj b)).card) ∧ ((Z x).filter (G.Adj b)).card ≤ 2))
    {Δn : ℕ}
    (hdenseA : ∀ z ∈ D.A₀ \ D.R, (D.A₀ \ D.R).card ≤ ((D.A₀ \ D.R).filter (G.Adj z)).card + Δn + 1)
    (hdenseB : ∀ z ∈ D.A₀ᶜ \ D.R, (D.A₀ᶜ \ D.R).card ≤ ((D.A₀ᶜ \ D.R).filter (G.Adj z)).card + Δn + 1)
    (hsizeA : 2 * Δn + ℓ + 10 < (D.A₀ \ D.R).card)
    (hsizeB : 2 * Δn + ℓ + 10 < (D.A₀ᶜ \ D.R).card)
    {M_int_nx : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hsub : M_int_nx ⊆ D.M.filter (fun q => q.1 ∈ (inducedOn G (D.A₀ \ D.R)).edgeFinset))
    (hnx : ∀ q ∈ M_int_nx, x ∉ q.1)
    (hnoR : ∀ q ∈ M_int_nx, ¬ ∃ u ∈ D.R, u ∈ q.2)
    (hnoW : ∀ q ∈ M_int_nx, ¬ ∃ b ∈ W, b ∈ q.2) :
    ∑ q ∈ M_int_nx,
      Sym2.lift ⟨fun a a' =>
        (if G.Adj a' x then ((Z a).card : ℝ) else 0) + (if G.Adj a x then ((Z a').card : ℝ) else 0),
        fun _ _ => add_comm _ _⟩ q.1 ≤
      (D.A₀ᶜ.card : ℝ) * ((1 / 2 : ℝ) * ∑ b ∈ (D.A₀ᶜ \ D.R) \ W, (missingDeg G (D.A₀ᶜ \ D.R) b : ℝ)) +
      ∑ q ∈ M_int_nx, Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ), fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ q.1 := by
  let A := D.A₀ \ D.R
  let B := D.A₀ᶜ \ D.R
  let Y := Z x
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  have hY_sub : Y ⊆ B := fun y hy => (Finset.mem_filter.mp (hZ_sub x hxA hy)).1
  have hY_adj : ∀ y ∈ Y, G.Adj x y := fun y hy => (Finset.mem_filter.mp (hZ_sub x hxA hy)).2
  let keptPair : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' =>
      (if G.Adj a' x then ((Z a).card : ℝ) else 0) + (if G.Adj a x then ((Z a').card : ℝ) else 0),
      fun _ _ => add_comm _ _⟩
  let halfH : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun b b' => ((missingDeg G B b : ℝ) + (missingDeg G B b' : ℝ)) / 2, fun _ _ => by ring⟩
  let ovl : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ), fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩
  have hkept_pw : ∀ q ∈ M_int_nx, q.2 ∈ (inducedOn G (B \ W)).edgeFinset ∧
      keptPair q.1 ≤ halfH q.2 + ovl q.1 := by
    intro q hq
    have hqM := (Finset.mem_filter.mp (hsub hq)).1
    have hqEA := (Finset.mem_filter.mp (hsub hq)).2
    have hxq := hnx q hq
    have hqFB : q.2 ∈ D.FB := (D.hM_match.1 q hqM).2.1
    have hqInc : ¬ Compatible G ℓ q.1 q.2 := (D.hM_match.1 q hqM).2.2
    have hq2_EBW : q.2 ∈ (inducedOn G (B \ W)).edgeFinset := by
      rcases D.hFB_end q.2 hqFB with ⟨b, hbB, u, _, heq, huB | huR⟩
      · rw [heq, mem_inducedOn_edgeFinset]
        refine ⟨SimpleGraph.mem_edgeFinset.mp (D.hFB_sub_G (heq ▸ hqFB)),
          Finset.mem_sdiff.mpr ⟨hbB, fun h => hnoW q hq ⟨b, h, heq ▸ Sym2.mem_mk_left b u⟩⟩,
          Finset.mem_sdiff.mpr ⟨huB, fun h => hnoW q hq ⟨u, h, heq ▸ Sym2.mem_mk_right b u⟩⟩⟩
      · exfalso; exact hnoR q hq ⟨u, (Finset.mem_inter.mp huR).1, heq ▸ Sym2.mem_mk_right b u⟩
    refine ⟨hq2_EBW, ?_⟩
    rcases q with ⟨e₁, e₂⟩
    dsimp only at hqEA hq2_EBW hxq hqInc ⊢
    induction e₁ using Sym2.ind with | _ a a' =>
    induction e₂ using Sym2.ind with | _ b b' =>
      have haa' : G.Adj a a' := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).1
      have haA : a ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.1
      have ha'A : a' ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp hqEA).2.2
      have hxa : x ≠ a := fun h => hxq (h ▸ Sym2.mem_mk_left a a')
      have hxa' : x ≠ a' := fun h => hxq (h ▸ Sym2.mem_mk_right a a')
      have hbb' : G.Adj b b' := ((mem_inducedOn_edgeFinset G (B \ W) b b').mp hq2_EBW).1
      have hbBW : b ∈ B \ W := ((mem_inducedOn_edgeFinset G (B \ W) b b').mp hq2_EBW).2.1
      have hb'BW : b' ∈ B \ W := ((mem_inducedOn_edgeFinset G (B \ W) b b').mp hq2_EBW).2.2
      have hbB : b ∈ B := (Finset.mem_sdiff.mp hbBW).1
      have hb'B : b' ∈ B := (Finset.mem_sdiff.mp hb'BW).1
      have hb_good : 3 ≤ (A.filter (G.Adj b)).card ∨ 3 ≤ (Y.filter (G.Adj b)).card := by
        by_contra h; push Not at h
        exact (Finset.mem_sdiff.mp hbBW).2 (hW_def ▸ Finset.mem_filter.mpr
          ⟨hbB, by dsimp only [A] at h; omega, by dsimp only [Y] at h; omega⟩)
      have hb'_good : 3 ≤ (A.filter (G.Adj b')).card ∨ 3 ≤ (Y.filter (G.Adj b')).card := by
        by_contra h; push Not at h
        exact (Finset.mem_sdiff.mp hb'BW).2 (hW_def ▸ Finset.mem_filter.mpr
          ⟨hb'B, by dsimp only [A] at h; omega, by dsimp only [Y] at h; omega⟩)
      let Za := if G.Adj a' x then Z a else ∅
      let Za' := if G.Adj a x then Z a' else ∅
      have hsub_side : ∀ (w w' : Fin n), w ∈ B → w' ∈ B → G.Adj w w' →
          (3 ≤ (A.filter (G.Adj w')).card ∨ 3 ≤ (Y.filter (G.Adj w')).card) →
          ¬ Compatible G ℓ s(a, a') s(w, w') →
          Za ∪ Za' ⊆ (B.erase w).filter (fun t => ¬ G.Adj w t) := by
        intro w w' hwB hw'B hww' hw'_good hinc'
        refine Finset.union_subset ?_ ?_
        · intro z hz; dsimp only [Za] at hz
          by_cases ha'x : G.Adj a' x
          · simp only [ha'x, ↓reduceIte] at hz
            have hzF := Finset.mem_filter.mp (hZ_sub a haA hz)
            have ht := large_M_cycle_test_single hℓ7 hAB hdenseA hdenseB hsizeA hsizeB hY_sub hY_card_ge3
              hxA hY_adj haA ha'A hxa hxa' hwB hw'B hzF.1 haa' hww' ha'x hzF.2 hw'_good hinc'
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht.1, hzF.1⟩, ht.2⟩
          · simp only [ha'x, ↓reduceIte, Finset.notMem_empty] at hz
        · intro z hz; dsimp only [Za'] at hz
          by_cases hax : G.Adj a x
          · simp only [hax, ↓reduceIte] at hz
            have hzF := Finset.mem_filter.mp (hZ_sub a' ha'A hz)
            have ht := large_M_cycle_test_single hℓ7 hAB hdenseA hdenseB hsizeA hsizeB hY_sub hY_card_ge3
              hxA hY_adj ha'A haA hxa' hxa hwB hw'B hzF.1 haa'.symm hww' hax hzF.2 hw'_good
              (by rwa [Sym2.eq_swap (a := a') (b := a)])
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht.1, hzF.1⟩, ht.2⟩
          · simp only [hax, ↓reduceIte, Finset.notMem_empty] at hz
      have hsub_b := hsub_side b b' hbB hb'B hbb' hb'_good hqInc
      have hsub_b' := hsub_side b' b hb'B hbB hbb'.symm hb_good (by rwa [Sym2.eq_swap (a := b') (b := b)])
      have hZa_card : (Za.card : ℝ) = if G.Adj a' x then ((Z a).card : ℝ) else 0 := by
        dsimp only [Za]; by_cases h : G.Adj a' x <;> simp [h]
      have hZa'_card : (Za'.card : ℝ) = if G.Adj a x then ((Z a').card : ℝ) else 0 := by
        dsimp only [Za']; by_cases h : G.Adj a x <;> simp [h]
      have hinter_le : (Za ∩ Za').card ≤ (Z a ∩ Z a').card := by
        refine Finset.card_le_card (Finset.inter_subset_inter ?_ ?_)
        · dsimp only [Za]; split_ifs <;> simp
        · dsimp only [Za']; split_ifs <;> simp
      have hu_add : (Za ∪ Za').card + (Za ∩ Za').card = Za.card + Za'.card :=
        Finset.card_union_add_card_inter Za Za'
      have hcb : ((Za ∪ Za').card : ℝ) ≤ (missingDeg G B b : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_b)
      have hcb' : ((Za ∪ Za').card : ℝ) ≤ (missingDeg G B b' : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_b')
      have hi_r : ((Za ∩ Za').card : ℝ) ≤ ((Z a ∩ Z a').card : ℝ) := by exact_mod_cast hinter_le
      have hu_r : ((Za ∪ Za').card : ℝ) + ((Za ∩ Za').card : ℝ) = (Za.card : ℝ) + (Za'.card : ℝ) := by
        exact_mod_cast hu_add
      simp only [keptPair, halfH, ovl, Sym2.lift_mk]; linarith
  have h1 : ∑ q ∈ M_int_nx, keptPair q.1 ≤ (∑ q ∈ M_int_nx, halfH q.2) + ∑ q ∈ M_int_nx, ovl q.1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq => (hkept_pw q hq).2
  have hH : ∑ q ∈ M_int_nx, halfH q.2 ≤
      (D.A₀ᶜ.card : ℝ) * ((1 / 2 : ℝ) * ∑ b ∈ B \ W, (missingDeg G B b : ℝ)) := by
    have hinj : Set.InjOn Prod.snd (M_int_nx : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hs => D.hM_match.2.2
        (Finset.filter_subset _ _ (hsub h1)) (Finset.filter_subset _ _ (hsub h2)) hs
    have himg_sub : M_int_nx.image Prod.snd ⊆ (inducedOn G (B \ W)).edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩; exact (hkept_pw q hq).1
    rw [← Finset.sum_image hinj]
    calc ∑ e ∈ M_int_nx.image Prod.snd, halfH e
        ≤ ∑ e ∈ (inducedOn G (B \ W)).edgeFinset, halfH e :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => by
            induction e using Sym2.ind with | _ b b' =>
              simp only [halfH, Sym2.lift_mk]
              exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ e ∈ (inducedOn G (B \ W)).edgeFinset,
            Sym2.lift ⟨fun b b' => (missingDeg G B b : ℝ) + (missingDeg G B b' : ℝ),
              fun _ _ => add_comm _ _⟩ e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          induction e using Sym2.ind with | _ b b' => simp only [halfH, Sym2.lift_mk]; ring
      _ = (1 / 2 : ℝ) * ∑ v : Fin n,
            (missingDeg G B v : ℝ) * ((inducedOn G (B \ W)).degree v : ℝ) := by
          rw [sum_edgeFinset_add_real (inducedOn G (B \ W)) (fun b => (missingDeg G B b : ℝ))]
      _ ≤ (1 / 2 : ℝ) * ∑ b ∈ B \ W, (missingDeg G B b : ℝ) * (D.A₀ᶜ.card : ℝ) := by
          have hrew : ∑ v : Fin n, (missingDeg G B v : ℝ) * ((inducedOn G (B \ W)).degree v : ℝ) =
              ∑ b ∈ B \ W, (missingDeg G B b : ℝ) * (((B \ W).filter (G.Adj b)).card : ℝ) := by
            have hpw : ∀ v : Fin n, (missingDeg G B v : ℝ) * ((inducedOn G (B \ W)).degree v : ℝ) =
                if v ∈ B \ W then (missingDeg G B v : ℝ) * (((B \ W).filter (G.Adj v)).card : ℝ) else 0 := fun v => by
              rw [inducedOn_degree]; by_cases hv : v ∈ B \ W <;> simp [hv]
            simp_rw [hpw, ← Finset.sum_filter]; congr 1; ext v; simp
          rw [hrew]
          have hle : ∑ b ∈ B \ W, (missingDeg G B b : ℝ) * (((B \ W).filter (G.Adj b)).card : ℝ) ≤
              ∑ b ∈ B \ W, (missingDeg G B b : ℝ) * (D.A₀ᶜ.card : ℝ) :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.card_le_card
                  ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset))))
                (Nat.cast_nonneg (missingDeg G B b))
          linarith only [hle]
      _ = (D.A₀ᶜ.card : ℝ) * ((1 / 2 : ℝ) * ∑ b ∈ B \ W, (missingDeg G B b : ℝ)) := by
          rw [← Finset.sum_mul]; ring
  linarith


end RainbowSevenCycle
