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
# Auxiliary counting, overlap, and cycle-test lemmas for crossing bounds (`EXACT.md` §5)
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

lemma remX_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) :
    remX G A₀ᶜ R = remX G A₀ R := by
  unfold remX; congr 1; ext e
  induction e using Sym2.ind with | _ u v =>
    rw [mem_crossOn_edgeFinset, mem_crossOn_edgeFinset]
    simp only [compl_compl]; tauto

lemma missingOn_card_compl_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A₀ R : Finset (Fin n)) :
    (missingOn G (A₀ᶜᶜ \ R)).edgeFinset.card = (missingOn G (A₀ \ R)).edgeFinset.card := by
  congr 1; ext e
  induction e using Sym2.ind with | _ u v =>
    rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]
    simp only [compl_compl]

/-- Shared scale estimates for the one-sided crossing bounds (`EXACT.md` §5). -/
lemma crossing_scale_bounds {n : ℕ} {s ε C_D C_d C_unm η Θ : ℝ}
    (hs : 1 ≤ s) (hε_pos : 0 < ε) (hCD : 1 ≤ C_D) (hCd : 1 ≤ C_d) (hCunm : 1 ≤ C_unm)
    (hε_eq : ε ^ 3 = s / Real.sqrt n) (hn : 1000000000 ≤ n)
    (_hη_pos : 0 < η) (hη_le : η ≤ 1) (hΘ_ge : 1000 ≤ Θ)
    (hε_eta : Θ * (C_D + C_d + C_unm + 1) * ε ≤ η / 1000) :
    s = ε ^ 3 * Real.sqrt n ∧
    (C_D + C_d + C_unm + 1) * ε ≤ η / 1000000 ∧
    ε ≤ η / 4000000 ∧
    Real.sqrt n ≤ ε * (n : ℝ) ∧
    C_d * s ≤ ε * Real.sqrt n ∧
    C_d * s ≤ ε * (n : ℝ) ∧
    (1 : ℝ) ≤ ε * (n : ℝ) ∧
    Real.sqrt n ≤ (n : ℝ) ∧
    ε * Real.sqrt n ≤ (n : ℝ) / 1000 ∧
    (1 + 2 * C_D) * ε ≤ 1 / 100 := by
  have hn_r : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hs_eq : s = ε ^ 3 * Real.sqrt n := by
    have h1 := (eq_div_iff (ne_of_gt hsqn_pos)).mp hε_eq; linarith only [h1]
  have hE_eps : (C_D + C_d + C_unm + 1) * ε ≤ η / 1000000 := by
    have hpos : 0 ≤ (C_D + C_d + C_unm + 1) * ε :=
      mul_nonneg (by linarith only [hCD, hCd, hCunm]) (le_of_lt hε_pos)
    have h1 : 1000 * ((C_D + C_d + C_unm + 1) * ε) ≤ Θ * ((C_D + C_d + C_unm + 1) * ε) :=
      mul_le_mul_of_nonneg_right hΘ_ge hpos
    linarith only [h1, hε_eta]
  have hε_le : ε ≤ η / 4000000 := by nlinarith only [hE_eps, hCD, hCd, hCunm, hε_pos]
  have hε_le1000 : ε ≤ 1 / 1000 := by linarith only [hε_le, hη_le]
  have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
  have hsqn_le_εn : Real.sqrt n ≤ ε * (n : ℝ) := by
    have hinv3 : (1 / Real.sqrt n) ^ 3 ≤ ε ^ 3 := by
      rw [hε_eq, div_pow, one_pow]
      have h2 : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by
        calc Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n := by ring
          _ = (n : ℝ) * Real.sqrt n := by rw [hsqn_sq]
      rw [h2, div_le_div_iff₀ (by positivity) hsqn_pos]
      have hsn : (1 : ℝ) ≤ s * (n : ℝ) := by nlinarith only [hs, hn_r]
      nlinarith only [hsn, hsqn_pos]
    have hinv_le : 1 / Real.sqrt n ≤ ε := by
      by_contra hlt; push Not at hlt
      have h2 : ε ^ 3 < (1 / Real.sqrt n) ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hε_pos) (by norm_num)
      linarith only [hinv3, h2]
    have hmul := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hn_pos)
    have hsimp : (1 / Real.sqrt n) * (n : ℝ) = Real.sqrt n := by
      calc (1 / Real.sqrt n) * (n : ℝ) = (1 / Real.sqrt n) * (Real.sqrt n ^ 2) := by rw [hsqn_sq]
        _ = Real.sqrt n := by field_simp
    linarith only [hmul, hsimp]
  have hCdε : C_d * ε ≤ 1 / 1000 := by nlinarith only [hE_eps, hη_le, hCD, hCd, hCunm, hε_pos]
  have hCDε : C_D * ε ≤ 1 / 1000 := by nlinarith only [hE_eps, hη_le, hCD, hCd, hCunm, hε_pos]
  have hCds_le : C_d * s ≤ ε * Real.sqrt n := by
    have h1 : (C_d * ε) * ε ≤ 1 := by nlinarith only [hCdε, hε_le1000, hε_pos, hCd]
    calc C_d * s = ((C_d * ε) * ε) * (ε * Real.sqrt n) := by rw [hs_eq]; ring
      _ ≤ 1 * (ε * Real.sqrt n) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε * Real.sqrt n := one_mul _
  have hCds_n : C_d * s ≤ ε * (n : ℝ) := by
    have h1 : ε * Real.sqrt n ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hsqn_le_n (le_of_lt hε_pos)
    linarith only [hCds_le, h1]
  have h1_le_εn : (1 : ℝ) ≤ ε * (n : ℝ) := by
    have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by nlinarith only [hsqn_sq, hn_r, hsqn_pos]
    linarith only [hsqn_ge1, hsqn_le_εn]
  have hεsqn_le : ε * Real.sqrt n ≤ (n : ℝ) / 1000 := by
    nlinarith only [hε_le1000, hsqn_le_n, hε_pos, hsqn_pos]
  have h12CD : (1 + 2 * C_D) * ε ≤ 1 / 100 := by linarith only [hε_le1000, hCDε]
  exact ⟨hs_eq, hE_eps, hε_le, hsqn_le_εn, hCds_le, hCds_n, h1_le_εn, hsqn_le_n, hεsqn_le, h12CD⟩

/-- Counting edges of a set `E` that touch a subset `S` of vertices. -/
lemma card_edges_touching_set {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    (E.filter (fun e => ∃ v ∈ S, v ∈ e)).card ≤ S.card * n := by
  have hsub : E.filter (fun e => ∃ v ∈ S, v ∈ e) ⊆
      S.biUnion (fun v => Finset.univ.image (fun u : Fin n => s(v, u))) := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he.2 with ⟨v, hvS, hve⟩
    rw [Finset.mem_biUnion]
    refine ⟨v, hvS, Finset.mem_image.mpr ?_⟩
    induction e using Sym2.ind with | _ a b =>
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, Finset.mem_univ _, rfl⟩
      · exact ⟨a, Finset.mem_univ _, Sym2.eq_swap⟩
  calc (E.filter (fun e => ∃ v ∈ S, v ∈ e)).card
      ≤ (S.biUnion (fun v => Finset.univ.image (fun u : Fin n => s(v, u)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (Finset.univ.image (fun u : Fin n => s(v, u))).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, n := Finset.sum_le_sum fun v _ =>
        Finset.card_image_le.trans (by simp [Fintype.card_fin])
    _ = S.card * n := by rw [Finset.sum_const, smul_eq_mul]

/-- Counting edges of `E` touching `S` whose opposite endpoint lies in `U`. -/
lemma card_edges_touching_set_within {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (S U : Finset (Fin n))
    (hU : ∀ e ∈ E, ∀ v ∈ S, v ∈ e → ∃ u ∈ U, e = s(v, u)) :
    (E.filter (fun e => ∃ v ∈ S, v ∈ e)).card ≤ S.card * U.card := by
  have hsub : E.filter (fun e => ∃ v ∈ S, v ∈ e) ⊆
      S.biUnion (fun v => U.image (fun u => s(v, u))) := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he.2 with ⟨v, hvS, hve⟩
    rcases hU e he.1 v hvS hve with ⟨u, huU, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_image.mpr ⟨u, huU, rfl⟩⟩
  calc (E.filter (fun e => ∃ v ∈ S, v ∈ e)).card
      ≤ (S.biUnion (fun v => U.image (fun u => s(v, u)))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (U.image (fun u => s(v, u))).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, U.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = S.card * U.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Either there are `k` pairwise vertex-disjoint crossing edges between `A` and `B`,
or there is a vertex cover `(SA, SB)` with `SA.card < k`, `SB.card < k`. -/
lemma exists_disjoint_crossing_or_cover {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) :
    ∀ k : ℕ,
      (∃ (x y : Fin k → Fin n),
        (∀ i, x i ∈ A ∧ y i ∈ B ∧ G.Adj (x i) (y i)) ∧
        Function.Injective x ∧ Function.Injective y) ∨
      (∃ (SA SB : Finset (Fin n)), SA ⊆ A ∧ SB ⊆ B ∧ SA.card < k ∧ SB.card < k ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ SA ∨ b ∈ SB) := by
  intro k
  induction k with
  | zero =>
    left
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨x, y, hxy, hxin, hyin⟩ | ⟨SA, SB, hSA, hSB, hSAc, hSBc, hcov⟩
    · let SA := Finset.univ.image x
      let SB := Finset.univ.image y
      have hSA : SA ⊆ A := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (hxy i).1
      have hSB : SB ⊆ B := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (hxy i).2.1
      have hSAc : SA.card < k + 1 := by
        rw [Finset.card_image_of_injective _ hxin, Finset.card_fin]; omega
      have hSBc : SB.card < k + 1 := by
        rw [Finset.card_image_of_injective _ hyin, Finset.card_fin]; omega
      by_cases hex : ∃ a ∈ A \ SA, ∃ b ∈ B \ SB, G.Adj a b
      · rcases hex with ⟨a, ha, b, hb, hab⟩
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have haN : a ∉ SA := (Finset.mem_sdiff.mp ha).2
        have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
        have hbN : b ∉ SB := (Finset.mem_sdiff.mp hb).2
        left
        refine ⟨Fin.snoc x a, Fin.snoc y b, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]; exact ⟨haA, hbB, hab⟩
          · simp only [Fin.snoc_castSucc]; exact hxy j
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro j
            refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩) haN
          · intro j
            refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩) haN
            · simp only [Fin.snoc_castSucc] at h
              exact congrArg Fin.castSucc (hxin h)
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro j
            refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩) hbN
          · intro j
            refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩) hbN
            · simp only [Fin.snoc_castSucc] at h
              exact congrArg Fin.castSucc (hyin h)
      · right
        refine ⟨SA, SB, hSA, hSB, hSAc, hSBc, fun a ha b hb hab => ?_⟩
        by_contra h
        push Not at h
        exact hex ⟨a, Finset.mem_sdiff.mpr ⟨ha, h.1⟩, b, Finset.mem_sdiff.mpr ⟨hb, h.2⟩, hab⟩
    · right
      exact ⟨SA, SB, hSA, hSB, by omega, by omega, hcov⟩

/-- Either there are 6 pairwise vertex-disjoint crossing edges between `A` and `B`,
or `X ≤ 10 * Dmax`. -/
lemma exists_six_disjoint_or_small_X {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint A B) {Dmax : ℝ} (hDmax : 0 ≤ Dmax)
    (hdegA : ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ Dmax)
    (hdegB : ∀ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) ≤ Dmax) :
    (∃ (x y : Fin 6 → Fin n),
      (∀ i, x i ∈ A ∧ y i ∈ B ∧ G.Adj (x i) (y i)) ∧
      Function.Injective x ∧ Function.Injective y) ∨
    ((crossOn G A B).edgeFinset.card : ℝ) ≤ 10 * Dmax := by
  rcases exists_disjoint_crossing_or_cover G A B 6 with h6 | ⟨SA, SB, hSA, hSB, hSAc, hSBc, hcov⟩
  · exact Or.inl h6
  · right
    have hX_eq : (crossOn G A B).edgeFinset.card = ∑ a ∈ A, (B.filter (G.Adj a)).card :=
      (sum_crossDeg_left G hAB).symm
    have hsplit : ∑ a ∈ A, (B.filter (G.Adj a)).card =
        ∑ a ∈ SA, (B.filter (G.Adj a)).card + ∑ a ∈ A \ SA, (B.filter (G.Adj a)).card :=
      (Finset.sum_sdiff hSA).symm.trans (add_comm _ _)
    have hrest : ∑ a ∈ A \ SA, (B.filter (G.Adj a)).card ≤
        ∑ b ∈ SB, (A.filter (G.Adj b)).card := by
      have h1 : ∀ a ∈ A \ SA, (B.filter (G.Adj a)).card ≤ (SB.filter (G.Adj a)).card := by
        intro a ha
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have haN : a ∉ SA := (Finset.mem_sdiff.mp ha).2
        refine Finset.card_le_card fun b hb => ?_
        rw [Finset.mem_filter] at hb ⊢
        rcases hcov a haA b hb.1 hb.2 with h | h
        · exact absurd h haN
        · exact ⟨h, hb.2⟩
      calc ∑ a ∈ A \ SA, (B.filter (G.Adj a)).card
          ≤ ∑ a ∈ A \ SA, (SB.filter (G.Adj a)).card := Finset.sum_le_sum h1
        _ ≤ ∑ a ∈ A, (SB.filter (G.Adj a)).card :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = ∑ a ∈ A, ∑ b ∈ SB, (if G.Adj a b then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ b ∈ SB, ∑ a ∈ A, (if G.Adj a b then 1 else 0) := Finset.sum_comm
        _ = ∑ b ∈ SB, (A.filter (G.Adj b)).card := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have : ∑ a ∈ A, (if G.Adj a b then 1 else 0) =
                ∑ a ∈ A, (if G.Adj b a then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => by simp only [G.adj_comm]
            rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hX_le : ((crossOn G A B).edgeFinset.card : ℝ) ≤
        (∑ a ∈ SA, ((B.filter (G.Adj a)).card : ℝ)) +
        (∑ b ∈ SB, ((A.filter (G.Adj b)).card : ℝ)) := by
      have : (crossOn G A B).edgeFinset.card ≤
          (∑ a ∈ SA, (B.filter (G.Adj a)).card) + ∑ b ∈ SB, (A.filter (G.Adj b)).card := by
        omega
      exact_mod_cast this
    have hSA_sum : ∑ a ∈ SA, ((B.filter (G.Adj a)).card : ℝ) ≤ (SA.card : ℝ) * Dmax := by
      calc ∑ a ∈ SA, ((B.filter (G.Adj a)).card : ℝ)
          ≤ ∑ _a ∈ SA, Dmax := Finset.sum_le_sum fun a ha => hdegA a (hSA ha)
        _ = (SA.card : ℝ) * Dmax := by rw [Finset.sum_const, nsmul_eq_mul]
    have hSB_sum : ∑ b ∈ SB, ((A.filter (G.Adj b)).card : ℝ) ≤ (SB.card : ℝ) * Dmax := by
      calc ∑ b ∈ SB, ((A.filter (G.Adj b)).card : ℝ)
          ≤ ∑ _b ∈ SB, Dmax := Finset.sum_le_sum fun b hb => hdegB b (hSB hb)
        _ = (SB.card : ℝ) * Dmax := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (SA.card : ℝ) + (SB.card : ℝ) ≤ 10 := by
      exact_mod_cast (by omega : SA.card + SB.card ≤ 10)
    nlinarith

/-- `EXACT.md` §5 equation (10) lower bound on `∑_{aa' ∈ E(A)} (p_a + p_{a'})`. -/
lemma sum_p_add_over_EA_ge {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (p : Fin n → ℕ) {A_lo D_miss : ℝ}
    (hA_lo : A_lo ≤ (A.card : ℝ))
    (hmiss : ∀ a ∈ A, (missingDeg G A a : ℝ) ≤ D_miss) :
    (A_lo - 1 - D_miss) * (∑ a ∈ A, (p a : ℝ)) ≤
      ∑ e ∈ (inducedOn G A).edgeFinset,
        Sym2.lift ⟨fun a a' => (p a : ℝ) + (p a' : ℝ), fun _ _ => add_comm _ _⟩ e := by
  rw [sum_edgeFinset_add_real (inducedOn G A) (fun a => (p a : ℝ))]
  have hrew : ∑ v : Fin n, (p v : ℝ) * ((inducedOn G A).degree v : ℝ) =
      ∑ a ∈ A, (p a : ℝ) * ((A.filter (G.Adj a)).card : ℝ) := by
    have h1 : ∀ v : Fin n, (p v : ℝ) * ((inducedOn G A).degree v : ℝ) =
        if v ∈ A then (p v : ℝ) * ((A.filter (G.Adj v)).card : ℝ) else 0 := fun v => by
      rw [inducedOn_degree]
      by_cases hv : v ∈ A <;> simp [hv]
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext x; simp
  rw [hrew, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have hdeg : (missingDeg G A a : ℝ) + ((A.filter (G.Adj a)).card : ℝ) + 1 = (A.card : ℝ) := by
    exact_mod_cast missingDeg_add_deg_eq G A ha
  have hm := hmiss a ha
  have hp_nn : (0 : ℝ) ≤ (p a : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `EXACT.md` §5 equation (11): overlap sum over `E(A)` bounded by `Dmax * X`. -/
lemma sum_overlap_Z_le {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (Z : Fin n → Finset (Fin n)) (hZ : ∀ a ∈ A, Z a ⊆ B.filter (G.Adj a))
    {Dmax : ℝ} (hdegB : ∀ b ∈ B, ((A.filter (G.Adj b)).card : ℝ) ≤ Dmax) :
    ∑ e ∈ (inducedOn G A).edgeFinset,
      Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ),
        fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ e ≤
      Dmax * ((crossOn G A B).edgeFinset.card : ℝ) := by
  have hstep1 : ∑ e ∈ (inducedOn G A).edgeFinset,
      Sym2.lift ⟨fun a a' => ((Z a ∩ Z a').card : ℝ),
        fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ e ≤
      ((∑ e ∈ (inducedOn G A).edgeFinset,
        Sym2.lift ⟨fun a a' => ((B.filter (G.Adj a)) ∩ (B.filter (G.Adj a'))).card,
          fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ e : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun e he => ?_
    induction e using Sym2.ind with | _ a a' =>
      have haA : a ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp he).2.1
      have ha'A : a' ∈ A := ((mem_inducedOn_edgeFinset G A a a').mp he).2.2
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter (hZ a haA) (hZ a' ha'A)))
  have hstep2 : ((∑ e ∈ (inducedOn G A).edgeFinset,
      Sym2.lift ⟨fun a a' => ((B.filter (G.Adj a)) ∩ (B.filter (G.Adj a'))).card,
        fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ e : ℕ) : ℝ) ≤
      ((∑ b ∈ B, (A.filter (G.Adj b)).card.choose 2 : ℕ) : ℝ) := by
    have hnat : (∑ e ∈ (inducedOn G A).edgeFinset,
        Sym2.lift ⟨fun a a' => ((B.filter (G.Adj a)) ∩ (B.filter (G.Adj a'))).card,
          fun _ _ => by dsimp only; rw [Finset.inter_comm]⟩ e) ≤
        ∑ b ∈ B, (A.filter (G.Adj b)).card.choose 2 := by
      refine (le_of_eq ?_).trans
        (sum_inter_card_le_choose_two G A B (fun a => B.filter (G.Adj a)) (fun _ _ => Subset.rfl))
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk]; congr 1; ext x
        rw [@Finset.mem_inter _ (instDecidableEqFin n),
          @Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b))]
    exact_mod_cast hnat
  have hstep3 : ((∑ b ∈ B, (A.filter (G.Adj b)).card.choose 2 : ℕ) : ℝ) ≤
      Dmax * ((crossOn G A B).edgeFinset.card : ℝ) := by
    rw [← sum_crossDeg_right G hAB, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hch : 2 * (A.filter (G.Adj b)).card.choose 2 ≤
        (A.filter (G.Adj b)).card * (A.filter (G.Adj b)).card := by
      rw [Nat.choose_two_right]
      have h1 : (A.filter (G.Adj b)).card * ((A.filter (G.Adj b)).card - 1) ≤
          (A.filter (G.Adj b)).card * (A.filter (G.Adj b)).card :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : 2 * ((A.filter (G.Adj b)).card * ((A.filter (G.Adj b)).card - 1) / 2) ≤
          (A.filter (G.Adj b)).card * ((A.filter (G.Adj b)).card - 1) :=
        Nat.mul_div_le _ 2
      omega
    have hch_r : 2 * ((A.filter (G.Adj b)).card.choose 2 : ℝ) ≤
        ((A.filter (G.Adj b)).card : ℝ) * ((A.filter (G.Adj b)).card : ℝ) := by
      exact_mod_cast hch
    have hdb := hdegB b hb
    have hnn : (0 : ℝ) ≤ ((A.filter (G.Adj b)).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-- `EXACT.md` §5 final double-counting of missing pairs inside `B`:
`(1/2) ∑_{b ∈ B \ W} h(b) + ∑_{b ∈ W} h_Y(b) ≤ γ * H_B`, where `γ = 3/2` if `Disjoint W Y`
(`useActive = true`) and `γ = 2` otherwise. -/
lemma sum_hY_and_half_h_le {n : ℕ} (G : SimpleGraph (Fin n))
    (B W Y : Finset (Fin n)) (hW : W ⊆ B) (hY : Y ⊆ B) (useActive : Bool)
    (hdisj_WY : useActive = true → Disjoint W Y) :
    (1 / 2 : ℝ) * (∑ b ∈ B \ W, (missingDeg G B b : ℝ)) +
      (∑ b ∈ W, (((Y.erase b).filter (fun y => ¬ G.Adj b y)).card : ℝ)) ≤
      (if useActive then (3 / 2 : ℝ) else 2) * ((missingOn G B).edgeFinset.card : ℝ) := by
  let E_m := (missingOn G B).edgeFinset
  have hterm1 : (1 / 2 : ℝ) * (∑ b ∈ B \ W, (missingDeg G B b : ℝ)) =
      ∑ e ∈ E_m, Sym2.lift ⟨fun u v =>
        (if u ∈ B \ W then (1 / 2 : ℝ) else 0) + (if v ∈ B \ W then (1 / 2 : ℝ) else 0),
        fun _ _ => add_comm _ _⟩ e := by
    rw [sum_edgeFinset_add_real (missingOn G B) (fun b => if b ∈ B \ W then (1 / 2 : ℝ) else 0)]
    rw [Finset.mul_sum]
    have h1 : ∀ v : Fin n, (if v ∈ B \ W then (1 / 2 : ℝ) else 0) * ((missingOn G B).degree v : ℝ) =
        if v ∈ B \ W then (1 / 2 : ℝ) * (missingDeg G B v : ℝ) else 0 := fun v => by
      by_cases hv : v ∈ B \ W
      · have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        rw [missingOn_degree]; simp [hv, hvB]
      · simp [hv]
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext x; simp
  have hterm2 : (∑ b ∈ W, (((Y.erase b).filter (fun y => ¬ G.Adj b y)).card : ℝ)) =
      ∑ e ∈ E_m, Sym2.lift ⟨fun u v =>
        (if u ∈ W ∧ v ∈ Y then (1 : ℝ) else 0) + (if v ∈ W ∧ u ∈ Y then (1 : ℝ) else 0),
        fun _ _ => add_comm _ _⟩ e := by
    have hinner : ∀ b ∈ W,
        (((Y.erase b).filter (fun y => ¬ G.Adj b y)).card : ℝ) =
        ∑ e ∈ E_m, (if ∃ y ∈ Y, y ≠ b ∧ e = s(b, y) then (1 : ℝ) else 0) := by
      intro b hbW
      have hbB : b ∈ B := hW hbW
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      let mk : Fin n → Sym2 (Fin n) := fun y => s(b, y)
      have hmk_inj : Function.Injective mk := fun y₁ y₂ h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [← Finset.card_image_of_injective _ hmk_inj]
      congr 1; ext e
      induction e using Sym2.ind with | _ u v =>
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, E_m, mk]
        rw [mem_missingOn_edgeFinset]
        constructor
        · rintro ⟨y, ⟨⟨hyb, hyY⟩, hna⟩, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst u; subst v; exact ⟨⟨hyb.symm, hbB, hY hyY, hna⟩, y, hyY, hyb, rfl⟩
          · subst v; subst u; exact ⟨⟨hyb, hY hyY, hbB, fun h => hna h.symm⟩, y, hyY, hyb, Sym2.eq_swap⟩
        · rintro ⟨⟨_, _, _, hna⟩, y, hyY, hyb, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst u; subst v; exact ⟨y, ⟨⟨hyb, hyY⟩, hna⟩, rfl⟩
          · subst u; subst v; exact ⟨y, ⟨⟨hyb, hyY⟩, fun h => hna h.symm⟩, Sym2.eq_swap⟩
    calc (∑ b ∈ W, (((Y.erase b).filter (fun y => ¬ G.Adj b y)).card : ℝ))
        = ∑ b ∈ W, ∑ e ∈ E_m, (if ∃ y ∈ Y, y ≠ b ∧ e = s(b, y) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hinner
      _ = ∑ e ∈ E_m, ∑ b ∈ W, (if ∃ y ∈ Y, y ≠ b ∧ e = s(b, y) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ E_m, Sym2.lift ⟨fun u v =>
            (if u ∈ W ∧ v ∈ Y then (1 : ℝ) else 0) + (if v ∈ W ∧ u ∈ Y then (1 : ℝ) else 0),
            fun _ _ => add_comm _ _⟩ e := by
          refine Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with | _ u v =>
            have huv : u ≠ v := ((mem_missingOn_edgeFinset G B u v).mp he).1
            simp only [Sym2.lift_mk]
            have hpw : ∀ b ∈ W, (if ∃ y ∈ Y, y ≠ b ∧ s(u, v) = s(b, y) then (1 : ℝ) else 0) =
                (if b = u ∧ v ∈ Y then (1 : ℝ) else 0) + (if b = v ∧ u ∈ Y then (1 : ℝ) else 0) := by
              intro b _
              by_cases hbu : b = u
              · subst hbu
                have hne : ¬ (b = v ∧ b ∈ Y) := fun h => huv h.1
                simp only [hne, ↓reduceIte, add_zero, true_and]
                by_cases hvY : v ∈ Y
                · have hex : ∃ y ∈ Y, y ≠ b ∧ s(b, v) = s(b, y) := ⟨v, hvY, huv.symm, rfl⟩
                  simp only [hvY, hex, ↓reduceIte]
                · have hnex : ¬ ∃ y ∈ Y, y ≠ b ∧ s(b, v) = s(b, y) := by
                    rintro ⟨y, hyY, hyb, heq⟩
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hvY (h2 ▸ hyY)
                    · exact hyb h1.symm
                  simp only [hvY, hnex, ↓reduceIte]
              · by_cases hbv : b = v
                · subst hbv
                  have hne : ¬ (b = u ∧ b ∈ Y) := fun h => hbu h.1
                  simp only [hne, ↓reduceIte, zero_add, true_and]
                  by_cases huY : u ∈ Y
                  · have hex : ∃ y ∈ Y, y ≠ b ∧ s(u, b) = s(b, y) := ⟨u, huY, huv, Sym2.eq_swap⟩
                    simp only [huY, hex, ↓reduceIte]
                  · have hnex : ¬ ∃ y ∈ Y, y ≠ b ∧ s(u, b) = s(b, y) := by
                      rintro ⟨y, hyY, hyb, heq⟩
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact hyb h2.symm
                      · exact huY (h1 ▸ hyY)
                    simp only [huY, hnex, ↓reduceIte]
                · have hnex : ¬ ∃ y ∈ Y, y ≠ b ∧ s(u, v) = s(b, y) := by
                    rintro ⟨y, _, _, heq⟩
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hbu h1.symm
                    · exact hbv h2.symm
                  simp only [hbu, hbv, hnex, false_and, ↓reduceIte, add_zero]
            rw [Finset.sum_congr rfl hpw, Finset.sum_add_distrib]
            have h1 : ∑ b ∈ W, (if b = u ∧ v ∈ Y then (1 : ℝ) else 0) =
                if u ∈ W ∧ v ∈ Y then (1 : ℝ) else 0 := by
              by_cases hvY : v ∈ Y <;> simp [hvY]
            have h2 : ∑ b ∈ W, (if b = v ∧ u ∈ Y then (1 : ℝ) else 0) =
                if v ∈ W ∧ u ∈ Y then (1 : ℝ) else 0 := by
              by_cases huY : u ∈ Y <;> simp [huY]
            rw [h1, h2]
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  have hconst : (if useActive then (3 / 2 : ℝ) else 2) * (E_m.card : ℝ) =
      ∑ _e ∈ E_m, (if useActive then (3 / 2 : ℝ) else 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hconst]
  refine Finset.sum_le_sum fun e he => ?_
  induction e using Sym2.ind with | _ u v =>
    have huB : u ∈ B := ((mem_missingOn_edgeFinset G B u v).mp he).2.1
    have hvB : v ∈ B := ((mem_missingOn_edgeFinset G B u v).mp he).2.2.1
    simp only [Sym2.lift_mk]
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
    · have huNW : u ∉ B \ W := fun h => (Finset.mem_sdiff.mp h).2 huW
      have hvNW : v ∉ B \ W := fun h => (Finset.mem_sdiff.mp h).2 hvW
      simp only [huNW, hvNW, ↓reduceIte, add_zero, zero_add]
      cases hact : useActive
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (if u ∈ W ∧ v ∈ Y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h2 : (if v ∈ W ∧ u ∈ Y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      · simp only [↓reduceIte]
        have hdisj := hdisj_WY hact
        have huNY : u ∉ Y := Finset.disjoint_left.mp hdisj huW
        have hvNY : v ∉ Y := Finset.disjoint_left.mp hdisj hvW
        simp only [huNY, hvNY, and_false, ↓reduceIte, add_zero]; norm_num
    · have huNW : u ∉ B \ W := fun h => (Finset.mem_sdiff.mp h).2 huW
      have hvNW : v ∈ B \ W := Finset.mem_sdiff.mpr ⟨hvB, hvW⟩
      simp only [huNW, hvNW, hvW, false_and, ↓reduceIte, zero_add, add_zero]
      have h1 : (if u ∈ W ∧ v ∈ Y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      cases useActive <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · have huNW : u ∈ B \ W := Finset.mem_sdiff.mpr ⟨huB, huW⟩
      have hvNW : v ∉ B \ W := fun h => (Finset.mem_sdiff.mp h).2 hvW
      simp only [huNW, hvNW, huW, false_and, ↓reduceIte, zero_add, add_zero]
      have h1 : (if v ∈ W ∧ u ∈ Y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      cases useActive <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · have huNW : u ∈ B \ W := Finset.mem_sdiff.mpr ⟨huB, huW⟩
      have hvNW : v ∈ B \ W := Finset.mem_sdiff.mpr ⟨hvB, hvW⟩
      simp only [huNW, hvNW, huW, hvW, false_and, ↓reduceIte, add_zero]
      cases useActive <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num

/-- `EXACT.md` §5 cycle test for an internal matched pair `(s(a, a'), s(b, b'))` in the
large-`M` case with `x ∉ {a, a'}`, `G.Adj a' x`, `|Y| ≥ 3`, and `b' ∉ W`. -/
lemma large_M_cycle_test_single {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    {A B Y : Finset (Fin n)} {Δ : ℕ}
    (hℓ : 7 ≤ ℓ) (hAB : Disjoint A B)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hsizeA : 2 * Δ + ℓ + 10 < A.card) (hsizeB : 2 * Δ + ℓ + 10 < B.card)
    (hY_sub : Y ⊆ B) (hY_card : 3 ≤ Y.card)
    {x a a' b b' z : Fin n}
    (hxA : x ∈ A) (hY_adj : ∀ y ∈ Y, G.Adj x y)
    (ha : a ∈ A) (ha' : a' ∈ A) (hxa : x ≠ a) (hxa' : x ≠ a')
    (hb : b ∈ B) (hb' : b' ∈ B) (hzB : z ∈ B)
    (haa' : G.Adj a a') (hbb' : G.Adj b b') (ha'x : G.Adj a' x) (haz : G.Adj a z)
    (hb'_good : 3 ≤ (A.filter (G.Adj b')).card ∨ 3 ≤ (Y.filter (G.Adj b')).card)
    (hinc : ¬ Compatible G ℓ s(a, a') s(b, b')) :
    z ≠ b ∧ ¬ G.Adj b z := by
  have hex_y : ∃ y ∈ Y, y ≠ b ∧ y ≠ b' := by
    have hne : (Y \ ({b, b'} : Finset (Fin n))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have h2 : ({b, b'} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_sdiff] at hy
    exact ⟨y, hy.1, fun h => hy.2 (by simp [h]), fun h => hy.2 (by simp [h])⟩
  obtain ⟨y₀, hy₀Y, hy₀b, hy₀b'⟩ := hex_y
  have hnab : ¬ G.Adj a b :=
    cycle_test_endpoint G A B Δ ℓ hℓ hAB hdenseB hsizeB
      ha ha' hb hb' hxA hxa hxa' (hY_sub hy₀Y) hy₀b hy₀b' haa' hbb' ha'x (hY_adj y₀ hy₀Y) hinc
  have hnab' : ¬ G.Adj a b' :=
    cycle_test_endpoint G A B Δ ℓ hℓ hAB hdenseB hsizeB
      ha ha' hb' hb hxA hxa hxa' (hY_sub hy₀Y) hy₀b' hy₀b haa' hbb'.symm ha'x (hY_adj y₀ hy₀Y)
      (by rwa [Sym2.eq_swap (a := b') (b := b)])
  have hzb : z ≠ b := fun h => hnab (h ▸ haz)
  have hzb' : z ≠ b' := fun h => hnab' (h ▸ haz)
  rcases hb'_good with hact | hYdeg
  · exact cycle_test_active G A B Δ ℓ hℓ hAB hdenseA hsizeA
      ha ha' hb (fun h => Finset.disjoint_left.mp hAB h hb') hzB hzb' haa' hbb' haz hact hinc
  · refine ⟨hzb, fun hbz => ?_⟩
    have hne : ((Y.filter (G.Adj b')) \ ({b, z} : Finset (Fin n))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have h2 : ({b, z} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_filter] at hy
    have hyY : y ∈ Y := hy.1.1
    have hb'y : G.Adj b' y := hy.1.2
    have hyb : y ≠ b := fun h => hy.2 (by simp [h])
    have hyz : y ≠ z := fun h => hy.2 (by simp [h])
    exact cycle_test_crossing G A B Δ ℓ hℓ hAB hdenseA hsizeA
      ha ha' hb hb' hzB hzb hzb' hxA hxa hxa' (hY_sub hyY) hyb hb'y.ne.symm hyz
      haa' hbb' haz hbz ha'x (hY_adj y hyY) hb'y hinc

/-- `EXACT.md` §5 large-`M` bound on the smaller summands `min(p a, p a')` over `M_bad`. -/
lemma large_M_small_summands_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (p : Fin n → ℕ)
    (M_bad : Finset (Sym2 (Fin n) × Sym2 (Fin n)))
    (hM_EA : ∀ q ∈ M_bad, q.1 ∈ (inducedOn G A).edgeFinset)
    (hM_inj : ∀ q₁ ∈ M_bad, ∀ q₂ ∈ M_bad, q₁.1 = q₂.1 → q₁ = q₂)
    {M_r T_r Θ : ℝ} (hM_pos : 0 < M_r) (hT_pos : 0 < T_r) (hΘ_pos : 0 < Θ) (hn_pos : 0 < (n : ℝ))
    (hM_gt : Θ * (T_r / (n : ℝ)) < M_r)
    (hX'_le : (∑ a ∈ A, (p a : ℝ)) ≤ T_r)
    (hMbad_card : (M_bad.card : ℝ) ≤ 10 * (n : ℝ) * T_r / M_r) :
    ∑ q ∈ M_bad,
      Sym2.lift ⟨fun a a' => min (p a : ℝ) (p a' : ℝ), fun _ _ => min_comm _ _⟩ q.1 ≤
      (11 / Real.sqrt Θ) * (n : ℝ) * T_r := by
  let K_thr : ℝ := Real.sqrt (M_r * T_r / (n : ℝ))
  have hK_pos : 0 < K_thr := Real.sqrt_pos.mpr (by positivity)
  have hK_sq : K_thr ^ 2 = M_r * T_r / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsqΘ_pos : 0 < Real.sqrt Θ := Real.sqrt_pos.mpr hΘ_pos
  have hratio_sq : (T_r / (M_r * (n : ℝ))) < 1 / Θ := by
    rw [div_lt_div_iff₀ (by positivity) hΘ_pos]
    have hM_gt' : Θ * T_r / (n : ℝ) < M_r := by rwa [mul_div_assoc]
    have h1 : Θ * T_r < M_r * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hM_gt'
    linarith only [h1]
  have hratio_le : Real.sqrt (T_r / ((n : ℝ) * M_r)) ≤ 1 / Real.sqrt Θ := by
    have h1 : T_r / ((n : ℝ) * M_r) ≤ 1 / Θ := by
      rw [mul_comm (n : ℝ) M_r]; exact le_of_lt hratio_sq
    calc Real.sqrt (T_r / ((n : ℝ) * M_r))
        ≤ Real.sqrt (1 / Θ) := Real.sqrt_le_sqrt h1
      _ = 1 / Real.sqrt Θ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  let fmin : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' => min (p a : ℝ) (p a' : ℝ), fun _ _ => min_comm _ _⟩
  let M_lo := M_bad.filter (fun q => fmin q.1 ≤ K_thr)
  let M_hi := M_bad.filter (fun q => ¬ (fmin q.1 ≤ K_thr))
  have hsplit : ∑ q ∈ M_bad, fmin q.1 = (∑ q ∈ M_lo, fmin q.1) + (∑ q ∈ M_hi, fmin q.1) :=
    (Finset.sum_filter_add_sum_filter_not M_bad (fun q => fmin q.1 ≤ K_thr) (fun q => fmin q.1)).symm
  have hlo_bound : ∑ q ∈ M_lo, fmin q.1 ≤ (10 / Real.sqrt Θ) * (n : ℝ) * T_r := by
    have h1 : ∑ q ∈ M_lo, fmin q.1 ≤ (M_bad.card : ℝ) * K_thr := by
      calc ∑ q ∈ M_lo, fmin q.1
          ≤ ∑ _q ∈ M_lo, K_thr := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
        _ = (M_lo.card : ℝ) * K_thr := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_bad.card : ℝ) * K_thr :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
              (le_of_lt hK_pos)
    have h2 : (10 * (n : ℝ) * T_r / M_r) * K_thr =
        10 * (n : ℝ) * T_r * Real.sqrt (T_r / ((n : ℝ) * M_r)) := by
      have hsq_eq : (K_thr / M_r) ^ 2 = (Real.sqrt (T_r / ((n : ℝ) * M_r))) ^ 2 := by
        rw [div_pow, hK_sq, Real.sq_sqrt (by positivity)]
        field_simp
      have hpos1 : 0 ≤ K_thr / M_r := by positivity
      have hpos2 : 0 ≤ Real.sqrt (T_r / ((n : ℝ) * M_r)) := Real.sqrt_nonneg _
      have heq : K_thr / M_r = Real.sqrt (T_r / ((n : ℝ) * M_r)) := by nlinarith
      calc (10 * (n : ℝ) * T_r / M_r) * K_thr
          = 10 * (n : ℝ) * T_r * (K_thr / M_r) := by ring
        _ = 10 * (n : ℝ) * T_r * Real.sqrt (T_r / ((n : ℝ) * M_r)) := by rw [heq]
    calc ∑ q ∈ M_lo, fmin q.1
        ≤ (M_bad.card : ℝ) * K_thr := h1
      _ ≤ (10 * (n : ℝ) * T_r / M_r) * K_thr :=
          mul_le_mul_of_nonneg_right hMbad_card (le_of_lt hK_pos)
      _ = 10 * (n : ℝ) * T_r * Real.sqrt (T_r / ((n : ℝ) * M_r)) := h2
      _ ≤ 10 * (n : ℝ) * T_r * (1 / Real.sqrt Θ) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = (10 / Real.sqrt Θ) * (n : ℝ) * T_r := by ring
  let A_hi := A.filter (fun a => K_thr < (p a : ℝ))
  have hAhi_card : (A_hi.card : ℝ) ≤ T_r / K_thr := by
    have h1 : (A_hi.card : ℝ) * K_thr ≤ ∑ a ∈ A_hi, (p a : ℝ) := by
      calc (A_hi.card : ℝ) * K_thr
          = ∑ _a ∈ A_hi, K_thr := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A_hi, (p a : ℝ) := Finset.sum_le_sum fun a ha => le_of_lt (Finset.mem_filter.mp ha).2
    have h2 : ∑ a ∈ A_hi, (p a : ℝ) ≤ ∑ a ∈ A, (p a : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    rw [le_div_iff₀ hK_pos]; linarith
  have hhi_bound : ∑ q ∈ M_hi, fmin q.1 ≤ (1 / Real.sqrt Θ) * (n : ℝ) * T_r := by
    have hinj : Set.InjOn Prod.fst (M_hi : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      fun q₁ h1 q₂ h2 hf => hM_inj q₁ (Finset.filter_subset _ _ h1) q₂ (Finset.filter_subset _ _ h2) hf
    have himg_sub : M_hi.image Prod.fst ⊆ (inducedOn G A_hi).edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      have hqB : q ∈ M_bad := (Finset.mem_filter.mp hq).1
      have hqgt : K_thr < fmin q.1 := lt_of_not_ge (Finset.mem_filter.mp hq).2
      have hqEA := hM_EA q hqB
      revert hqgt hqEA
      induction q.1 using Sym2.ind with | _ a a' =>
        intro hqgt hqEA
        rw [mem_inducedOn_edgeFinset] at hqEA ⊢
        simp only [fmin, Sym2.lift_mk, lt_min_iff] at hqgt
        exact ⟨hqEA.1, Finset.mem_filter.mpr ⟨hqEA.2.1, hqgt.1⟩,
          Finset.mem_filter.mpr ⟨hqEA.2.2, hqgt.2⟩⟩
    have hsum_img : ∑ q ∈ M_hi, fmin q.1 = ∑ e ∈ M_hi.image Prod.fst, fmin e :=
      (Finset.sum_image hinj).symm
    have hle_half : ∑ e ∈ M_hi.image Prod.fst, fmin e ≤
        (1 / 2 : ℝ) * ∑ e ∈ (inducedOn G A_hi).edgeFinset,
          Sym2.lift ⟨fun a a' => (p a : ℝ) + (p a' : ℝ), fun _ _ => add_comm _ _⟩ e := by
      have h1 : ∑ e ∈ M_hi.image Prod.fst, fmin e ≤
          ∑ e ∈ (inducedOn G A_hi).edgeFinset, fmin e :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => by
          induction e using Sym2.ind with | _ a a' =>
            simp only [fmin, Sym2.lift_mk]; exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : ∑ e ∈ (inducedOn G A_hi).edgeFinset, fmin e ≤
          ∑ e ∈ (inducedOn G A_hi).edgeFinset,
            (1 / 2 : ℝ) * Sym2.lift ⟨fun a a' => (p a : ℝ) + (p a' : ℝ), fun _ _ => add_comm _ _⟩ e := by
        refine Finset.sum_le_sum fun e _ => ?_
        induction e using Sym2.ind with | _ a a' =>
          simp only [fmin, Sym2.lift_mk]
          have := min_le_left (p a : ℝ) (p a' : ℝ)
          have := min_le_right (p a : ℝ) (p a' : ℝ)
          linarith
      rw [← Finset.mul_sum] at h2; linarith
    have heval : ∑ e ∈ (inducedOn G A_hi).edgeFinset,
        Sym2.lift ⟨fun a a' => (p a : ℝ) + (p a' : ℝ), fun _ _ => add_comm _ _⟩ e ≤
        (A_hi.card : ℝ) * T_r := by
      rw [sum_edgeFinset_add_real (inducedOn G A_hi) (fun a => (p a : ℝ))]
      have hrew : ∑ v : Fin n, (p v : ℝ) * ((inducedOn G A_hi).degree v : ℝ) =
          ∑ a ∈ A_hi, (p a : ℝ) * ((A_hi.filter (G.Adj a)).card : ℝ) := by
        have h1 : ∀ v : Fin n, (p v : ℝ) * ((inducedOn G A_hi).degree v : ℝ) =
            if v ∈ A_hi then (p v : ℝ) * ((A_hi.filter (G.Adj v)).card : ℝ) else 0 := fun v => by
          rw [inducedOn_degree]; by_cases hv : v ∈ A_hi <;> simp [hv]
        simp_rw [h1, ← Finset.sum_filter]; congr 1; ext x; simp
      rw [hrew]
      calc ∑ a ∈ A_hi, (p a : ℝ) * ((A_hi.filter (G.Adj a)).card : ℝ)
          ≤ ∑ a ∈ A_hi, (p a : ℝ) * (A_hi.card : ℝ) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
                (Nat.cast_nonneg _)
        _ = (A_hi.card : ℝ) * ∑ a ∈ A_hi, (p a : ℝ) := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (A_hi.card : ℝ) * T_r := by
            have hle : ∑ a ∈ A_hi, (p a : ℝ) ≤ T_r :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Nat.cast_nonneg _).trans hX'_le
            exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    have hK_eq : T_r / K_thr = (n : ℝ) * Real.sqrt (T_r / ((n : ℝ) * M_r)) := by
      have hsq : (T_r / K_thr) ^ 2 = ((n : ℝ) * Real.sqrt (T_r / ((n : ℝ) * M_r))) ^ 2 := by
        rw [div_pow, mul_pow, hK_sq, Real.sq_sqrt (by positivity)]
        field_simp
      have hpos1 : 0 ≤ T_r / K_thr := by positivity
      have hpos2 : 0 ≤ (n : ℝ) * Real.sqrt (T_r / ((n : ℝ) * M_r)) := by positivity
      nlinarith
    calc ∑ q ∈ M_hi, fmin q.1
        ≤ (1 / 2 : ℝ) * ((A_hi.card : ℝ) * T_r) := by linarith
      _ ≤ (1 / 2 : ℝ) * ((T_r / K_thr) * T_r) := by nlinarith
      _ = (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (T_r / ((n : ℝ) * M_r)) * T_r) := by rw [hK_eq]
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * (1 / Real.sqrt Θ) * T_r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio_le (le_of_lt hn_pos))
              (le_of_lt hT_pos))
            (by norm_num)
      _ ≤ (1 / Real.sqrt Θ) * (n : ℝ) * T_r := by
          have hpos : 0 ≤ (1 / Real.sqrt Θ) * (n : ℝ) * T_r := by positivity
          linarith only [hpos]
  change ∑ q ∈ M_bad, fmin q.1 ≤ (11 / Real.sqrt Θ) * (n : ℝ) * T_r
  have hadd : (10 / Real.sqrt Θ) * (n : ℝ) * T_r + (1 / Real.sqrt Θ) * (n : ℝ) * T_r =
      (11 / Real.sqrt Θ) * (n : ℝ) * T_r := by ring
  linarith only [hsplit, hlo_bound, hhi_bound, hadd]


/-- Loss from restricting crossing neighbors `Z a` to active vertices when `useActive = true`. -/
lemma crossing_Z_loss_le {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (useActive : Bool)
    {η T_r : ℝ} (hη_pos : 0 < η) (hT_nn : 0 ≤ T_r)
    (hB_hi : 2 * (B.card : ℝ) ≤ (6 / 5 : ℝ) * (n : ℝ))
    (hT_large : useActive = true → (20 / η) * (n : ℝ) ≤ T_r) :
    let Z : Fin n → Finset (Fin n) := fun a =>
      if useActive then B.filter (fun b => G.Adj a b ∧ 3 ≤ (A.filter (G.Adj b)).card)
      else B.filter (G.Adj a)
    (∑ a ∈ A, ((Z a).card : ℝ)) ≤ ((crossOn G A B).edgeFinset.card : ℝ) ∧
    ((crossOn G A B).edgeFinset.card : ℝ) - (∑ a ∈ A, ((Z a).card : ℝ)) ≤ (3 / 50 : ℝ) * η * T_r := by
  intro Z
  have hZ_sub : ∀ a ∈ A, Z a ⊆ B.filter (G.Adj a) := fun a _ b hb => by
    dsimp only [Z] at hb
    cases useActive
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact hb
    · simp only [↓reduceIte, Finset.mem_filter] at hb
      exact Finset.mem_filter.mpr ⟨hb.1, hb.2.1⟩
  have hle_nat : ∑ a ∈ A, (Z a).card ≤ (crossOn G A B).edgeFinset.card := by
    rw [← sum_crossDeg_left G hAB]
    exact Finset.sum_le_sum fun a ha => Finset.card_le_card (hZ_sub a ha)
  have hle_r : (∑ a ∈ A, ((Z a).card : ℝ)) ≤ ((crossOn G A B).edgeFinset.card : ℝ) := by
    exact_mod_cast hle_nat
  refine ⟨hle_r, ?_⟩
  cases hact : useActive
  · have heq : (∑ a ∈ A, ((Z a).card : ℝ)) = ((crossOn G A B).edgeFinset.card : ℝ) := by
      rw [← sum_crossDeg_left G hAB, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Z]; simp [hact]
    rw [heq, sub_self]; positivity
  · have hTge := hT_large hact
    have hdiff_nat : (crossOn G A B).edgeFinset.card - ∑ a ∈ A, (Z a).card ≤ 2 * B.card := by
      rw [← sum_crossDeg_left G hAB]
      have hle_pw : ∀ a ∈ A, (Z a).card ≤ (B.filter (G.Adj a)).card := fun a ha =>
        Finset.card_le_card (hZ_sub a ha)
      have hsum_diff : ∑ a ∈ A, (B.filter (G.Adj a)).card - ∑ a ∈ A, (Z a).card =
          ∑ a ∈ A, ((B.filter (G.Adj a)).card - (Z a).card) := by
        have h1 := Finset.sum_add_distrib (s := A)
          (f := fun a => (Z a).card) (g := fun a => (B.filter (G.Adj a)).card - (Z a).card)
        have h2 : ∑ a ∈ A, ((Z a).card + ((B.filter (G.Adj a)).card - (Z a).card)) =
            ∑ a ∈ A, (B.filter (G.Adj a)).card :=
          Finset.sum_congr rfl fun a ha => Nat.add_sub_of_le (hle_pw a ha)
        omega
      rw [hsum_diff]
      have hpw_eq : ∀ a ∈ A, (B.filter (G.Adj a)).card - (Z a).card =
          (B.filter (fun b => G.Adj a b ∧ ¬ (3 ≤ (A.filter (G.Adj b)).card))).card := by
        intro a _
        dsimp only [Z]; simp only [hact, ↓reduceIte]
        have hsub : B.filter (fun b => G.Adj a b ∧ 3 ≤ (A.filter (G.Adj b)).card) ⊆
            B.filter (G.Adj a) := fun b hb => by
          rw [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.1⟩
        rw [← Finset.card_sdiff_of_subset hsub]
        congr 1; ext b; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hpw_eq]
      let Binact := B.filter (fun b => ¬ (3 ≤ (A.filter (G.Adj b)).card))
      calc ∑ a ∈ A, (B.filter (fun b => G.Adj a b ∧ ¬ (3 ≤ (A.filter (G.Adj b)).card))).card
          = ∑ a ∈ A, ∑ b ∈ Binact, (if G.Adj a b then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext b; simp only [Finset.mem_filter, Binact]; tauto
        _ = ∑ b ∈ Binact, ∑ a ∈ A, (if G.Adj a b then 1 else 0) := Finset.sum_comm
        _ = ∑ b ∈ Binact, (A.filter (G.Adj b)).card := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have : ∑ a ∈ A, (if G.Adj a b then 1 else 0) =
                ∑ a ∈ A, (if G.Adj b a then 1 else 0) :=
              Finset.sum_congr rfl fun a _ => by simp only [G.adj_comm]
            rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ _b ∈ Binact, 2 := Finset.sum_le_sum fun b hb => by
            have := (Finset.mem_filter.mp hb).2; omega
        _ = 2 * Binact.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset _ _))
    have hdiff_r : ((crossOn G A B).edgeFinset.card : ℝ) - (∑ a ∈ A, ((Z a).card : ℝ)) ≤
        2 * (B.card : ℝ) := by
      have h2 : (((crossOn G A B).edgeFinset.card - ∑ a ∈ A, (Z a).card : ℕ) : ℝ) ≤
          2 * (B.card : ℝ) := by exact_mod_cast hdiff_nat
      rw [Nat.cast_sub hle_nat, Nat.cast_sum] at h2; exact h2
    have hT_n : (n : ℝ) ≤ (η / 20) * T_r := by
      have hmul := mul_le_mul_of_nonneg_left hTge (show (0 : ℝ) ≤ η / 20 by positivity)
      have hsimp : (η / 20) * ((20 / η) * (n : ℝ)) = (n : ℝ) := by field_simp
      linarith
    linarith


/-- `EXACT.md` §5 large-`M` cost of dropping summands `p a` when the other endpoint `a'` misses `x`. -/
lemma large_M_drop_nonadj_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (p : Fin n → ℕ) (x : Fin n) :
    ∑ e ∈ (inducedOn G A).edgeFinset.filter (fun e => x ∉ e),
      Sym2.lift ⟨fun a a' =>
        (if ¬ G.Adj a' x then (p a : ℝ) else 0) + (if ¬ G.Adj a x then (p a' : ℝ) else 0),
        fun _ _ => add_comm _ _⟩ e ≤
      (missingDeg G A x : ℝ) * ∑ a ∈ A, (p a : ℝ) := by
  let EA := (inducedOn G A).edgeFinset
  let EA_nx := EA.filter (fun e => x ∉ e)
  let dropPair : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun a a' =>
      (if ¬ G.Adj a' x then (p a : ℝ) else 0) + (if ¬ G.Adj a x then (p a' : ℝ) else 0),
      fun _ _ => add_comm _ _⟩
  have hpw : ∀ e ∈ EA_nx, dropPair e =
      ∑ a ∈ A, (p a : ℝ) * (if ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ e = s(a, a') then (1 : ℝ) else 0) := by
    intro e he
    have heEA : e ∈ EA := (Finset.mem_filter.mp he).1
    have hxne : x ∉ e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := ((mem_inducedOn_edgeFinset G A u v).mp heEA).1.ne
      have huA : u ∈ A := ((mem_inducedOn_edgeFinset G A u v).mp heEA).2.1
      have hvA : v ∈ A := ((mem_inducedOn_edgeFinset G A u v).mp heEA).2.2
      have hux : u ≠ x := fun h => hxne (h ▸ Sym2.mem_mk_left u v)
      have hvx : v ≠ x := fun h => hxne (h ▸ Sym2.mem_mk_right u v)
      simp only [dropPair, Sym2.lift_mk]
      have hinner : ∀ a ∈ A,
          (p a : ℝ) * (if ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ s(u, v) = s(a, a') then (1 : ℝ) else 0) =
          (if a = u ∧ ¬ G.Adj v x then (p u : ℝ) else 0) +
          (if a = v ∧ ¬ G.Adj u x then (p v : ℝ) else 0) := by
        intro a _
        by_cases hau : a = u
        · subst hau
          have hne : ¬ (a = v ∧ ¬ G.Adj a x) := fun h => huv h.1
          simp only [hne, ↓reduceIte, add_zero, true_and]
          by_cases hnv : G.Adj v x
          · have hnex : ¬ ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ s(a, v) = s(a, a') := by
              rintro ⟨a', _, _, hna', heq⟩; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hna' (h2 ▸ hnv)
              · exact huv h2.symm
            simp only [hnv, not_true_eq_false, hnex, ↓reduceIte, mul_zero]
          · have hex : ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ s(a, v) = s(a, a') := ⟨v, hvA, hvx, hnv, rfl⟩
            simp only [hnv, not_false_eq_true, hex, ↓reduceIte, mul_one]
        · by_cases hav : a = v
          · subst hav
            have hne : ¬ (a = u ∧ ¬ G.Adj a x) := fun h => hau h.1
            simp only [hne, ↓reduceIte, zero_add, true_and]
            by_cases hnu : G.Adj u x
            · have hnex : ¬ ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ s(u, a) = s(a, a') := by
                rintro ⟨a', _, _, hna', heq⟩; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact huv h1
                · exact hna' (h1 ▸ hnu)
              simp only [hnu, not_true_eq_false, hnex, ↓reduceIte, mul_zero]
            · have hex : ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ s(u, a) = s(a, a') :=
                ⟨u, huA, hux, hnu, Sym2.eq_swap⟩
              simp only [hnu, not_false_eq_true, hex, ↓reduceIte, mul_one]
          · have hnex : ¬ ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ s(u, v) = s(a, a') := by
              rintro ⟨a', _, _, _, heq⟩; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hau h1.symm; exact hav h2.symm
            simp only [hau, hav, hnex, false_and, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have h1 : ∑ a ∈ A, (if a = u ∧ ¬ G.Adj v x then (p u : ℝ) else 0) =
          if ¬ G.Adj v x then (p u : ℝ) else 0 := by
        by_cases hnv : G.Adj v x <;> simp [hnv, huA]
      have h2 : ∑ a ∈ A, (if a = v ∧ ¬ G.Adj u x then (p v : ℝ) else 0) =
          if ¬ G.Adj u x then (p v : ℝ) else 0 := by
        by_cases hnu : G.Adj u x <;> simp [hnu, hvA]
      rw [h1, h2]
  rw [Finset.sum_congr rfl hpw, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum, mul_comm (missingDeg G A x : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : EA_nx.filter (fun e => ∃ a' ∈ A, a' ≠ x ∧ ¬ G.Adj a' x ∧ e = s(a, a')) ⊆
      ((A.erase x).filter (fun a' => ¬ G.Adj x a')).image (fun a' => s(a, a')) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨a', ha'A, ha'x, hna', rfl⟩
    exact Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨ha'x, ha'A⟩, fun h => hna' h.symm⟩, rfl⟩
  unfold missingDeg
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le


end RainbowSevenCycle
