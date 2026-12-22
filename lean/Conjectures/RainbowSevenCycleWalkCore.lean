import Conjectures.RainbowSevenCycleWalkClocks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core weighted-walk theorem and sharp scalar inversion (`WALKS.md` §§2.2–3)

Unconditional formalization of `WALKS.md` Sections 2.2, 2.3, and 3:
1. Section 3 scalar inversion (`scalar_density_inversion_bound`, `threshold_T_bound`,
   `strictMonoOn_densityFn`).
2. Section 2.3 quadratic sign preservation (`scalingPoly_neg_on_interval`).
3. Section 2.2 tight clique absorption (`absorb_tight_clique`).
4. Section 2.3 scaling induction (`core_inequality`) and Section 3 Weighted Walk Theorem
   (`selected_edges_onClosedSevenWalk`, `weighted_walk_theorem`).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Scalar inequalities and AM–GM inversion (`WALKS.md` §3) -/

/-- Exact identity `δ + 4T = u + 4T²/u²` when `T = (u/2)(u + √D)` and `D = δ - u + u²`. -/
lemma delta_add_four_T {δ u T : ℝ} (hu : 0 < u)
    (hD : 0 ≤ δ - u + u ^ 2)
    (hT : T = u / 2 * (u + Real.sqrt (δ - u + u ^ 2))) :
    δ + 4 * T = u + 4 * T ^ 2 / u ^ 2 := by
  have hsq : Real.sqrt (δ - u + u ^ 2) ^ 2 = δ - u + u ^ 2 := Real.sq_sqrt hD
  have h1 : 2 * T / u - u = Real.sqrt (δ - u + u ^ 2) := by
    rw [hT]; field_simp; ring
  have h2 : (2 * T / u - u) ^ 2 = δ - u + u ^ 2 := by rw [h1, hsq]
  have hu2 : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu)
  field_simp at h2 ⊢
  nlinarith

/-- AM–GM bound `u + 4T²/u² ≥ 3 T^{2/3}` for `u > 0`, `T ≥ 0` (`WALKS.md` §3). -/
lemma amgm_three_terms {u T : ℝ} (hu : 0 < u) (hT : 0 ≤ T) :
    3 * T ^ ((2 : ℝ) / 3) ≤ u + 4 * T ^ 2 / u ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp only [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0), mul_zero]
    positivity
  · set a : ℝ := u / 2
    set b : ℝ := 4 * T ^ 2 / u ^ 2
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    set x : ℝ := a ^ ((1 : ℝ) / 3)
    set y : ℝ := b ^ ((1 : ℝ) / 3)
    have hx : 0 < x := Real.rpow_pos_of_pos ha _
    have hy : 0 < y := Real.rpow_pos_of_pos hb _
    have hx3 : x ^ 3 = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]; norm_num
    have hy3 : y ^ 3 = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]; norm_num
    have hamgm : 3 * x ^ 2 * y ≤ 2 * x ^ 3 + y ^ 3 := by
      have hfac : 2 * x ^ 3 + y ^ 3 - 3 * x ^ 2 * y = (x - y) ^ 2 * (2 * x + y) := by ring
      nlinarith [sq_nonneg (x - y)]
    have hprod : x ^ 2 * y = T ^ ((2 : ℝ) / 3) := by
      have hmul : a ^ 2 * b = T ^ 2 := by dsimp only [a, b]; field_simp; ring
      have hlhs : (x ^ 2 * y) ^ 3 = T ^ 2 := by
        calc
          (x ^ 2 * y) ^ 3 = (x ^ 3) ^ 2 * y ^ 3 := by ring
          _ = a ^ 2 * b := by rw [hx3, hy3]
          _ = T ^ 2 := hmul
      have hrhs : (T ^ ((2 : ℝ) / 3)) ^ 3 = T ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]
        norm_num
      have hfac3 : (x ^ 2 * y - T ^ ((2 : ℝ) / 3)) *
          ((x ^ 2 * y) ^ 2 + (x ^ 2 * y) * T ^ ((2 : ℝ) / 3) + (T ^ ((2 : ℝ) / 3)) ^ 2) = 0 := by
        have hdiff : (x ^ 2 * y - T ^ ((2 : ℝ) / 3)) *
            ((x ^ 2 * y) ^ 2 + (x ^ 2 * y) * T ^ ((2 : ℝ) / 3) + (T ^ ((2 : ℝ) / 3)) ^ 2) =
            (x ^ 2 * y) ^ 3 - (T ^ ((2 : ℝ) / 3)) ^ 3 := by ring
        linarith
      have hpos3 : 0 < (x ^ 2 * y) ^ 2 + (x ^ 2 * y) * T ^ ((2 : ℝ) / 3) + (T ^ ((2 : ℝ) / 3)) ^ 2 := by
        have h1 : 0 < x ^ 2 * y := by positivity
        have h2 : 0 < T ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hTpos _
        positivity
      rcases mul_eq_zero.mp hfac3 with h0 | h0
      · linarith
      · linarith
    have hsum : 2 * x ^ 3 + y ^ 3 = u + 4 * T ^ 2 / u ^ 2 := by
      rw [hx3, hy3]; dsimp only [a, b]; ring
    linarith [hprod, hsum]

/-- Combined scalar bound `3 T^{2/3} - 4 T ≤ δ` (`WALKS.md` §3). -/
theorem scalar_density_inversion_bound {δ u T : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ)
    (hD : 0 ≤ δ - u + u ^ 2)
    (hT : T = u / 2 * (u + Real.sqrt (δ - u + u ^ 2))) :
    3 * T ^ ((2 : ℝ) / 3) - 4 * T ≤ δ := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [hT]; simp [hδ]
  · have hTnn : 0 ≤ T := by
      rw [hT]
      exact mul_nonneg (by positivity) (add_nonneg (le_of_lt hupos) (Real.sqrt_nonneg _))
    have h1 := delta_add_four_T hupos hD hT
    have h2 := amgm_three_terms hupos hTnn
    linarith

/-- The threshold estimate `T ≤ u/4 ≤ 1/8 - (1/4)√(Q - 1/4)` used in `PROOF.md` §2 (`WALKS.md` §3). -/
theorem threshold_T_bound {Q u T : ℝ} (hQ : 1 / 4 < Q) (hu0 : 0 ≤ u)
    (hu_le : u ≤ 1 / 2 - Real.sqrt (Q - 1 / 4))
    (_hD : 0 ≤ 1 / 2 - Q - u + u ^ 2)
    (hT : T = u / 2 * (u + Real.sqrt (1 / 2 - Q - u + u ^ 2))) :
    T ≤ u / 4 ∧ u / 4 ≤ 1 / 8 - (1 / 4) * Real.sqrt (Q - 1 / 4) := by
  have hsqrt_le : Real.sqrt (1 / 2 - Q - u + u ^ 2) ≤ 1 / 2 - u := by
    have h1 : 0 ≤ 1 / 2 - u := by
      have : 0 ≤ Real.sqrt (Q - 1 / 4) := Real.sqrt_nonneg _
      linarith
    rw [Real.sqrt_le_left h1]
    nlinarith
  constructor
  · rw [hT]; nlinarith
  · linarith

/-- The density inversion function `f(a) = 3 a^{2/3} - 4 a` is strictly increasing on `[0, 1/8]`. -/
theorem strictMonoOn_densityFn :
    StrictMonoOn (fun a : ℝ => 3 * a ^ ((2 : ℝ) / 3) - 4 * a) (Set.Icc 0 (1 / 8)) := by
  intro a ha b hb hab
  set x : ℝ := a ^ ((1 : ℝ) / 3)
  set y : ℝ := b ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg ha.1 _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hb.1 _
  have hxy : x < y := Real.rpow_lt_rpow ha.1 hab (by norm_num)
  have hy_le : y ≤ 1 / 2 := by
    have h1 : (1 / 8 : ℝ) ^ ((1 : ℝ) / 3) = 1 / 2 := by
      have : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc
      y ≤ (1 / 8 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hb.1 hb.2 (by norm_num)
      _ = 1 / 2 := h1
  have hx2 : a ^ ((2 : ℝ) / 3) = x ^ 2 := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.1]; norm_num
  have hy2 : b ^ ((2 : ℝ) / 3) = y ^ 2 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.1]; norm_num
  have hx3 : a = x ^ 3 := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.1]; norm_num
  have hy3 : b = y ^ 3 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.1]; norm_num
  dsimp only
  rw [hx2, hy2, hx3, hy3]
  have hid : (3 * y ^ 2 - 4 * y ^ 3) - (3 * x ^ 2 - 4 * x ^ 3) =
      (y - x) * ((1 - 2 * y) * (2 * y + x) + (1 - 2 * x) * (2 * x + y)) := by ring
  have hpos_factor : 0 < (1 - 2 * y) * (2 * y + x) + (1 - 2 * x) * (2 * x + y) := by
    have h1 : 0 ≤ (1 - 2 * y) * (2 * y + x) := by nlinarith
    have h2 : 0 < (1 - 2 * x) * (2 * x + y) := by nlinarith
    linarith
  nlinarith

/-! ## 2. Scaling quadratic argument (`WALKS.md` §2.3) -/

/-- The quadratic `P(t) = h - t*G + t²*b - 4*(R - t*b)² / u²` from `WALKS.md` §2.3. -/
noncomputable def scalingPoly (h G b R u t : ℝ) : ℝ :=
  h - t * G + t ^ 2 * b - 4 * (R - t * b) ^ 2 / u ^ 2

/-- `WALKS.md` §2.3: If `P(1) < 0` and the clock bounds `4 R² ≤ h u²` and `R² ≤ h b` hold,
then `P(t) < 0` for EVERY `t ∈ [1, R / b]` (both when `b ≥ u²/4` and when `b < u²/4`). -/
theorem scalingPoly_neg_on_interval {h G b R u : ℝ}
    (hu : 0 < u) (hb : 0 < b) (hR : b < R)
    (hclock1 : 4 * R ^ 2 ≤ h * u ^ 2)
    (hclock2 : R ^ 2 ≤ h * b)
    (hP1 : scalingPoly h G b R u 1 < 0) :
    ∀ t ∈ Set.Icc 1 (R / b), scalingPoly h G b R u t < 0 := by
  intro t ⟨ht1, htr⟩
  unfold scalingPoly at hP1 ⊢
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hP1' : u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2 < 0 := by
    have := mul_lt_mul_of_pos_right hP1 hu2
    have heq : (h - 1 * G + 1 ^ 2 * b - 4 * (R - 1 * b) ^ 2 / u ^ 2) * u ^ 2 =
        u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2 := by field_simp
    linarith
  suffices hgoal : u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2 < 0 by
    have heq : (h - t * G + t ^ 2 * b - 4 * (R - t * b) ^ 2 / u ^ 2) * u ^ 2 =
        u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2 := by field_simp
    nlinarith
  by_cases hcase : u ^ 2 ≤ 4 * b
  · have hid :
        (u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2)
        - t * (u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2)
        + (t - 1) * (u ^ 2 * h - 4 * R ^ 2)
        = t * (t - 1) * b * (u ^ 2 - 4 * b) := by ring
    have hnonpos : t * (t - 1) * b * (u ^ 2 - 4 * b) ≤ 0 := by
      have h1 : 0 ≤ t * (t - 1) * b :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hb)
      nlinarith
    nlinarith
  · have hG : 2 * R < G := by
      have h1 : b * (u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hb hP1'
      have h2 : u ^ 2 * R ^ 2 ≤ u ^ 2 * (h * b) :=
        mul_le_mul_of_nonneg_left hclock2 (le_of_lt hu2)
      have hid2 :
          (u ^ 2 * R ^ 2 + b ^ 2 * u ^ 2 - 4 * b * (R - b) ^ 2) - 2 * R * b * u ^ 2 =
          (R - b) ^ 2 * (u ^ 2 - 4 * b) := by ring
      have hpos3 : 0 ≤ (R - b) ^ 2 * (u ^ 2 - 4 * b) := by nlinarith [sq_nonneg (R - b)]
      have h3 : 2 * R * b * u ^ 2 < G * b * u ^ 2 := by nlinarith
      have hbu2 : 0 < b * u ^ 2 := mul_pos hb hu2
      nlinarith
    have hid3 :
        (u ^ 2 * (h - t * G + t ^ 2 * b) - 4 * (R - t * b) ^ 2)
        - (u ^ 2 * (h - G + b) - 4 * (R - b) ^ 2)
        = (t - 1) * (u ^ 2 * (2 * R - G) - (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b)) := by ring
    have htb : t * b ≤ R := (le_div_iff₀ hb).mp htr
    have hterm : u ^ 2 * (2 * R - G) - (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b) ≤ 0 := by
      have h1 : u ^ 2 * (2 * R - G) < 0 := by nlinarith
      have h2 : 0 ≤ (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b) := by nlinarith
      linarith
    have hdiff : (t - 1) * (u ^ 2 * (2 * R - G) - (u ^ 2 - 4 * b) * (2 * R - (t + 1) * b)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hterm
    linarith

/-! ## 3. Tight clique absorption (`WALKS.md` §2.2) -/

section CoreWalks

variable {V : Type*} [Fintype V]

/-- **Tight clique absorption (`WALKS.md` §2.2)**:
If `L` is a tight joint clique (`w(L) = m`), moving `X = L ∩ Bᶜ` into `B` (giving `B' = B ∪ X`)
preserves `D`, shrinks `u' = u - w(X)`, and satisfies `R' - b' ≥ R - b`. -/
theorem absorb_tight_clique (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ}
    {L : Finset V} (hLjc : IsJointClique G L) (hLm : setWeight w L = m) :
    let X := L ∩ Bᶜ
    let B' := B ∪ X
    let u := setWeight w Bᶜ
    let u' := setWeight w B'ᶜ
    let b := u ^ 2 / 2 - internalEdgeWeight G w Bᶜ
    let b' := u' ^ 2 / 2 - internalEdgeWeight G w B'ᶜ
    minCliqueLoss G w B m - b ≤ minCliqueLoss G w B' m - b' := by
  intro X B' u u' b b'
  have hdisj_BX : Disjoint B X :=
    Finset.disjoint_left.mpr fun v hvB hvX => Finset.mem_compl.mp (Finset.mem_inter.mp hvX).2 hvB
  have hX_sub_Bc : X ⊆ Bᶜ := Finset.inter_subset_right
  have hBc'_eq : B'ᶜ = Bᶜ \ X := by
    ext v; simp only [B', X, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hL_sub_B' : L ⊆ B' := by
    intro v hvL; rw [Finset.mem_union]
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · exact Or.inr (Finset.mem_inter.mpr ⟨hvL, Finset.mem_compl.mpr hvB⟩)
  have hzero_nonadj : ∀ j ∈ B'ᶜ, (∃ i ∈ X, ¬ (gammaGraph G).Adj i j) →
      excessDeg G w B' m j = 0 := by
    intro j hj ⟨i, hiX, hnot⟩
    have hiL : i ∈ L := (Finset.mem_inter.mp hiX).1
    have hij : i ≠ j := by
      intro heq; subst heq
      exact Finset.mem_compl.mp hj (Finset.mem_union_right B hiX)
    have hnoL : Disjoint (G.neighborFinset j ∩ B') L := by
      rw [Finset.disjoint_left]; intro y hy hyL
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨z, hiz, hzy⟩ := (hLjc i hiL y hyL).1
      exact hnot ⟨hij, Or.inr ⟨z, y, hiz, hzy, hy.1.symm⟩⟩
    have hsub : G.neighborFinset j ∩ B' ⊆ B' \ L :=
      Finset.subset_sdiff.mpr ⟨Finset.inter_subset_right, hnoL⟩
    have hdeg_le : degInto G w B' j ≤ setWeight w B' - m := by
      have h1 : degInto G w B' j ≤ setWeight w (B' \ L) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
      have h2 : setWeight w (B' \ L) + setWeight w L = setWeight w B' :=
        Finset.sum_sdiff hL_sub_B'
      linarith [hLm]
    unfold excessDeg; exact max_eq_right (by linarith)
  obtain ⟨C', hC'sub, hC'clq, hC'min⟩ := exists_minCliqueLoss G w B' m
  let C'' : Finset V := C'.filter (fun j => 0 < excessDeg G w B' m j)
  have hC''_sub : C'' ⊆ B'ᶜ := (Finset.filter_subset _ _).trans hC'sub
  have hC_sub : C'' ∪ X ⊆ Bᶜ :=
    Finset.union_subset (hC''_sub.trans (by rw [hBc'_eq]; exact Finset.sdiff_subset)) hX_sub_Bc
  have hC_clq : (gammaGraph G).IsClique ((C'' ∪ X : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at ha hb
    rcases ha with haC | haX <;> rcases hb with hbC | hbX
    · exact hC'clq (Finset.filter_subset _ _ haC) (Finset.filter_subset _ _ hbC) hab
    · by_contra hnot
      have ha_pos : 0 < excessDeg G w B' m a := (Finset.mem_filter.mp haC).2
      have ha0 := hzero_nonadj a (hC''_sub haC) ⟨b, hbX, fun hadj => hnot hadj.symm⟩
      linarith
    · by_contra hnot
      have hb_pos : 0 < excessDeg G w B' m b := (Finset.mem_filter.mp hbC).2
      have hb0 := hzero_nonadj b (hC''_sub hbC) ⟨a, haX, hnot⟩
      linarith
    · exact ⟨hab, Or.inl (hLjc a (Finset.mem_inter.mp haX).1 b (Finset.mem_inter.mp hbX).1).1⟩
  have hR_le : minCliqueLoss G w B m ≤ ∑ j ∈ Bᶜ \ (C'' ∪ X), demand G w B m j :=
    minCliqueLoss_le G w B m hC_sub hC_clq
  have hR'_eq : minCliqueLoss G w B' m = ∑ j ∈ B'ᶜ \ C'', demand G w B' m j := by
    rw [← hC'min]
    have hsplit : B'ᶜ \ C'' = (B'ᶜ \ C') ∪ (C' \ C'') := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
      have hsub := Finset.filter_subset (fun j => 0 < excessDeg G w B' m j) C'
      constructor
      · intro ⟨hjB, hjnot⟩
        by_cases hjC : j ∈ C'
        · exact Or.inr ⟨hjC, hjnot⟩
        · exact Or.inl ⟨hjB, hjC⟩
      · rintro (⟨hjB, hjC⟩ | ⟨hjC, hjnot⟩)
        · exact ⟨hjB, fun h => hjC (hsub h)⟩
        · exact ⟨hC'sub hjC, hjnot⟩
    have hdisj : Disjoint (B'ᶜ \ C') (C' \ C'') :=
      Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hsplit, Finset.sum_union hdisj]
    have h0 : ∑ j ∈ C' \ C'', demand G w B' m j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      rw [Finset.mem_sdiff] at hj
      have hng : ¬ 0 < excessDeg G w B' m j := fun hg => hj.2 (Finset.mem_filter.mpr ⟨hj.1, hg⟩)
      have hg0 : excessDeg G w B' m j = 0 := le_antisymm (not_lt.mp hng) (le_max_right _ _)
      simp [demand, hg0]
    linarith
  have hdiff_set : Bᶜ \ (C'' ∪ X) = B'ᶜ \ C'' := by
    rw [hBc'_eq]; ext j; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hpt_drop : ∀ j ∈ B'ᶜ,
      excessDeg G w B m j - excessDeg G w B' m j ≤ setWeight w X - degInto G w X j := by
    intro j _
    have hdB' : degInto G w B' j = degInto G w B j + degInto G w X j := by
      unfold degInto
      have hunion : G.neighborFinset j ∩ B' = (G.neighborFinset j ∩ B) ∪ (G.neighborFinset j ∩ X) := by
        ext v; simp [B', Finset.mem_inter, Finset.mem_union, and_or_left]
      have hdj : Disjoint (G.neighborFinset j ∩ B) (G.neighborFinset j ∩ X) :=
        hdisj_BX.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hunion, Finset.sum_union hdj]
    have hwB' : setWeight w B' = setWeight w B + setWeight w X := Finset.sum_union hdisj_BX
    have hX_ge : degInto G w X j ≤ setWeight w X :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun v _ _ => hw v)
    unfold excessDeg; rw [hdB', hwB']
    have := le_max_left (degInto G w B j + degInto G w X j - (setWeight w B + setWeight w X - m)) 0
    have := le_max_right (degInto G w B j + degInto G w X j - (setWeight w B + setWeight w X - m)) 0
    rcases le_total (degInto G w B j - (setWeight w B - m)) 0 with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1]; linarith
  have hR_drop : minCliqueLoss G w B m - minCliqueLoss G w B' m ≤
      ∑ j ∈ B'ᶜ, w j * (setWeight w X - degInto G w X j) := by
    rw [hR'_eq]
    calc
      minCliqueLoss G w B m - ∑ j ∈ B'ᶜ \ C'', demand G w B' m j
          ≤ (∑ j ∈ B'ᶜ \ C'', demand G w B m j) - ∑ j ∈ B'ᶜ \ C'', demand G w B' m j := by
            rw [← hdiff_set]; linarith
      _ = ∑ j ∈ B'ᶜ \ C'', w j * (excessDeg G w B m j - excessDeg G w B' m j) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; unfold demand; ring
      _ ≤ ∑ j ∈ B'ᶜ \ C'', w j * (setWeight w X - degInto G w X j) :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (hpt_drop j (Finset.mem_sdiff.mp hj).1) (hw j)
      _ ≤ ∑ j ∈ B'ᶜ, w j * (setWeight w X - degInto G w X j) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ =>
              mul_nonneg (hw j) (sub_nonneg.mpr
                (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun v _ _ => hw v)))
  have hb_drop : ∑ j ∈ B'ᶜ, w j * (setWeight w X - degInto G w X j) ≤ b - b' := by
    let wF := restrictWeight w Bᶜ
    have hQF_part := edgeWeight_partition G wF X
    have hQX : internalEdgeWeight G wF X = internalEdgeWeight G w X := by
      unfold internalEdgeWeight; congr 1; ext v
      simp only [restrictWeight, wF]
      by_cases hvX : v ∈ X
      · simp only [hvX, hX_sub_Bc hvX, ↓reduceIte]
      · simp only [hvX, ↓reduceIte]
    have hQF' : internalEdgeWeight G wF Xᶜ = internalEdgeWeight G w B'ᶜ := by
      unfold internalEdgeWeight; congr 1; ext v
      simp only [restrictWeight, wF]
      rw [hBc'_eq]
      by_cases hv : v ∈ Bᶜ \ X
      · rw [Finset.mem_sdiff] at hv
        simp only [Finset.mem_compl.mpr hv.2, hv.1, Finset.mem_sdiff.mpr hv, ↓reduceIte]
      · simp only [hv, ↓reduceIte]
        by_cases hvX : v ∈ X
        · simp only [show v ∉ Xᶜ from fun h => Finset.mem_compl.mp h hvX, ↓reduceIte]
        · have hvBc : v ∉ Bᶜ := fun h => hv (Finset.mem_sdiff.mpr ⟨h, hvX⟩)
          simp only [Finset.mem_compl.mpr hvX, hvBc, ↓reduceIte]
    have hcross : ∑ j ∈ Xᶜ, wF j * degInto G wF X j = ∑ j ∈ B'ᶜ, w j * degInto G w X j := by
      have hdeg_eq : ∀ j : V, degInto G wF X j = degInto G w X j := by
        intro j; unfold degInto wF restrictWeight
        apply Finset.sum_congr rfl; intro v hv
        simp only [hX_sub_Bc (Finset.mem_inter.mp hv).2, ↓reduceIte]
      simp_rw [hdeg_eq]
      have hrew : ∑ j ∈ Xᶜ, wF j * degInto G w X j =
          ∑ j ∈ Xᶜ.filter (fun j => j ∈ Bᶜ), w j * degInto G w X j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [wF, restrictWeight]; split_ifs <;> ring
      rw [hrew]; congr 1; rw [hBc'_eq]; ext j; simp [Finset.mem_filter, Finset.mem_sdiff, and_comm]
    have hQX_le : internalEdgeWeight G w X ≤ setWeight w X ^ 2 / 2 := by
      let wX := restrictWeight w X
      have hwX : ∀ i, 0 ≤ wX i := fun i => by dsimp only [wX, restrictWeight]; split_ifs; exact hw i; exact le_rfl
      have h2 := two_mul_edgeWeight_le G hwX
      have hsumX : ∑ i : V, wX i = setWeight w X := by
        dsimp only [wX, restrictWeight, setWeight]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsq : 0 ≤ ∑ i : V, (wX i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [hsumX] at h2
      dsimp only [internalEdgeWeight]; linarith
    have hu_split : u = u' + setWeight w X := by
      dsimp only [u, u', setWeight]; rw [hBc'_eq]; exact (Finset.sum_sdiff hX_sub_Bc).symm
    have hsum_lin : ∑ j ∈ B'ᶜ, w j * (setWeight w X - degInto G w X j) =
        u' * setWeight w X - ∑ j ∈ B'ᶜ, w j * degInto G w X j := by
      have hpt : ∀ j : V, w j * (setWeight w X - degInto G w X j) =
          w j * setWeight w X - w j * degInto G w X j := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    have hu_sq : u ^ 2 / 2 - u' ^ 2 / 2 = u' * setWeight w X + setWeight w X ^ 2 / 2 := by
      rw [hu_split]; ring
    dsimp only [b, b', internalEdgeWeight] at *
    rw [hQF_part, hQX, hQF', hcross]
    linarith [hu_sq, hQX_le, hsum_lin]
  linarith

/-! ## 4. Core inequality (`WALKS.md` §2.3) and Weighted Walk Theorem (`WALKS.md` §3) -/

/-- **Core inequality (`WALKS.md` §2)**:
For any core `B : Finset V` with `m ≤ w(B)` (`m > 0`) bounding every joint clique's weight,
`R - b ≤ (u / 2) * √D` where `D = (m² + (f + u)²) / 2 - Q`. -/
theorem core_inequality (G : SimpleGraph V) :
    ∀ (k : ℕ) (w : V → ℝ) (B : Finset V) (m : ℝ),
      (∀ i, 0 ≤ w i) → 0 < m → m ≤ setWeight w B →
      (∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m) →
      (Bᶜ.filter (fun i => 0 < w i)).card ≤ k →
      let f := setWeight w B - m
      let u := setWeight w Bᶜ
      let b := u ^ 2 / 2 - internalEdgeWeight G w Bᶜ
      let D := (m ^ 2 + (f + u) ^ 2) / 2 - edgeWeight G w
      minCliqueLoss G w B m - b ≤ u / 2 * Real.sqrt D := by
  intro k
  induction k with
  | zero =>
      intro w B m hw _ _ _ hcard f u b D
      have hw0 : ∀ i ∈ Bᶜ, w i = 0 := by
        intro i hi; by_contra hne
        have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hne)
        have hmem : i ∈ Bᶜ.filter (fun j => 0 < w j) := Finset.mem_filter.mpr ⟨hi, hpos⟩
        have h1 : 0 < (Bᶜ.filter (fun j => 0 < w j)).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hu0 : u = 0 := Finset.sum_eq_zero hw0
      have hb0 : b = 0 := by
        have hQF0 : internalEdgeWeight G w Bᶜ = 0 := by
          unfold internalEdgeWeight edgeWeight restrictWeight
          have hzero : ∀ i : V, ∑ j ∈ G.neighborFinset i,
              (if i ∈ Bᶜ then w i else 0) * (if j ∈ Bᶜ then w j else 0) = 0 := by
            intro i; apply Finset.sum_eq_zero; intro j _
            by_cases h1 : i ∈ Bᶜ
            · simp [h1, hw0 i h1]
            · simp [h1]
          simp_rw [hzero]; simp
        dsimp only [b]; rw [hu0, hQF0]; ring
      have hR0 : minCliqueLoss G w B m = 0 := by
        have hle := minCliqueLoss_le G w B m (C := ∅) (Finset.empty_subset _) (by simp)
        have h0 : ∑ i ∈ Bᶜ \ ∅, demand G w B m i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [Finset.sdiff_empty] at hi; simp [demand, hw0 i hi]
        linarith [minCliqueLoss_nonneg G hw B m]
      rw [hR0, hb0, hu0]; norm_num
  | succ k ih =>
      intro w B m hw hm hmB hcap hcard f u b D
      by_contra hviol
      push Not at hviol
      have hW_eq : ∑ i : V, w i = setWeight w B + u := by
        dsimp only [u, setWeight]
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hu_nn : 0 ≤ u := Finset.sum_nonneg fun i _ => hw i
      have hD_nn : 0 ≤ D := by
        have hbound := joint_clique_edge_bound G hw hm (by linarith [hW_eq, hmB, hu_nn]) hcap
        have heq : ∑ i : V, w i - m = f + u := by dsimp only [f]; linarith
        rw [heq] at hbound; dsimp only [D]; linarith
      have hR_gt_b : b < minCliqueLoss G w B m := by
        have : 0 ≤ u / 2 * Real.sqrt D := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      have hu_pos : 0 < u := by
        by_contra hle; push Not at hle
        have hu0 : u = 0 := le_antisymm hle hu_nn
        have hw0 : ∀ i ∈ Bᶜ, w i = 0 := fun i hi => by
          have hle' : w i ≤ u := Finset.single_le_sum (fun j _ => hw j) hi
          linarith [hw i]
        have hcard0 : (Bᶜ.filter (fun i => 0 < w i)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi; linarith [hw0 i hi]
        have hih0 := ih w B m hw hm hmB hcap (by omega)
        dsimp only at hih0
        dsimp only [f, u, b, D] at hviol
        linarith
      have hb_pos : 0 < b := by
        let wF := restrictWeight w Bᶜ
        have hwF : ∀ i, 0 ≤ wF i := fun i => by dsimp only [wF, restrictWeight]; split_ifs; exact hw i; exact le_rfl
        have hsumF : ∑ i : V, wF i = u := by
          dsimp only [wF, restrictWeight, u, setWeight]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have h2Q := two_mul_edgeWeight_le G hwF
        rw [hsumF] at h2Q
        obtain ⟨i₀, hi₀Bc, hi₀pos⟩ : ∃ i₀ ∈ Bᶜ, 0 < w i₀ := by
          by_contra hnone; push Not at hnone
          have : u ≤ 0 := Finset.sum_nonpos hnone
          linarith
        have hsq_pos : 0 < ∑ i : V, (wF i) ^ 2 := by
          have h1 : (wF i₀) ^ 2 ≤ ∑ i : V, (wF i) ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg (wF i)) (Finset.mem_univ i₀)
          have h2 : 0 < (wF i₀) ^ 2 := by simp only [wF, restrictWeight, hi₀Bc, ↓reduceIte]; positivity
          linarith
        dsimp only [b, internalEdgeWeight]; linarith
      have habsorb_close : ∀ (w₁ : V → ℝ),
          (∀ i, 0 ≤ w₁ i) → m ≤ setWeight w₁ B →
          (∀ K : Finset V, IsJointClique G K → setWeight w₁ K ≤ m) →
          (Bᶜ.filter (fun i => 0 < w₁ i)).card ≤ k + 1 →
          (let f₁ := setWeight w₁ B - m
           let u₁ := setWeight w₁ Bᶜ
           let b₁ := u₁ ^ 2 / 2 - internalEdgeWeight G w₁ Bᶜ
           let D₁ := (m ^ 2 + (f₁ + u₁) ^ 2) / 2 - edgeWeight G w₁
           u₁ / 2 * Real.sqrt D₁ < minCliqueLoss G w₁ B m - b₁) →
          (∃ L : Finset V, IsJointClique G L ∧ setWeight w₁ L = m ∧ 0 < setWeight w₁ (L ∩ Bᶜ)) →
          False := by
        intro w₁ hw₁ hmB₁ hcap₁ hcard₁ hviol₁ ⟨L, hLjc, hLm, hLXpos⟩
        let X := L ∩ Bᶜ
        let B' := B ∪ X
        have hmB' : m ≤ setWeight w₁ B' :=
          le_trans hmB₁ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hw₁ i))
        obtain ⟨i₀, hi₀X, hi₀pos⟩ : ∃ i₀ ∈ X, 0 < w₁ i₀ := by
          by_contra hnone; push Not at hnone
          have : setWeight w₁ X ≤ 0 := Finset.sum_nonpos hnone
          linarith
        have hssub : B'ᶜ.filter (fun i => 0 < w₁ i) ⊂ Bᶜ.filter (fun i => 0 < w₁ i) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter, Finset.mem_compl] at hi ⊢
            exact ⟨fun h => hi.1 (Finset.mem_union_left X h), hi.2⟩
          · have hi₀_in : i₀ ∈ Bᶜ.filter (fun i => 0 < w₁ i) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi₀X).2, hi₀pos⟩
            have hi₀_in' : i₀ ∈ B'ᶜ.filter (fun i => 0 < w₁ i) := heq ▸ hi₀_in
            exact Finset.mem_compl.mp (Finset.mem_filter.mp hi₀_in').1 (Finset.mem_union_right B hi₀X)
        have hcard' : (B'ᶜ.filter (fun i => 0 < w₁ i)).card ≤ k := by
          have := Finset.card_lt_card hssub; omega
        have hIH := ih w₁ B' m hw₁ hm hmB' hcap₁ hcard'
        have habs := absorb_tight_clique G hw₁ (B := B) hLjc hLm
        have hsum_eq : (setWeight w₁ B' - m) + setWeight w₁ B'ᶜ =
            (setWeight w₁ B - m) + setWeight w₁ Bᶜ := by
          have h1 : setWeight w₁ B' + setWeight w₁ B'ᶜ = ∑ i : V, w₁ i := by
            unfold setWeight; rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
          have h2 : setWeight w₁ B + setWeight w₁ Bᶜ = ∑ i : V, w₁ i := by
            unfold setWeight; rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
          linarith
        have hu'_le : setWeight w₁ B'ᶜ ≤ setWeight w₁ Bᶜ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw₁ i)
          intro i hi; rw [Finset.mem_compl] at hi ⊢; exact fun h => hi (Finset.mem_union_left X h)
        have hsqrt_nn : 0 ≤ Real.sqrt ((m ^ 2 + (setWeight w₁ B - m + setWeight w₁ Bᶜ) ^ 2) / 2 - edgeWeight G w₁) :=
          Real.sqrt_nonneg _
        dsimp only at hIH habs hviol₁
        rw [hsum_eq] at hIH
        nlinarith
      by_cases htight_now : ∃ L : Finset V, IsJointClique G L ∧ setWeight w L = m ∧ 0 < setWeight w (L ∩ Bᶜ)
      · exact habsorb_close w hw hmB hcap hcard hviol htight_now
      · let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
        let Gsigned := ∑ i ∈ Bᶜ, w i * (degInto G w B i - f)
        let R := minCliqueLoss G w B m
        have hD_eq : D = h - Gsigned + b := defect_decomposition G w B m
        have hclocks := clock_bounds G hw hm hmB hcap
        have hP1 : scalingPoly h Gsigned b R u 1 < 0 := by
          unfold scalingPoly
          have h1 : 4 * (R - b) ^ 2 / u ^ 2 > D := by
            have hsq : (u / 2 * Real.sqrt D) ^ 2 < (R - b) ^ 2 :=
              sq_lt_sq' (by linarith [mul_nonneg (by linarith : 0 ≤ u / 2) (Real.sqrt_nonneg D)]) hviol
            rw [mul_pow, Real.sq_sqrt hD_nn] at hsq
            rw [gt_iff_lt, lt_div_iff₀ (sq_pos_of_pos hu_pos)]
            linarith
          have h2 : h - 1 * Gsigned + 1 ^ 2 * b = D := by linarith [hD_eq]
          rw [h2, one_mul]; linarith
        let Sjc : Finset (Finset V) :=
          Finset.univ.filter (fun L : Finset V => IsJointClique G L ∧ 0 < setWeight w (L ∩ Bᶜ))
        let tOf : Finset V → ℝ := fun L => (m - setWeight w (L ∩ B)) / setWeight w (L ∩ Bᶜ)
        have htOf_gt1 : ∀ L ∈ Sjc, 1 < tOf L := by
          intro L hL; rw [Finset.mem_filter] at hL
          have hLsplit : setWeight w L = setWeight w (L ∩ B) + setWeight w (L ∩ Bᶜ) := by
            unfold setWeight
            rw [← Finset.sum_union (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right)]
            congr 1; ext v; by_cases hv : v ∈ B <;> simp [Finset.mem_union, Finset.mem_inter, hv]
          have hLlt : setWeight w L < m := by
            rcases eq_or_lt_of_le (hcap L hL.2.1) with heq | hlt
            · exact absurd ⟨L, hL.2.1, heq, hL.2.2⟩ htight_now
            · exact hlt
          dsimp only [tOf]; rw [one_lt_div hL.2.2]; linarith
        let t_scale : ℝ := if hS : Sjc.Nonempty then min (R / b) (Sjc.inf' hS tOf) else R / b
        have ht_gt1 : 1 < t_scale := by
          dsimp only [t_scale]
          split_ifs with hS
          · exact lt_min ((one_lt_div hb_pos).mpr hR_gt_b) (by rw [Finset.lt_inf'_iff]; exact htOf_gt1)
          · exact (one_lt_div hb_pos).mpr hR_gt_b
        have ht_le_Rb : t_scale ≤ R / b := by
          dsimp only [t_scale]; split_ifs; exact min_le_left _ _; exact le_rfl
        have ht_pos : 0 < t_scale := by linarith
        let w₁ : V → ℝ := fun i => if i ∈ B then w i else t_scale * w i
        have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i => by
          dsimp only [w₁]; split_ifs; exact hw i; exact mul_nonneg (le_of_lt ht_pos) (hw i)
        have hw₁_B : setWeight w₁ B = setWeight w B := by
          unfold setWeight w₁; apply Finset.sum_congr rfl; intro i hi; simp only [hi, ↓reduceIte]
        have hw₁_Bc : setWeight w₁ Bᶜ = t_scale * u := by
          dsimp only [u]; unfold setWeight w₁; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i hi
          simp only [Finset.mem_compl.mp hi, ↓reduceIte]
        have hcap₁ : ∀ L : Finset V, IsJointClique G L → setWeight w₁ L ≤ m := by
          intro L hLjc
          have hLsplit : setWeight w₁ L = setWeight w (L ∩ B) + t_scale * setWeight w (L ∩ Bᶜ) := by
            have hpart : L = (L ∩ B) ∪ (L ∩ Bᶜ) := by ext v; by_cases hv : v ∈ B <;> simp [Finset.mem_union, Finset.mem_inter, hv]
            have hdj : Disjoint (L ∩ B) (L ∩ Bᶜ) :=
              disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right
            calc
              setWeight w₁ L = ∑ v ∈ (L ∩ B) ∪ (L ∩ Bᶜ), w₁ v := by unfold setWeight; rw [← hpart]
              _ = (∑ v ∈ L ∩ B, w₁ v) + ∑ v ∈ L ∩ Bᶜ, w₁ v := Finset.sum_union hdj
              _ = setWeight w (L ∩ B) + t_scale * setWeight w (L ∩ Bᶜ) := by
                unfold setWeight; rw [Finset.mul_sum]
                congr 1
                · apply Finset.sum_congr rfl; intro v hv; dsimp only [w₁]; simp only [(Finset.mem_inter.mp hv).2, ↓reduceIte]
                · apply Finset.sum_congr rfl; intro v hv
                  dsimp only [w₁]; simp only [Finset.mem_compl.mp (Finset.mem_inter.mp hv).2, ↓reduceIte]
          rw [hLsplit]
          by_cases hpos : 0 < setWeight w (L ∩ Bᶜ)
          · have hLS : L ∈ Sjc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLjc, hpos⟩
            have hle_t : t_scale ≤ tOf L := by
              dsimp only [t_scale]
              have hSne : Sjc.Nonempty := ⟨L, hLS⟩
              simp only [hSne, ↓reduceDIte]
              exact le_trans (min_le_right _ _) (Finset.inf'_le tOf hLS)
            have h1 := (le_div_iff₀ hpos).mp hle_t; linarith
          · have h0 : setWeight w (L ∩ Bᶜ) = 0 :=
              le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun v _ => hw v)
            have hleB : setWeight w (L ∩ B) ≤ setWeight w L :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun v _ _ => hw v)
            rw [h0, mul_zero, add_zero]
            exact le_trans hleB (hcap L hLjc)
        have hQB₁ : internalEdgeWeight G w₁ B = internalEdgeWeight G w B := by
          unfold internalEdgeWeight; congr 1; ext i; dsimp only [restrictWeight, w₁]
          split_ifs with h1 <;> rfl
        have hQF₁ : internalEdgeWeight G w₁ Bᶜ = t_scale ^ 2 * internalEdgeWeight G w Bᶜ := by
          unfold internalEdgeWeight edgeWeight restrictWeight w₁
          have hpt : ∀ i : V, ∑ j ∈ G.neighborFinset i,
              (if i ∈ Bᶜ then (if i ∈ B then w i else t_scale * w i) else 0) *
              (if j ∈ Bᶜ then (if j ∈ B then w j else t_scale * w j) else 0) =
              t_scale ^ 2 * ∑ j ∈ G.neighborFinset i,
                (if i ∈ Bᶜ then w i else 0) * (if j ∈ Bᶜ then w j else 0) := by
            intro i; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
            by_cases hi : i ∈ Bᶜ <;> by_cases hj : j ∈ Bᶜ
            · simp only [hi, hj, Finset.mem_compl.mp hi, Finset.mem_compl.mp hj, ↓reduceIte]; ring
            · simp only [hi, hj, ↓reduceIte]; ring
            · simp only [hi, ↓reduceIte]; ring
            · simp only [hi, ↓reduceIte]; ring
          simp_rw [hpt, ← Finset.mul_sum]; ring
        have hdegB₁ : ∀ i : V, degInto G w₁ B i = degInto G w B i := by
          intro i; unfold degInto w₁; apply Finset.sum_congr rfl; intro j hj
          simp only [(Finset.mem_inter.mp hj).2, ↓reduceIte]
        have hGs₁ : ∑ i ∈ Bᶜ, w₁ i * (degInto G w₁ B i - (setWeight w₁ B - m)) = t_scale * Gsigned := by
          dsimp only [Gsigned, f]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i hi
          rw [hdegB₁ i, hw₁_B]; dsimp only [w₁]; simp only [Finset.mem_compl.mp hi, ↓reduceIte]; ring
        have hD₁_eq : (m ^ 2 + (setWeight w₁ B - m + setWeight w₁ Bᶜ) ^ 2) / 2 - edgeWeight G w₁ =
            h - t_scale * Gsigned + t_scale ^ 2 * b := by
          have hd := defect_decomposition G w₁ B m
          dsimp only at hd
          rw [hd, hGs₁, hw₁_B, hw₁_Bc, hQB₁, hQF₁]
          dsimp only [h, b, f]; ring
        have hR₁_eq : minCliqueLoss G w₁ B m = t_scale * R := by
          have hdem : ∀ i ∈ Bᶜ, demand G w₁ B m i = t_scale * demand G w B m i := by
            intro i hi; unfold demand excessDeg
            rw [hdegB₁ i, hw₁_B]; dsimp only [w₁]; simp only [Finset.mem_compl.mp hi, ↓reduceIte]; ring
          apply le_antisymm
          · obtain ⟨C, hCsub, hCclq, hCmin⟩ := exists_minCliqueLoss G w B m
            have hle := minCliqueLoss_le G w₁ B m hCsub hCclq
            have hsum : ∑ i ∈ Bᶜ \ C, demand G w₁ B m i = t_scale * ∑ i ∈ Bᶜ \ C, demand G w B m i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
              exact hdem i (Finset.mem_sdiff.mp hi).1
            rw [hCmin] at hsum; dsimp only [R]; linarith
          · obtain ⟨C, hCsub, hCclq, hCmin⟩ := exists_minCliqueLoss G w₁ B m
            have hle := minCliqueLoss_le G w B m hCsub hCclq
            have hsum : ∑ i ∈ Bᶜ \ C, demand G w₁ B m i = t_scale * ∑ i ∈ Bᶜ \ C, demand G w B m i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
              exact hdem i (Finset.mem_sdiff.mp hi).1
            have hmul_le := mul_le_mul_of_nonneg_left hle (le_of_lt ht_pos)
            dsimp only [R]; linarith
        have hPt_neg : scalingPoly h Gsigned b R u t_scale < 0 :=
          scalingPoly_neg_on_interval hu_pos hb_pos hR_gt_b hclocks.2.1 hclocks.2.2 hP1
            t_scale ⟨le_of_lt ht_gt1, ht_le_Rb⟩
        have hD₁_nn : 0 ≤ h - t_scale * Gsigned + t_scale ^ 2 * b := by
          rw [← hD₁_eq]
          have hW₁_eq : ∑ i : V, w₁ i = setWeight w₁ B + setWeight w₁ Bᶜ := by
            unfold setWeight; rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
          have hw₁_Bc_nn : 0 ≤ setWeight w₁ Bᶜ := Finset.sum_nonneg fun i _ => hw₁_nn i
          have hbound := joint_clique_edge_bound G hw₁_nn hm
            (by linarith [hW₁_eq, hw₁_B, hmB, hw₁_Bc_nn]) hcap₁
          rw [hW₁_eq] at hbound
          have heq : setWeight w₁ B + setWeight w₁ Bᶜ - m = setWeight w₁ B - m + setWeight w₁ Bᶜ := by ring
          rw [heq] at hbound; linarith
        have ht_lt_Rb : t_scale < R / b := by
          rcases eq_or_lt_of_le ht_le_Rb with heq | hlt
          · exfalso
            have hzero : R - t_scale * b = 0 := by rw [heq]; field_simp; ring
            have h00 : 4 * (R - t_scale * b) ^ 2 / u ^ 2 = 0 := by rw [hzero]; simp
            unfold scalingPoly at hPt_neg; linarith
          · exact hlt
        have hSjc_ne : Sjc.Nonempty := by
          by_contra hemp
          dsimp only [t_scale] at ht_lt_Rb
          simp only [hemp, ↓reduceDIte] at ht_lt_Rb
          exact lt_irrefl _ ht_lt_Rb
        obtain ⟨L, hLS, hLmin⟩ := Finset.exists_mem_eq_inf' hSjc_ne tOf
        have ht_eq_L : t_scale = tOf L := by
          dsimp only [t_scale]; simp only [hSjc_ne, ↓reduceDIte, hLmin]
          exact min_eq_right (le_of_lt (by
            have h1 : min (R / b) (tOf L) < R / b := by
              simpa [t_scale, hSjc_ne, hLmin] using ht_lt_Rb
            by_contra hge; push Not at hge
            rw [min_eq_left hge] at h1; exact lt_irrefl _ h1))
        have hLjc : IsJointClique G L := (Finset.mem_filter.mp hLS).2.1
        have hLXpos_w : 0 < setWeight w (L ∩ Bᶜ) := (Finset.mem_filter.mp hLS).2.2
        have hLm₁ : setWeight w₁ L = m := by
          have hpart : L = (L ∩ B) ∪ (L ∩ Bᶜ) := by ext v; by_cases hv : v ∈ B <;> simp [Finset.mem_union, Finset.mem_inter, hv]
          have hdj : Disjoint (L ∩ B) (L ∩ Bᶜ) :=
            disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right
          unfold setWeight; rw [hpart, Finset.sum_union hdj]
          have h1 : ∑ v ∈ L ∩ B, w₁ v = setWeight w (L ∩ B) := by
            unfold setWeight w₁; apply Finset.sum_congr rfl; intro v hv
            simp only [(Finset.mem_inter.mp hv).2, ↓reduceIte]
          have h2 : ∑ v ∈ L ∩ Bᶜ, w₁ v = t_scale * setWeight w (L ∩ Bᶜ) := by
            unfold setWeight w₁; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v hv
            simp only [Finset.mem_compl.mp (Finset.mem_inter.mp hv).2, ↓reduceIte]
          rw [h1, h2, ht_eq_L]; dsimp only [tOf]
          have hne : setWeight w (L ∩ Bᶜ) ≠ 0 := ne_of_gt hLXpos_w
          field_simp; ring
        have hLXpos₁ : 0 < setWeight w₁ (L ∩ Bᶜ) := by
          have h2 : setWeight w₁ (L ∩ Bᶜ) = t_scale * setWeight w (L ∩ Bᶜ) := by
            unfold setWeight w₁; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v hv
            simp only [Finset.mem_compl.mp (Finset.mem_inter.mp hv).2, ↓reduceIte]
          rw [h2]; exact mul_pos ht_pos hLXpos_w
        have hcard₁ : (Bᶜ.filter (fun i => 0 < w₁ i)).card ≤ k + 1 := by
          have heq : Bᶜ.filter (fun i => 0 < w₁ i) = Bᶜ.filter (fun i => 0 < w i) := by
            ext i; simp only [Finset.mem_filter, w₁]
            constructor
            · rintro ⟨hi, hpos⟩; simp only [Finset.mem_compl.mp hi, ↓reduceIte] at hpos
              exact ⟨hi, pos_of_mul_pos_right hpos (le_of_lt ht_pos)⟩
            · rintro ⟨hi, hpos⟩; simp only [Finset.mem_compl.mp hi, ↓reduceIte]
              exact ⟨hi, mul_pos ht_pos hpos⟩
          rw [heq]; exact hcard
        have hviol₁ :
            setWeight w₁ Bᶜ / 2 *
              Real.sqrt ((m ^ 2 + (setWeight w₁ B - m + setWeight w₁ Bᶜ) ^ 2) / 2 - edgeWeight G w₁) <
            minCliqueLoss G w₁ B m - ((setWeight w₁ Bᶜ) ^ 2 / 2 - internalEdgeWeight G w₁ Bᶜ) := by
          rw [hD₁_eq, hw₁_Bc, hR₁_eq, hQF₁]
          have hb₁_eq : (t_scale * u) ^ 2 / 2 - t_scale ^ 2 * internalEdgeWeight G w Bᶜ = t_scale ^ 2 * b := by
            dsimp only [b]; ring
          rw [hb₁_eq]
          have hRt_pos : 0 < R - t_scale * b := by
            have := (lt_div_iff₀ hb_pos).mp ht_lt_Rb; linarith
          have hD₁_lt : h - t_scale * Gsigned + t_scale ^ 2 * b < 4 * (R - t_scale * b) ^ 2 / u ^ 2 := by
            unfold scalingPoly at hPt_neg; linarith
          have hsq_lt : (t_scale * u / 2 * Real.sqrt (h - t_scale * Gsigned + t_scale ^ 2 * b)) ^ 2 <
              (t_scale * R - t_scale ^ 2 * b) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hD₁_nn]
            have h1 : (h - t_scale * Gsigned + t_scale ^ 2 * b) * u ^ 2 < 4 * (R - t_scale * b) ^ 2 :=
              (lt_div_iff₀ (sq_pos_of_pos hu_pos)).mp hD₁_lt
            have h2 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos ht_pos)
            have hl : (t_scale * u / 2) ^ 2 * (h - t_scale * Gsigned + t_scale ^ 2 * b) =
                t_scale ^ 2 * ((h - t_scale * Gsigned + t_scale ^ 2 * b) * u ^ 2) / 4 := by ring
            have hr : (t_scale * R - t_scale ^ 2 * b) ^ 2 =
                t_scale ^ 2 * (4 * (R - t_scale * b) ^ 2) / 4 := by ring
            rw [hl, hr]; linarith
          have hrhs_pos : 0 < t_scale * R - t_scale ^ 2 * b := by
            have : t_scale * R - t_scale ^ 2 * b = t_scale * (R - t_scale * b) := by ring
            rw [this]; exact mul_pos ht_pos hRt_pos
          by_contra hge; push Not at hge
          have hsq_ge : (t_scale * R - t_scale ^ 2 * b) ^ 2 ≤
              (t_scale * u / 2 * Real.sqrt (h - t_scale * Gsigned + t_scale ^ 2 * b)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hrhs_pos) hge 2
          linarith
        exact habsorb_close w₁ hw₁_nn (by linarith [hw₁_B]) hcap₁ hcard₁ hviol₁ ⟨L, hLjc, hLm₁, hLXpos₁⟩

omit [Fintype V] in
/-- Helper: given adjacent `u₁ ~ v₁`, adjacent `u₂ ~ v₂`, a 2-walk from `v₁` to `u₂`,
and a 3-walk from `v₂` to `u₁`, the edges `s(u₁, v₁)` and `s(u₂, v₂)` lie on a common
closed 7-walk in `G`. -/
lemma onClosedSevenWalk_of_connectors {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (he1 : G.Adj u₁ v₁) (he2 : G.Adj u₂ v₂)
    (hw2 : HasWalk2 G v₁ u₂) (hw3 : HasWalk3 G v₂ u₁) :
    OnClosedSevenWalk G s(u₁, v₁) s(u₂, v₂) := by
  rcases hw2 with ⟨p, hp1, hp2⟩
  rcases hw3 with ⟨q, r, hq1, hq2, hq3⟩
  let w : Fin 7 → V := ![u₁, v₁, p, u₂, v₂, q, r]
  refine ⟨w, ?_, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
  intro i
  fin_cases i <;> simpa [w]

/-- `WALKS.md` §3: Given a joint clique `K` and a clique `C` of `gammaGraph G`,
every pair of edges in `E(K) ∪ E(K, C)` lies on a common closed 7-walk in `G`. -/
theorem selected_edges_onClosedSevenWalk {G : SimpleGraph V} {K C : Finset V}
    (hK : IsJointClique G K) (hC : (gammaGraph G).IsClique (C : Set V))
    {e₁ e₂ : Sym2 V}
    (h1 : e₁ ∈ G.edgeFinset ∧ (∃ a ∈ K, ∃ b ∈ K ∪ C, e₁ = s(a, b)))
    (h2 : e₂ ∈ G.edgeFinset ∧ (∃ c ∈ K, ∃ d ∈ K ∪ C, e₂ = s(c, d))) :
    OnClosedSevenWalk G e₁ e₂ := by
  rcases h1 with ⟨he1mem, a, haK, b, hbKC, rfl⟩
  rcases h2 with ⟨he2mem, c, hcK, d, hdKC, rfl⟩
  have he1 : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he1mem
  have he2 : G.Adj c d := SimpleGraph.mem_edgeFinset.mp he2mem
  rw [Finset.mem_union] at hbKC hdKC
  rcases hbKC with hbK | hbC <;> rcases hdKC with hdK | hdC
  · exact onClosedSevenWalk_of_connectors he1 he2 (hK b hbK c hcK).1 (hK d hdK a haK).2
  · obtain ⟨z, hz1, hz2⟩ := (hK c hcK a haK).1
    exact onClosedSevenWalk_of_connectors he1 he2 (hK b hbK c hcK).1 ⟨c, z, he2.symm, hz1, hz2⟩
  · rw [Sym2.eq_swap (a := a) (b := b)]
    obtain ⟨z, hz1, hz2⟩ := (hK d hdK a haK).1
    exact onClosedSevenWalk_of_connectors he1.symm he2 (hK a haK c hcK).1 ⟨z, a, hz1, hz2, he1⟩
  · by_cases hbd : b = d
    · subst hbd
      have hw2 : HasWalk2 G b b := ⟨c, he2.symm, he2⟩
      rw [Sym2.eq_swap (a := c) (b := b)]
      exact onClosedSevenWalk_of_connectors he1 he2.symm hw2 (hK c hcK a haK).2
    · have hadj : (gammaGraph G).Adj b d := hC hbC hdC hbd
      rcases hadj.2 with hw2 | hw3
      · rw [Sym2.eq_swap (a := c) (b := d)]
        exact onClosedSevenWalk_of_connectors he1 he2.symm hw2 (hK c hcK a haK).2
      · rw [Sym2.eq_swap (a := a) (b := b)]
        rcases hw3 with ⟨x, y, hx, hxy, hy⟩
        exact onClosedSevenWalk_of_connectors he1.symm he2 (hK a haK c hcK).1 ⟨y, x, hy.symm, hxy.symm, hx.symm⟩

/-- Edge weight of an undirected edge `e = s(u, v)` under vertex weights `w`. -/
def sym2Weight (w : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => w u * w v, fun u v => mul_comm (w u) (w v)⟩ e

/-- **Weighted Walk Theorem (`WALKS.md` §3, unconditional)**:
Suppose `w ≥ 0`, `∑ w_i = 1`, and `Q = edgeWeight G w > 1/4`. Let `m` be the maximum weight
of a joint clique in `G`, `u = 1 - m`, `D = 1/2 - Q - u + u²`, and `T = (u / 2) * (u + √D)`.
Then there exists an edge family `F ⊆ G.edgeFinset` in which every two distinct edges lie on
a common closed 7-walk in `G`, with total weight `∑ e ∈ F, sym2Weight w e ≥ Q - T`. -/
theorem weighted_walk_theorem (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : ∑ i : V, w i = 1) (hQ : (1 / 4 : ℝ) < edgeWeight G w) :
    ∃ (m : ℝ) (F : Finset (Sym2 V)),
      (1 / 2 + Real.sqrt (edgeWeight G w - 1 / 4) ≤ m ∧ m ≤ 1) ∧
      0 ≤ 1 / 2 - edgeWeight G w - (1 - m) + (1 - m) ^ 2 ∧
      F ⊆ G.edgeFinset ∧
      (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → OnClosedSevenWalk G e₁ e₂) ∧
      edgeWeight G w - (1 - m) / 2 *
        ((1 - m) + Real.sqrt (1 / 2 - edgeWeight G w - (1 - m) + (1 - m) ^ 2)) ≤
        ∑ e ∈ F, sym2Weight w e := by
  let JCs : Finset (Finset V) := Finset.univ.filter (IsJointClique G)
  have hne : JCs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image JCs (setWeight w) hne
  have hKjc : IsJointClique G K := (Finset.mem_filter.mp hKmem).2
  let m := setWeight w K
  have hcap : ∀ K' : Finset V, IsJointClique G K' → setWeight w K' ≤ m :=
    fun K' hK' => hKmax K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)
  obtain ⟨K₀, hK₀jc, hK₀mass⟩ := exists_large_joint_clique G hw (by rw [hW]; linarith)
  rw [hW] at hK₀mass
  norm_num at hK₀mass
  have hm_ge : 1 / 2 + Real.sqrt (edgeWeight G w - 1 / 4) ≤ m := le_trans hK₀mass (hcap K₀ hK₀jc)
  have hm_le1 : m ≤ 1 := by
    rw [← hW]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
  have hm_pos : 0 < m := by linarith [Real.sqrt_nonneg (edgeWeight G w - 1 / 4)]
  have hcore := core_inequality G (Kᶜ.filter (fun i => 0 < w i)).card w K m hw hm_pos le_rfl hcap le_rfl
  obtain ⟨C, hCsub, hCclq, hCmin⟩ := exists_minCliqueLoss G w K m
  have hu_eq : setWeight w Kᶜ = 1 - m := by
    have : setWeight w K + setWeight w Kᶜ = 1 := by
      unfold setWeight; rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, hW]
    linarith
  have hD_eq : (m ^ 2 + (setWeight w K - m + setWeight w Kᶜ) ^ 2) / 2 - edgeWeight G w =
      1 / 2 - edgeWeight G w - (1 - m) + (1 - m) ^ 2 := by
    rw [show setWeight w K - m = 0 by dsimp only [m]; ring, zero_add, hu_eq]; ring
  have hD_nn : 0 ≤ 1 / 2 - edgeWeight G w - (1 - m) + (1 - m) ^ 2 := by
    have hb := joint_clique_edge_bound G hw hm_pos (by linarith [hW]) hcap
    rw [hW] at hb; linarith
  let F : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∃ a ∈ K, ∃ b ∈ K ∪ C, e = s(a, b))
  refine ⟨m, F, ⟨hm_ge, hm_le1⟩, hD_nn, Finset.filter_subset _ _, ?_, ?_⟩
  · intro e₁ h1 e₂ h2 _
    rw [Finset.mem_filter] at h1 h2
    exact selected_edges_onClosedSevenWalk hKjc hCclq h1 h2
  · have hsum_all : ∑ e ∈ G.edgeFinset, sym2Weight w e = edgeWeight G w := by
      have h2 : 2 * ∑ e ∈ G.edgeFinset, sym2Weight w e =
          ∑ i : V, ∑ j ∈ G.neighborFinset i, w i * w j := by
        let Dset : Finset (V × V) := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
        have hD_sum : ∑ p ∈ Dset, w p.1 * w p.2 = ∑ i : V, ∑ j ∈ G.neighborFinset i, w i * w j := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_filter]
          congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
        rw [← hD_sum]
        have hfib : ∑ p ∈ Dset, w p.1 * w p.2 =
            ∑ e ∈ G.edgeFinset, ∑ p ∈ Dset.filter (fun p => s(p.1, p.2) = e), w p.1 * w p.2 :=
          (Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
            (fun p hp => SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2)
            (fun p => w p.1 * w p.2)).symm
        rw [hfib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e he
        induction e using Sym2.ind with
        | _ u v =>
            have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
            have hne : (u, v) ≠ (v, u) := fun h => hadj.ne (congrArg Prod.fst h)
            have hpair : Dset.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
              ext ⟨a, b⟩
              simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
            rw [hpair, Finset.sum_pair hne]; simp [sym2Weight]; ring
      unfold edgeWeight; linarith
    have hsum_omit : ∑ e ∈ G.edgeFinset \ F, sym2Weight w e =
        internalEdgeWeight G w Kᶜ + ∑ i ∈ Kᶜ \ C, demand G w K m i := by
      let F_in : Finset (Sym2 V) := (G.edgeFinset \ F).filter (fun e => ∀ u ∈ e, u ∈ Kᶜ)
      let F_cut : Finset (Sym2 V) := (G.edgeFinset \ F).filter (fun e => ¬ ∀ u ∈ e, u ∈ Kᶜ)
      rw [← Finset.sum_filter_add_sum_filter_not (G.edgeFinset \ F) (fun e => ∀ u ∈ e, u ∈ Kᶜ)]
      have hFin_eq : ∑ e ∈ F_in, sym2Weight w e = internalEdgeWeight G w Kᶜ := by
        have h2 : 2 * ∑ e ∈ F_in, sym2Weight w e =
            ∑ i : V, ∑ j ∈ G.neighborFinset i,
              restrictWeight w Kᶜ i * restrictWeight w Kᶜ j := by
          let Dset : Finset (V × V) := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Kᶜ ∧ p.2 ∈ Kᶜ)
          have hD_sum : ∑ p ∈ Dset, w p.1 * w p.2 =
              ∑ i : V, ∑ j ∈ G.neighborFinset i, restrictWeight w Kᶜ i * restrictWeight w Kᶜ j := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro i _
            have h1 : ∀ j : V, (if G.Adj i j ∧ i ∈ Kᶜ ∧ j ∈ Kᶜ then w i * w j else 0) =
                if j ∈ G.neighborFinset i then restrictWeight w Kᶜ i * restrictWeight w Kᶜ j else 0 := by
              intro j; simp only [SimpleGraph.mem_neighborFinset, restrictWeight]
              by_cases hadj : G.Adj i j <;> by_cases hi : i ∈ Kᶜ <;> by_cases hj : j ∈ Kᶜ <;> simp [hadj, hi, hj]
            simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [← hD_sum]
          have hmaps : ∀ p ∈ Dset, s(p.1, p.2) ∈ F_in := by
            intro p hp; rw [Finset.mem_filter] at hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2.1, ?_⟩, ?_⟩
            · rw [Finset.mem_filter]; rintro ⟨_, a, haK, b, _, heq⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Finset.mem_compl.mp hp.2.2.1 haK
              · exact Finset.mem_compl.mp hp.2.2.2 haK
            · intro u hu; rcases Sym2.mem_iff.mp hu with rfl | rfl; exact hp.2.2.1; exact hp.2.2.2
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e he
          rw [Finset.mem_filter, Finset.mem_sdiff] at he
          induction e using Sym2.ind with
          | _ u v =>
              have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1.1
              have huKc : u ∈ Kᶜ := he.2 u (Sym2.mem_mk_left _ _)
              have hvKc : v ∈ Kᶜ := he.2 v (Sym2.mem_mk_right _ _)
              have hne : (u, v) ≠ (v, u) := fun h => hadj.ne (congrArg Prod.fst h)
              have hpair : Dset.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
                ext ⟨a, b⟩
                simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
                constructor
                · rintro ⟨_, h⟩; exact h
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨hadj, huKc, hvKc⟩, Or.inl ⟨rfl, rfl⟩⟩
                  · exact ⟨⟨hadj.symm, hvKc, huKc⟩, Or.inr ⟨rfl, rfl⟩⟩
              rw [hpair, Finset.sum_pair hne]; simp [sym2Weight]; ring
        unfold internalEdgeWeight edgeWeight; linarith
      have hFcut_eq : ∑ e ∈ F_cut, sym2Weight w e = ∑ i ∈ Kᶜ \ C, demand G w K m i := by
        let Pset : Finset (V × V) :=
          (Kᶜ \ C).biUnion fun i => (G.neighborFinset i ∩ K).image (fun j => (i, j))
        have hP_sum : ∑ p ∈ Pset, w p.1 * w p.2 = ∑ i ∈ Kᶜ \ C, demand G w K m i := by
          have hdisj_bi : Set.PairwiseDisjoint ((Kᶜ \ C : Finset V) : Set V)
              (fun i => (G.neighborFinset i ∩ K).image (fun j => (i, j))) := by
            intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j₂, _, h2'⟩
            exact hne (congrArg Prod.fst h2').symm
          rw [Finset.sum_biUnion hdisj_bi]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => congrArg Prod.snd h)]
          unfold demand excessDeg degInto
          have hf0 : setWeight w K - m = 0 := by dsimp only [m]; ring
          have hnn : 0 ≤ ∑ j ∈ G.neighborFinset i ∩ K, w j := Finset.sum_nonneg fun j _ => hw j
          rw [hf0, sub_zero, max_eq_left hnn, Finset.mul_sum]
        rw [← hP_sum]
        have hbi : Pset.image (fun p : V × V => s(p.1, p.2)) = F_cut := by
          ext e
          simp only [Finset.mem_image, Pset, Finset.mem_biUnion, F_cut, Finset.mem_filter,
            Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨⟨i, j⟩, ⟨i', ⟨hiKc, hiC⟩, j', ⟨hij, hjK⟩, hmk⟩, rfl⟩
            cases hmk
            refine ⟨⟨SimpleGraph.mem_edgeFinset.mpr hij, ?_⟩, ?_⟩
            · intro hF
              rw [Finset.mem_filter] at hF
              rcases hF with ⟨_, a, haK, b, hbKC, heq⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Finset.mem_compl.mp hiKc haK
              · rw [Finset.mem_union] at hbKC
                rcases hbKC with hiK | hiC'
                · exact Finset.mem_compl.mp hiKc hiK
                · exact hiC hiC'
            · intro hall; exact Finset.mem_compl.mp (hall j (Sym2.mem_mk_right _ _)) hjK
          · rintro ⟨⟨heG, heNotF⟩, hnotAll⟩
            induction e using Sym2.ind with
            | _ u v =>
                have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
                push Not at hnotAll
                obtain ⟨z, hz, hzK⟩ := hnotAll
                rw [Finset.mem_compl, not_not] at hzK
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · have hvKC : v ∉ K ∪ C := fun hv => heNotF (Finset.mem_filter.mpr ⟨heG, z, hzK, v, hv, rfl⟩)
                  rw [Finset.mem_union, not_or] at hvKC
                  exact ⟨(v, z), ⟨v, ⟨Finset.mem_compl.mpr hvKC.1, hvKC.2⟩, z, ⟨hadj.symm, hzK⟩, rfl⟩, Sym2.eq_swap⟩
                · have huKC : u ∉ K ∪ C := fun hu => heNotF (Finset.mem_filter.mpr ⟨heG, z, hzK, u, hu, Sym2.eq_swap⟩)
                  rw [Finset.mem_union, not_or] at huKC
                  exact ⟨(u, z), ⟨u, ⟨Finset.mem_compl.mpr huKC.1, huKC.2⟩, z, ⟨hadj, hzK⟩, rfl⟩, rfl⟩
        have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (Pset : Set (V × V)) := by
          rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
          simp only [Finset.mem_coe, Pset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
            Finset.mem_inter, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨_, ⟨hi₁Kc, _⟩, _, ⟨_, hj₁K⟩, rfl, rfl⟩
          rcases h2 with ⟨_, ⟨hi₂Kc, _⟩, _, ⟨_, hj₂K⟩, rfl, rfl⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd hj₂K (Finset.mem_compl.mp hi₁Kc)
        rw [← hbi, Finset.sum_image hinj]
        apply Finset.sum_congr rfl; intro p _; rfl
      rw [hFin_eq, hFcut_eq]
    have hsplit_F : ∑ e ∈ F, sym2Weight w e + ∑ e ∈ G.edgeFinset \ F, sym2Weight w e =
        ∑ e ∈ G.edgeFinset, sym2Weight w e := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    dsimp only at hcore
    rw [hD_eq, hu_eq] at hcore
    linarith [hsum_all, hsum_omit, hsplit_F, hCmin, hcore]

end CoreWalks

end RainbowSevenCycle
