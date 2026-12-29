import Conjectures.CantorMahlerKoksma.Infinite
import Mathlib.Topology.Instances.CantorSet

/-!
# Unequal Mahler and Koksma exponents on digit sets

Bugeaud's Problem 10.38 asks whether the middle-third Cantor set contains a number `ξ` with
`w_n(ξ) ≠ w_n^*(ξ)` for some `n ≥ 2`. This file states the results of
`results/cantor-mahler-koksma`:

* `prescribed_exponents`: for finitely many degrees, prescribed exact-degree exponents `V_k` and
  `V_k + Δ_k` occur on a subset of the digit set, with the explicit threshold and dimension bound;
* `prescribed_exponents_of_large`: the threshold depends only on `D` and the differences;
* `cantor_quadratic_difference`, `cantor_example`, `cantor_unequal`, `cantor_unequal_every_degree`,
  `dimH_cantor_unequal_pos`: the middle-third set;
* `prescribed_all_degrees`, `cantor_all_degrees`: all degrees at once, with Hausdorff dimension
  zero and full packing dimension.

The exponents, heights, digit sets and the packing dimension are defined in
`Conjectures.CantorMahlerKoksma.Defs`.
-/

namespace CantorMahlerKoksma

open Finset MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ### Maxima -/

theorem iSup_coe_eq_sup' {n : ℕ} (hn : 1 ≤ n) (V : ℕ → ℝ) :
    ⨆ k ∈ Icc 1 n, (V k : EReal) = (((Icc 1 n).sup' (nonempty_Icc.2 hn) V : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun k hk => EReal.coe_le_coe_iff.2 (le_sup' V hk)) ?_
  obtain ⟨k, hk, e⟩ := exists_mem_eq_sup' (nonempty_Icc.2 hn) V
  rw [e]
  exact le_iSup₂_of_le k hk le_rfl

theorem sup'_of_monotone {n : ℕ} (hn : 1 ≤ n) {V : ℕ → ℝ} (hV : ∀ k, 1 ≤ k → k ≤ n → V k ≤ V n) :
    (Icc 1 n).sup' (nonempty_Icc.2 hn) V = V n :=
  le_antisymm (sup'_le _ _ fun k hk => hV k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2)
    (le_sup' V (mem_Icc.2 ⟨hn, le_rfl⟩))

/-! ### Finitely many degrees -/

/-- The parameter `p_k = u_k / (4D)`. -/
def pPar (D : ℕ) (Δ : ℕ → ℝ) (k : ℕ) : ℝ := uPar (Δ k) k / (4 * D)

/-- The parameter `R_k = A_k (V_k + 1)`. -/
def rPar (V Δ : ℕ → ℝ) (k : ℕ) : ℝ := aPar (Δ k) k * (V k + 1)

/-- The threshold `max {2D, max_{k ≤ D} (k - 1 + D A_k / p_k)}` in (4). -/
def threshold {D : ℕ} (hD : 1 ≤ D) (Δ : ℕ → ℝ) : ℝ :=
  max (2 * D) ((Icc 1 D).sup' (nonempty_Icc.2 hD) fun k => (k : ℝ) - 1 + D * aPar (Δ k) k / pPar D Δ k)

/-- The factor `min_{k ≤ D} u_k / (2 R_k)` in (4). -/
def minRatio {D : ℕ} (hD : 1 ≤ D) (V Δ : ℕ → ℝ) : ℝ :=
  (Icc 1 D).inf' (nonempty_Icc.2 hD) fun k => uPar (Δ k) k / (2 * rPar V Δ k)

theorem params_pos {Δ : ℕ → ℝ} {D : ℕ} (hΔ1 : Δ 1 = 0)
    (hΔ : ∀ k, 2 ≤ k → k ≤ D → 0 ≤ Δ k ∧ Δ k < 2 * (k - 1) / k) {k : ℕ} (hk : k ∈ Icc 1 D) :
    0 < uPar (Δ k) k ∧ 0 < aPar (Δ k) k := by
  obtain ⟨k1, k2⟩ := mem_Icc.1 hk
  obtain ⟨h1, h2, h3, h4⟩ := uPar_facts k1 (fun h => (hΔ k h k2).1) fun h => (hΔ k h k2).2
  exact ⟨h1, (stage_facts k1 h1 h2 (fun e => by subst e; exact hΔ1) h3 h4).1⟩

/-- **The finite-degree theorem.** Let `D ≥ 2`, `Δ_1 = 0` and `0 ≤ Δ_k < 2(k-1)/k` for
`2 ≤ k ≤ D`. If every `V_i` exceeds the threshold in (4), then a subset `E` of the digit set `K`,
with the dimension bound in (4), consists of transcendental numbers with `e_k^* = V_k`,
`e_k = V_k + Δ_k`, `w_k^* = max_{i ≤ k} V_i` and `w_k = max_{i ≤ k} (V_i + Δ_i)` for all `k ≤ D`. -/
theorem prescribed_exponents {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {D : ℕ}
    (hD : 2 ≤ D) {V Δ : ℕ → ℝ} (hΔ1 : Δ 1 = 0)
    (hΔ : ∀ k, 2 ≤ k → k ≤ D → 0 ≤ Δ k ∧ Δ k < 2 * (k - 1) / k)
    (hV : ∀ i ∈ Icc 1 D, threshold (by omega : 1 ≤ D) Δ < V i) :
    ∃ E : Set ℝ, E ⊆ digitSet b A ∧ 0 < dimH E ∧
      ENNReal.ofReal (Real.log A.card / Real.log b * minRatio (by omega : 1 ≤ D) V Δ) ≤ dimH E ∧
      ∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ k, ∀ hk : 1 ≤ k, k ≤ D →
        eStar k ξ = (V k : EReal) ∧ eExp k ξ = ((V k + Δ k : ℝ) : EReal) ∧
        wStar k ξ = (((Icc 1 k).sup' (nonempty_Icc.2 hk) V : ℝ) : EReal) ∧
        wExp k ξ = (((Icc 1 k).sup' (nonempty_Icc.2 hk) fun i => V i + Δ i : ℝ) : EReal) := by
  have hD1 : 1 ≤ D := by omega
  have hV0 : ∀ i ∈ Icc 1 D, 0 < V i := fun i hi =>
    lt_of_le_of_lt (le_trans (by positivity) (le_max_left _ _)) (hV i hi)
  obtain ⟨E, h1, h2, h3⟩ := finite_degrees h hD hΔ1 hΔ
    (fun i hi => (le_max_left _ _).trans_lt (hV i hi))
    (fun i hi k hk => ((le_sup' (fun k : ℕ => (k : ℝ) - 1 + D * aPar (Δ k) k / pPar D Δ k) hk).trans
      (le_max_right _ _)).trans_lt (hV i hi))
  have hpos : 0 < minRatio hD1 V Δ := by
    rw [minRatio, lt_inf'_iff]
    intro k hk
    obtain ⟨p1, p2⟩ := params_pos hΔ1 hΔ hk
    have := hV0 k hk
    unfold rPar; positivity
  have hs := sdim_pos h
  rw [sdim, Real.logb] at hs
  have hdim := h3 _ hpos fun k hk => inf'_le _ hk
  refine ⟨E, h1, lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos hs hpos)) hdim, hdim, fun ξ hξ => ?_⟩
  refine ⟨(h2 ξ hξ).1, fun k hk hkD => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := (h2 ξ hξ).2 k (mem_Icc.2 ⟨hk, hkD⟩)
  exact ⟨g1, g2, g3.trans (iSup_coe_eq_sup' hk V), g4.trans (iSup_coe_eq_sup' hk fun i => V i + Δ i)⟩

/-- **All sufficiently large exponents**, with a threshold that depends only on `D` and the
differences, not on the digit set. -/
theorem prescribed_exponents_of_large {D : ℕ} (hD : 2 ≤ D) {Δ : ℕ → ℝ} (hΔ1 : Δ 1 = 0)
    (hΔ : ∀ k, 2 ≤ k → k ≤ D → 0 ≤ Δ k ∧ Δ k < 2 * (k - 1) / k) :
    ∃ T : ℝ, ∀ (b c : ℕ) (A : Finset ℕ), DigitCondition b A c → ∀ V : ℕ → ℝ,
      (∀ i ∈ Icc 1 D, T < V i) → ∃ E : Set ℝ, E ⊆ digitSet b A ∧ 0 < dimH E ∧
        ∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ k, ∀ hk : 1 ≤ k, k ≤ D →
          eStar k ξ = (V k : EReal) ∧ eExp k ξ = ((V k + Δ k : ℝ) : EReal) ∧
          wStar k ξ = (((Icc 1 k).sup' (nonempty_Icc.2 hk) V : ℝ) : EReal) ∧
          wExp k ξ = (((Icc 1 k).sup' (nonempty_Icc.2 hk) fun i => V i + Δ i : ℝ) : EReal) := by
  refine ⟨threshold (by omega : 1 ≤ D) Δ, fun b c A h V hV => ?_⟩
  obtain ⟨E, h1, h2, -, h3⟩ := prescribed_exponents h hD hΔ1 hΔ hV
  exact ⟨E, h1, h2, h3⟩

/-- **Nondecreasing lists.** The ordinary exponents then have the prescribed values
`w_k^* = V_k` and `w_k = V_k + Δ_k`. -/
theorem prescribed_exponents_monotone {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {D : ℕ}
    (hD : 2 ≤ D) {V Δ : ℕ → ℝ} (hΔ1 : Δ 1 = 0)
    (hΔ : ∀ k, 2 ≤ k → k ≤ D → 0 ≤ Δ k ∧ Δ k < 2 * (k - 1) / k)
    (hV : ∀ i ∈ Icc 1 D, threshold (by omega : 1 ≤ D) Δ < V i)
    (hmV : ∀ i k, 1 ≤ i → i ≤ k → k ≤ D → V i ≤ V k)
    (hmW : ∀ i k, 1 ≤ i → i ≤ k → k ≤ D → V i + Δ i ≤ V k + Δ k) :
    ∃ E : Set ℝ, E ⊆ digitSet b A ∧ 0 < dimH E ∧
      ENNReal.ofReal (Real.log A.card / Real.log b * minRatio (by omega : 1 ≤ D) V Δ) ≤ dimH E ∧
      ∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ k, 1 ≤ k → k ≤ D →
        wStar k ξ = (V k : EReal) ∧ wExp k ξ = ((V k + Δ k : ℝ) : EReal) := by
  obtain ⟨E, h1, h2, h3, h4⟩ := prescribed_exponents h hD hΔ1 hΔ hV
  refine ⟨E, h1, h2, h3, fun ξ hξ => ⟨(h4 ξ hξ).1, fun k hk hkD => ?_⟩⟩
  obtain ⟨-, -, g1, g2⟩ := (h4 ξ hξ).2 k hk hkD
  rw [sup'_of_monotone hk fun i hi hik => hmV i k hi hik hkD] at g1
  rw [sup'_of_monotone hk fun i hi hik => hmW i k hi hik hkD] at g2
  exact ⟨g1, g2⟩

/-! ### The middle-third Cantor set -/

/-- For the middle-third set and `c = 2`, the set `𝒟` is `{-1, 0, 1}`. -/
theorem cantor_digitDiffs : digitDiffs {0, 2} 2 = {-1, 0, 1} := by
  ext d
  simp only [digitDiffs, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  push_cast
  omega

/-- The middle-third digit set satisfies condition (1) with `c = 2`. -/
theorem cantor_digitCondition : DigitCondition 3 {0, 2} 2 where
  two_le := by norm_num
  subset := by decide
  pos := by norm_num
  coprime := by decide
  one_mem := by rw [cantor_digitDiffs]; simp
  residues r := by
    rw [cantor_digitDiffs]
    have h : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases h with h | h | h
    · exact ⟨0, by simp, by rw [Int.ModEq]; push_cast; omega⟩
    · exact ⟨1, by simp, by rw [Int.ModEq]; push_cast; omega⟩
    · exact ⟨-1, by simp, by rw [Int.ModEq]; push_cast; omega⟩

/-- The digit set of base `3` and digits `0, 2` is Mathlib's Cantor set. -/
theorem digitSet_eq_cantorSet : digitSet 3 {0, 2} = cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : ∀ i, a i = 0 ∨ a i = 2 := fun i => by simpa using ha i
    refine ⟨fun i => ⟨a (i + 1), by have := ha' (i + 1); omega⟩, fun i h => ?_, ?_⟩
    · have h1 : a (i + 1) = 1 := congrArg Fin.val h
      have := ha' (i + 1); omega
    · exact tsum_congr fun i => by simp [Real.ofDigitsTerm, div_eq_mul_inv]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => (a (i - 1) : ℕ), fun i => ?_, ?_⟩
    · have h1 := (a (i - 1)).isLt
      have h2 : (a (i - 1) : ℕ) ≠ 1 := fun h => ha (i - 1) (Fin.ext h)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · exact tsum_congr fun i => by simp [Real.ofDigitsTerm, div_eq_mul_inv]

/-- **Every quadratic difference in `[0, 1)` occurs** on a subset of the middle-third Cantor set of
positive Hausdorff dimension. -/
theorem cantor_quadratic_difference {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ v : ℝ, ∃ E : Set ℝ, E ⊆ cantorSet ∧ 0 < dimH E ∧ ∀ ξ ∈ E, Transcendental ℚ ξ ∧
      wStar 2 ξ = (v : EReal) ∧ wExp 2 ξ = ((v + δ : ℝ) : EReal) := by
  let Δ : ℕ → ℝ := fun k => if k = 2 then δ else 0
  have hΔ : ∀ k, 2 ≤ k → k ≤ 2 → 0 ≤ Δ k ∧ Δ k < 2 * (k - 1) / k := by
    intro k hk hk'
    obtain rfl : k = 2 := by omega
    simp only [Δ, ite_true]
    exact ⟨h0, by norm_num; exact h1⟩
  obtain ⟨E, e1, e2, -, e3⟩ := prescribed_exponents_monotone cantor_digitCondition le_rfl
    (V := fun _ => threshold (by norm_num : 1 ≤ 2) Δ + 1) (Δ := Δ) (by simp [Δ]) hΔ
    (fun _ _ => lt_add_one _) (fun _ _ _ _ _ => le_rfl) fun i k hi hik hk => by
      have : i = 1 ∨ i = 2 := by omega
      have : k = 1 ∨ k = 2 := by omega
      gcongr
      rcases ‹i = 1 ∨ i = 2› with rfl | rfl <;> rcases ‹k = 1 ∨ k = 2› with rfl | rfl <;>
        first | omega | simp [Δ, h0]
  rw [digitSet_eq_cantorSet] at e1
  refine ⟨threshold (by norm_num : 1 ≤ 2) Δ + 1, E, e1, e2, fun ξ hξ => ⟨(e3 ξ hξ).1, ?_⟩⟩
  simpa [Δ] using (e3 ξ hξ).2 2 (by norm_num) le_rfl

/-- The parameters of the example: threshold `97`, `R_1 = 101/2`, `R_2 = 306`. -/
theorem example_params :
    let V : ℕ → ℝ := fun k => if k = 2 then 101 else 100
    let Δ : ℕ → ℝ := fun k => if k = 2 then 1 / 2 else 0
    threshold (by norm_num : 1 ≤ 2) Δ = 97 ∧ rPar V Δ 1 = 101 / 2 ∧ rPar V Δ 2 = 306 ∧
      minRatio (by norm_num : 1 ≤ 2) V Δ = 1 / 1224 := by
  intro V Δ
  have hsup : ∀ f : ℕ → ℝ, (Icc 1 2).sup' (nonempty_Icc.2 (by norm_num)) f = max (f 1) (f 2) :=
    fun f => by rfl
  have hinf : ∀ f : ℕ → ℝ, (Icc 1 2).inf' (nonempty_Icc.2 (by norm_num)) f = min (f 1) (f 2) :=
    fun f => by rfl
  have u1 : uPar (Δ 1) 1 = 1 / 2 := by simp [uPar]
  have u2 : uPar (Δ 2) 2 = 1 / 2 := by simp only [uPar, Δ]; norm_num
  have a1 : aPar (Δ 1) 1 = 1 / 2 := by simp [aPar, stageA, u1]
  have a2 : aPar (Δ 2) 2 = 3 := by rw [aPar, u2]; simp only [stageA, Δ]; norm_num
  have r1 : rPar V Δ 1 = 101 / 2 := by rw [rPar, a1]; simp only [V]; norm_num
  have r2 : rPar V Δ 2 = 306 := by rw [rPar, a2]; simp only [V]; norm_num
  refine ⟨?_, r1, r2, ?_⟩
  · rw [threshold, hsup, pPar, pPar, u1, u2, a1, a2]; norm_num
  · rw [minRatio, hinf, r1, r2, u1, u2]; norm_num

/-- **The worked example.** On a subset of the middle-third Cantor set of dimension at least
`(log 2 / log 3) / 1224`, `w_1 = w_1^* = 100`, `w_2^* = 101` and `w_2 = 203/2`. -/
theorem cantor_example :
    ∃ E : Set ℝ, E ⊆ cantorSet ∧ 0 < dimH E ∧
      ENNReal.ofReal (Real.log 2 / Real.log 3 / 1224) ≤ dimH E ∧
      ∀ ξ ∈ E, Transcendental ℚ ξ ∧ wExp 1 ξ = ((100 : ℝ) : EReal) ∧
        wStar 1 ξ = ((100 : ℝ) : EReal) ∧ wStar 2 ξ = ((101 : ℝ) : EReal) ∧
        wExp 2 ξ = ((203 / 2 : ℝ) : EReal) := by
  let V : ℕ → ℝ := fun k => if k = 2 then 101 else 100
  let Δ : ℕ → ℝ := fun k => if k = 2 then 1 / 2 else 0
  obtain ⟨p1, -, -, p4⟩ := example_params
  have h12 : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 → k = 1 ∨ k = 2 := by intro k _ _; omega
  obtain ⟨E, e1, e2, e3, e4⟩ := prescribed_exponents_monotone cantor_digitCondition le_rfl
    (V := V) (Δ := Δ) (by simp [Δ])
    (fun k hk hk' => by
      obtain rfl : k = 2 := by omega
      simp only [Δ]; norm_num)
    (fun i hi => by
      rw [show threshold _ Δ = 97 from p1]
      simp only [V]; split_ifs <;> norm_num)
    (fun i k hi hik hk => by
      rcases h12 hi (hik.trans hk) with rfl | rfl <;> rcases h12 (hi.trans hik) hk with rfl | rfl <;>
        first | omega | (simp only [V]; norm_num))
    (fun i k hi hik hk => by
      rcases h12 hi (hik.trans hk) with rfl | rfl <;> rcases h12 (hi.trans hik) hk with rfl | rfl <;>
        first | omega | (simp only [V, Δ]; norm_num))
  rw [digitSet_eq_cantorSet] at e1
  refine ⟨E, e1, e2, ?_, fun ξ hξ => ?_⟩
  · rw [show minRatio _ V Δ = 1 / 1224 from p4] at e3
    refine le_of_eq_of_le ?_ e3
    congr 1; norm_num; ring
  · obtain ⟨g1, g2⟩ := e4 ξ hξ
    obtain ⟨a1, a2⟩ := g2 1 le_rfl (by norm_num)
    obtain ⟨a3, a4⟩ := g2 2 (by norm_num) le_rfl
    refine ⟨g1, a2.trans ?_, a1.trans ?_, a3.trans ?_, a4.trans ?_⟩ <;> simp only [V, Δ] <;> norm_num

/-- **Answer to Problem 10.38.** The middle-third Cantor set contains a transcendental number whose
quadratic Mahler and Koksma exponents differ. -/
theorem cantor_unequal : ∃ ξ ∈ cantorSet, Transcendental ℚ ξ ∧ wExp 2 ξ ≠ wStar 2 ξ := by
  obtain ⟨E, h1, h2, -, h3⟩ := cantor_example
  obtain ⟨ξ, hξ⟩ : E.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty.1 hE, dimH_empty] at h2
    exact lt_irrefl _ h2
  obtain ⟨g1, -, -, g2, g3⟩ := h3 ξ hξ
  refine ⟨ξ, h1 hξ, g1, ?_⟩
  rw [g2, g3, Ne, EReal.coe_eq_coe_iff]; norm_num

/-! ### All degrees -/

/-- **The all-degree theorem.** Let `0 < u ≤ 1/2` and `s = log |A| / log b`. If
`V_k ≥ 4096 k³ / (u s)` for all `k ≥ 1`, `Δ_1 = 0` and `0 ≤ k Δ_k / (k-1) < 2 / (1+u)` for `k ≥ 2`,
then a set `E ⊆ K` of transcendental numbers, of Hausdorff dimension zero and packing dimension `s`,
has `e_k^* = V_k`, `e_k = V_k + Δ_k`, `w_k^* = max_{i ≤ k} V_i` and `w_k = max_{i ≤ k} (V_i + Δ_i)`
in every degree `k ≥ 1`. -/
theorem prescribed_all_degrees {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {u : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / 2) {V Δ : ℕ → ℝ}
    (hV : ∀ k : ℕ, 1 ≤ k → 4096 * (k : ℝ) ^ 3 / (u * (Real.log A.card / Real.log b)) ≤ V k)
    (hΔ1 : Δ 1 = 0)
    (hΔ : ∀ k : ℕ, 2 ≤ k → 0 ≤ k * Δ k / (k - 1) ∧ k * Δ k / (k - 1) < 2 / (1 + u)) :
    ∃ E : Set ℝ, E ⊆ digitSet b A ∧ dimH E = 0 ∧
      packingDim E = ENNReal.ofReal (Real.log A.card / Real.log b) ∧
      ∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ k, ∀ hk : 1 ≤ k,
        eStar k ξ = (V k : EReal) ∧ eExp k ξ = ((V k + Δ k : ℝ) : EReal) ∧
        wStar k ξ = (((Icc 1 k).sup' (nonempty_Icc.2 hk) V : ℝ) : EReal) ∧
        wExp k ξ = (((Icc 1 k).sup' (nonempty_Icc.2 hk) fun i => V i + Δ i : ℝ) : EReal) := by
  have hs := sdim_pos h
  have hsd : Real.log A.card / Real.log b = sdim b A := by rw [sdim, Real.logb]
  rw [hsd] at hV ⊢
  have hf := fun k : ℕ+ => stage_facts (u := u) (Δ := Δ k) k.pos hu0 hu
    (fun e => by rw [e]; exact hΔ1) (fun h => (hΔ k h).1) fun h => (hΔ k h).2
  have hVk : ∀ k : ℕ+, 4096 * ((k : ℕ) : ℝ) ^ 3 ≤ u * sdim b A * V k := fun k => by
    have := hV k k.pos
    rwa [div_le_iff₀ (by positivity), mul_comm (V k)] at this
  obtain ⟨E, e1, e2, e3, e4⟩ := infinite_core (V := V) (Δ := Δ) (Λ := fun k => stageA u (Δ k) k)
    (s := fun k => stageS u (Δ k) k) (R := fun k => stageA u (Δ k) k * (V k + 1)) h
    (fun k => Classical.choice (exists_gadget h k.pos hu0 hu (fun h => (hΔ k h).1)
      (fun h => (hΔ k h).2) _)) hu0 hu hVk (fun k => (hf k).2.1) (fun k => (hf k).2.2.1)
    (fun k => (hf k).2.2.2.2.2.1) (fun k => (hf k).2.2.2.2.2.2.1) (fun k => (hf k).2.2.2.2.2.2.2)
    fun k => rfl
  refine ⟨E, e1, e2, e3, fun ξ hξ => ⟨(e4 ξ hξ).1, fun k hk => ?_⟩⟩
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := all_exponents (V := V) (Δ := Δ) (e4 ξ hξ).1 hk (fun i hi => by
      have i1 := (mem_Icc.1 hi).1
      have h1 : 0 ≤ V i := le_trans (by positivity) (hV i i1)
      exact add_nonneg h1 (hf ⟨i, i1⟩).2.2.2.2.2.2.2)
    fun i hi => (e4 ξ hξ).2 ⟨i, (mem_Icc.1 hi).1⟩
  exact ⟨g1, g2, g3.trans (iSup_coe_eq_sup' hk V), g4.trans (iSup_coe_eq_sup' hk fun i => V i + Δ i)⟩

theorem five_eighths_lt : 5 / 8 < Real.log 2 / Real.log 3 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h3]
  have h := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

/-- **The all-degree example.** On a subset of the middle-third Cantor set of Hausdorff dimension
zero and packing dimension `log 2 / log 3`, `w_k^* = 30000 k³` and `w_k = 30000 k³ + 3(k-1)/(2k)` for
all `k ≥ 1`, and `w_k^* < w_k` for all `k ≥ 2`. -/
theorem cantor_all_degrees :
    ∃ E : Set ℝ, E ⊆ cantorSet ∧ dimH E = 0 ∧
      packingDim E = ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
      ∀ ξ ∈ E, Transcendental ℚ ξ ∧ ∀ k : ℕ, 1 ≤ k →
        wStar k ξ = ((30000 * (k : ℝ) ^ 3 : ℝ) : EReal) ∧
        wExp k ξ = ((30000 * (k : ℝ) ^ 3 + 3 * (k - 1) / (2 * k) : ℝ) : EReal) ∧
        (2 ≤ k → wStar k ξ < wExp k ξ) := by
  have hcard : ((({0, 2} : Finset ℕ).card : ℕ) : ℝ) = 2 := by norm_num
  have hs := five_eighths_lt
  let V : ℕ → ℝ := fun k => 30000 * (k : ℝ) ^ 3
  let Δ : ℕ → ℝ := fun k => 3 * (k - 1) / (2 * k)
  obtain ⟨E, e1, e2, e3, e4⟩ := prescribed_all_degrees cantor_digitCondition (u := 1 / 4) (V := V)
    (Δ := Δ) (by norm_num) (by norm_num)
    (fun k hk => by
      rw [hcard]; push_cast
      have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity)]
      simp only [V]
      nlinarith)
    (by simp [Δ])
    (fun k hk => by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (k : ℝ) ≠ 0 := by linarith
      have : (k : ℝ) * Δ k / (k - 1) = 3 / 2 := by simp only [Δ]; field_simp
      rw [this]; norm_num)
  rw [digitSet_eq_cantorSet] at e1
  rw [hcard] at e3
  refine ⟨E, e1, e2, by exact_mod_cast e3, fun ξ hξ => ⟨(e4 ξ hξ).1, fun k hk => ?_⟩⟩
  obtain ⟨-, -, g1, g2⟩ := (e4 ξ hξ).2 k hk
  have hmV : ∀ i, 1 ≤ i → i ≤ k → V i ≤ V k := fun i _ hik => by
    simp only [V]; gcongr
  have hmΔ : ∀ i, 1 ≤ i → i ≤ k → Δ i ≤ Δ k := fun i hi hik => by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hikR : (i : ℝ) ≤ k := by exact_mod_cast hik
    simp only [Δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [sup'_of_monotone hk hmV] at g1
  rw [sup'_of_monotone hk fun i hi hik => add_le_add (hmV i hi hik) (hmΔ i hi hik)] at g2
  refine ⟨g1, g2, fun hk2 => ?_⟩
  rw [g1, g2, EReal.coe_lt_coe_iff]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have : 0 < Δ k := div_pos (by linarith) (by linarith)
  linarith

end

open Finset
open scoped ENNReal

/-- One point of the middle-third Cantor set has different exponents in every degree above one. -/
theorem cantor_unequal_every_degree :
    ∃ ξ ∈ cantorSet, Transcendental ℚ ξ ∧ ∀ n : ℕ, 2 ≤ n → wExp n ξ ≠ wStar n ξ := by
  obtain ⟨E, h1, -, h2, h3⟩ := cantor_all_degrees
  obtain ⟨ξ, hξ⟩ : E.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty.1 hE] at h2
    have h0 : packingDim ∅ = 0 := by
      refine le_antisymm (iSup₂_le fun d hd => ?_) bot_le
      have : packingMeasure d ∅ ≤ ∑' _ : ℕ, packingPre d ∅ :=
        iInf₂_le_of_le (fun _ => ∅) (Set.empty_subset _) le_rfl
      rw [hd, tsum_congr fun _ => packingPre_empty _, tsum_zero] at this
      exact absurd this (by simp)
    rw [h0] at h2
    have := ENNReal.ofReal_pos.2 ((by norm_num : (0 : ℝ) < 5 / 8).trans five_eighths_lt)
    exact this.ne h2
  exact ⟨ξ, h1 hξ, (h3 ξ hξ).1, fun n hn => ((h3 ξ hξ).2 n (by omega)).2.2 hn |>.ne'⟩

/-- The points of the Cantor set with different quadratic exponents have positive dimension. -/
theorem dimH_cantor_unequal_pos :
    0 < dimH {ξ ∈ cantorSet | Transcendental ℚ ξ ∧ wExp 2 ξ ≠ wStar 2 ξ} := by
  obtain ⟨E, h1, h2, -, h3⟩ := cantor_example
  refine h2.trans_le (dimH_mono fun ξ hξ => ?_)
  obtain ⟨g1, -, -, g2, g3⟩ := h3 ξ hξ
  refine ⟨h1 hξ, g1, ?_⟩
  rw [g2, g3, Ne, EReal.coe_eq_coe_iff]; norm_num

end CantorMahlerKoksma
