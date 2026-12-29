import Conjectures.BugeaudLacunaryIrrationality.Approx

/-!
# Estimate (3) of `PROOF.md`

`approx_of_choice`: from a choice of shifts and coefficients (Steps 1–2) whose surviving
groups starting past `m` all start at positions `≥ T`, with `T ≤ H m + 1`, we obtain
integers `p, q` with
`0 < q ≤ H² 2^(m + H² |W|)` and `|ξ - p/q| ≤ 16 H² 2^(-T)`.
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset
open scoped Classical

theorem approx_of_choice {n : ℕ → ℕ} (hn : StrictMono n) {m H T : ℕ} (hH : 8 ≤ H)
    (hT : T ≤ H * m + 1) {S : Finset ℕ} {c : ℕ → ℤ} (hch : Choices (window n m H) S c m H)
    (hsurv : ∀ l r, Component ((S ×ˢ window n m H).image fun p => p.1 + p.2) H l r → m < l →
      (∑ p ∈ (S ×ˢ window n m H).filter (fun p => l ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r),
        c p.1 * 2 ^ (r - (p.1 + p.2))) ≠ 0 → T ≤ l) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧
      (q : ℝ) ≤ (H : ℝ) ^ 2 * 2 ^ (m + H * (H * (window n m H).card)) ∧
      |binarySum n - p / q| ≤ 16 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by
  obtain ⟨-, hcard, hS, hlead⟩ := hch
  set W := window n m H
  have hc : ∀ s ∈ S, (c s).natAbs ≤ H := fun s hs => (hS s hs).2.2.1
  have hsm : ∀ s ∈ S, H * s + m ≤ H * m := fun s hs => (hS s hs).1
  have hsm' : ∀ s ∈ S, s ≤ m := fun s hs => by
    have := hsm s hs
    by_contra h; push Not at h
    have : H * m < H * s := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega
  obtain ⟨K, hK, hsplit⟩ := split_window hn m H
  set F := (range K).filter (fun j => ¬ m < H * n j)
  set E := ∑ j ∈ F, (2 : ℝ)⁻¹ ^ n j
  set Tl := ∑' j, (2 : ℝ)⁻¹ ^ n (j + K)
  set P := S ×ˢ W
  set U := P.image fun p => p.1 + p.2
  set G := P.filter fun p => (grp U H (p.1 + p.2)).1 ≤ m
  set Z := P.filter fun p => ¬ (grp U H (p.1 + p.2)).1 ≤ m
  set Q0 := ∑ s ∈ S, (c s : ℝ) * (2⁻¹) ^ s
  set P0 := Q0 * E + ∑ p ∈ G, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)
  have hQW : Q0 * ∑ x ∈ W, (2 : ℝ)⁻¹ ^ x = ∑ p ∈ P, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add]; ring
  have hdiff : Q0 * binarySum n - P0
      = ∑ p ∈ Z, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2) + Q0 * Tl := by
    rw [hsplit, mul_add, mul_add, hQW,
      ← Finset.sum_filter_add_sum_filter_not P (fun p => (grp U H (p.1 + p.2)).1 ≤ m)]
    ring
  have hQ : 1 / 4 ≤ |Q0| := quarter_le_abs_Q hH hcard hc hlead
  have hQup : |Q0| ≤ (H : ℝ) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => ?_).trans
      (sum_abs_c_le hcard hc))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ s)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have herr : |Q0 * binarySum n - P0| ≤ 4 * (H : ℝ) ^ 2 * (2⁻¹) ^ T := by
    rw [hdiff]
    have h1 := (late_bound W S c H m T hsurv).trans (high_positions_bound W S c H T hcard hc)
    have h2 : |Q0 * Tl| ≤ (H : ℝ) ^ 2 * (2 * (2⁻¹) ^ T) := by
      rw [abs_mul, abs_of_pos (tail_pos hn K)]
      refine mul_le_mul hQup ((tail_le hn K).trans ?_) (tail_pos hn K).le (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
    calc _ ≤ |∑ p ∈ Z, (c p.1 : ℝ) * (2⁻¹) ^ (p.1 + p.2)| + |Q0 * Tl| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- integrality
  set D := m + H * (H * W.card)
  have hUcard : U.card ≤ H * W.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]; exact Nat.mul_le_mul_right _ hcard
  obtain ⟨zQ, hzQ⟩ := dyadic_sum_int S c (fun s => s) D
    (fun s hs => (hsm' s hs).trans (Nat.le_add_right _ _))
  replace hzQ : (2 : ℝ) ^ D * Q0 = zQ := hzQ
  have hE : Q0 * E = ∑ q ∈ S ×ˢ F, (c q.1 : ℝ) * (2⁻¹) ^ (q.1 + n q.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add]; ring
  obtain ⟨z1, hz1⟩ := dyadic_sum_int (S ×ˢ F) (fun q => c q.1) (fun q => q.1 + n q.2) D
    (by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      have h3 := (Finset.mem_filter.1 hq2).2
      have h4 := hsm q.1 hq1
      have : H * (q.1 + n q.2) ≤ H * m := by rw [mul_add]; omega
      have : q.1 + n q.2 ≤ m := Nat.le_of_mul_le_mul_left this (by omega)
      omega)
  obtain ⟨z2, hz2⟩ := dyadic_sum_int G (fun p => c p.1) (fun p => p.1 + p.2) D
    (by
      intro p hp
      obtain ⟨hpP, hpm⟩ := Finset.mem_filter.1 hp
      have hu : p.1 + p.2 ∈ U := Finset.mem_image_of_mem (fun p => p.1 + p.2) hpP
      obtain ⟨hC, -, h3⟩ := grp_spec (H := H) hu
      have := hC.diam_le
      have : H * U.card ≤ H * (H * W.card) := Nat.mul_le_mul_left _ hUcard
      show p.1 + p.2 ≤ m + H * (H * W.card)
      omega)
  have hP0 : (2 : ℝ) ^ D * P0 = ((z1 + z2 : ℤ) : ℝ) := by
    simp only [P0]; rw [mul_add, hE, hz1, hz2]; push_cast; ring
  have hQne : Q0 ≠ 0 := by intro h; rw [h, abs_zero] at hQ; norm_num at hQ
  have hzQ0 : zQ ≠ 0 := by
    intro h; rw [h, Int.cast_zero] at hzQ
    rcases mul_eq_zero.1 hzQ with h' | h'
    · exact absurd h' (by positivity)
    · exact hQne h'
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hfrac : ∀ p q : ℤ, (q : ℝ) = 2 ^ D * Q0 → (p : ℝ) = 2 ^ D * P0 →
      (p : ℝ) / q = P0 / Q0 := by
    intro p q hq hp; rw [hq, hp, mul_div_mul_left _ _ hD.ne']
  refine ⟨if 0 < zQ then z1 + z2 else -(z1 + z2), zQ.natAbs, Int.natAbs_pos.2 hzQ0, ?_, ?_⟩
  · have : ((zQ.natAbs : ℕ) : ℝ) = 2 ^ D * |Q0| := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← hzQ, abs_mul, abs_of_pos hD]
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right hQup hD.le
  · have hpq : (((if 0 < zQ then z1 + z2 else -(z1 + z2) : ℤ) : ℝ) / ((zQ.natAbs : ℕ) : ℝ))
        = P0 / Q0 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      split_ifs with hpos
      · rw [abs_of_pos (by exact_mod_cast hpos)]
        exact hfrac _ _ hzQ.symm hP0.symm
      · rw [abs_of_neg (by exact_mod_cast (lt_of_le_of_ne (not_lt.1 hpos) hzQ0)), Int.cast_neg,
          neg_div_neg_eq]
        exact hfrac _ _ hzQ.symm hP0.symm
    rw [hpq]
    have : binarySum n - P0 / Q0 = (Q0 * binarySum n - P0) / Q0 := by field_simp
    rw [this, abs_div, div_le_iff₀ (abs_pos.2 hQne)]
    have h0 : (0 : ℝ) ≤ (H : ℝ) ^ 2 * (2⁻¹) ^ T := by positivity
    nlinarith [abs_nonneg Q0]

end BugeaudLacunaryIrrationality
