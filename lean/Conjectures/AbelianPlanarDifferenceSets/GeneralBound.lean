import Conjectures.AbelianPlanarDifferenceSets.CountGeneral

/-!
# The bound for noncyclic numerical multiplier groups

Dyadic summation of the two counts.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

theorem dyadic_count {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
    (#((Ico X (2 * X)).filter (fun n => n ∈ ordersNoncyclic)) : ℝ) ≤
      C * (X : ℝ) ^ (3 / 5 + ε) := by
  set δ := min ε 1 / 10 with hδ
  have hδ0 : 0 < δ := by have := lt_min hε one_pos; positivity
  have hδε : 10 * δ ≤ ε := by rw [hδ]; have := min_le_left ε 1; linarith
  have hδ1 : 10 * δ ≤ 1 := by rw [hδ]; have := min_le_right ε 1; linarith
  obtain ⟨B, hB, hT⟩ := sub_bound hδ0
  obtain ⟨A, hA1, hA⟩ := subproduct_sum (σ := 1 / 2 + δ) (by linarith)
  obtain ⟨F, hF1, hF⟩ := powerBound_of_gt (η := 1 / 3 + δ) (by linarith)
  refine ⟨13 * B * A + (4 * F * B + 192 * A * F * B ^ 2 + 768 * A * B ^ 3) + 100000, ?_,
    fun X hX => ?_⟩
  · have : 0 ≤ 13 * B * A + (4 * F * B + 192 * A * F * B ^ 2 + 768 * A * B ^ 3) := by positivity
    linarith
  set N := (Ico X (2 * X)).filter (fun n => n ∈ ordersNoncyclic) with hN
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hP1 : 1 ≤ (X : ℝ) ^ (3 / 5 + ε) := Real.one_le_rpow hX1 (by linarith)
  have hC0 : 0 ≤ 13 * B * A + (4 * F * B + 192 * A * F * B ^ 2 + 768 * A * B ^ 3) := by positivity
  rcases lt_or_ge X 100000 with hsmall | hlarge
  · have h1 : #N ≤ X := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ico]; omega
    have h2 : (#N : ℝ) ≤ 100000 := by exact_mod_cast h1.trans hsmall.le
    nlinarith
  set Y := (X : ℝ) ^ (1 / 5 : ℝ) with hY
  have hY0 : 0 < Y := by positivity
  have hY5 : Y ^ 5 = X := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hY10 : 10 ≤ Y := by
    by_contra h
    have h1 : Y ^ 5 < 10 ^ 5 := pow_lt_pow_left₀ (not_le.1 h) hY0.le (by norm_num)
    rw [hY5] at h1
    have h2 : (100000 : ℝ) ≤ X := by exact_mod_cast hlarge
    norm_num at h1; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hXY : ∀ s : ℝ, (X : ℝ) ^ s = Y ^ (5 * s) := by
    intro s
    rw [← hY5, ← Real.rpow_natCast Y 5, ← Real.rpow_mul hY0.le]; push_cast; rfl
  have hTX := (hT X hX).1
  rw [hXY] at hTX
  have hpow : ∀ (k : ℕ) (e : ℝ), e + k * (5 * δ) ≤ 5 * (3 / 5 + ε) →
      (B * Y ^ (5 * δ)) ^ k * Y ^ e ≤ B ^ k * (X : ℝ) ^ (3 / 5 + ε) := by
    intro k e he
    rw [mul_pow, mul_assoc, hXY]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hmem : ∀ n ∈ N, X ≤ n ∧ n < 2 * X ∧ n ∈ ordersNoncyclic := fun n hn =>
    ⟨(mem_Ico.1 (mem_filter.1 hn).1).1, (mem_Ico.1 (mem_filter.1 hn).1).2, (mem_filter.1 hn).2⟩
  let PM : ℕ → Prop := fun n => ∃ d K, IsSubproduct d K ∧ Y ^ 4 ≤ K ∧
    (K : ℝ) ≤ 10 * Y ^ 6 ∧ K ∣ v n
  let PL : ℕ → Prop := fun n => ∃ d K h₁ h₂ m₁ m₂, TwoLarge n Y d K h₁ h₂ m₁ m₂
  have hsub : N ⊆ N.filter PM ∪ N.filter PL := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hmem n hn
    rcases split hY5 hY10 h1 h2 h3 with h4 | h4
    · exact mem_union_left _ (mem_filter.2 ⟨hn, h4⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hn, h4⟩)
  have hcard : (#N : ℝ) ≤ #(N.filter PM) + #(N.filter PL) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have c1 := middle_count (by linarith) (by linarith) hA1 hA hY5 hY10 hTX (N.filter PM)
    fun n hn => by
      obtain ⟨hn, h⟩ := mem_filter.1 hn
      exact ⟨(hmem n hn).1, (hmem n hn).2.1, h⟩
  have c2 := large_count (by linarith) (by linarith) hA1 hA hF1 (by linarith) hF hY5 hY10 hTX
    (N.filter PL) fun n hn => by
      obtain ⟨hn, h⟩ := mem_filter.1 hn
      exact ⟨(hmem n hn).1, (hmem n hn).2.1, h⟩
  have p1 := mul_le_mul_of_nonneg_left (hpow 1 (6 * (1 / 2 + δ)) (by push_cast; linarith))
    (show 0 ≤ 13 * A by linarith)
  have p2 := mul_le_mul_of_nonneg_left (hpow 1 (2 + 2 * (1 / 3 + δ)) (by push_cast; linarith))
    (show 0 ≤ 4 * F by linarith)
  have p3 := mul_le_mul_of_nonneg_left (hpow 2 (4 * (1 / 2 + δ) + 2 * (1 / 3 + δ))
    (by push_cast; linarith)) (show 0 ≤ 192 * A * F by positivity)
  have p4 := mul_le_mul_of_nonneg_left (hpow 3 (4 * (1 / 2 + δ)) (by push_cast; linarith))
    (show 0 ≤ 768 * A by positivity)
  rw [pow_one] at p1 p2
  nlinarith

/-- For every `ε > 0`, at most `C X ^ (3/5 + ε)` orders up to `X` have a noncyclic numerical
multiplier group. -/
theorem countUpTo_noncyclic_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    (countUpTo ordersNoncyclic X : ℝ) ≤ C * (X : ℝ) ^ (3 / 5 + ε) := by
  obtain ⟨C, hC, h⟩ := dyadic_count (show 0 < ε / 2 by linarith)
  obtain ⟨B, hB, hT⟩ := sub_bound (show 0 < ε / 2 by linarith)
  refine ⟨B * C, by positivity, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX4 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  have h1 := card_le_fibers ((range (X + 1)).filter (fun n => n ∈ ordersNoncyclic))
    (range (Nat.log 2 X + 1)) (Nat.log 2) (fun n hn => by
      have h2 := mem_range.1 (mem_filter.1 hn).1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega))))
    (B := C * (X : ℝ) ^ (3 / 5 + ε / 2)) (by
      intro i hi
      have hi' : 2 ^ i ≤ X := by
        have h2 := mem_range.1 hi
        exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
          (Nat.pow_log_le_self 2 (by omega))
      have h3 : ((range (X + 1)).filter (fun n => n ∈ ordersNoncyclic)).filter
          (fun n => Nat.log 2 n = i) ⊆
          (Ico (2 ^ i) (2 * 2 ^ i)).filter (fun n => n ∈ ordersNoncyclic) := by
        intro n hn
        obtain ⟨hn, he⟩ := mem_filter.1 hn
        have hn2 := (mem_filter.1 hn).2
        have h4 : 2 ≤ n := hn2.1
        refine mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, hn2⟩
        · rw [← he]; exact Nat.pow_log_le_self 2 (by omega)
        · rw [← he]; exact lt_two_mul_two_pow_log
      have h4 := h (2 ^ i) Nat.one_le_two_pow
      calc _ ≤ (#((Ico (2 ^ i) (2 * 2 ^ i)).filter (fun n => n ∈ ordersNoncyclic)) : ℝ) := by
            exact_mod_cast card_le_card h3
        _ ≤ C * ((2 ^ i : ℕ) : ℝ) ^ (3 / 5 + ε / 2) := h4
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi') (by linarith))
  rw [card_range] at h1
  have h2 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ B * (X : ℝ) ^ (ε / 2) := by
    refine le_trans ?_ (hT X hX).2
    have : Nat.log 2 X ≤ Nat.log 2 (100 * X ^ 4) := Nat.log_mono_right (by omega)
    exact_mod_cast Nat.succ_le_succ this
  calc (countUpTo ordersNoncyclic X : ℝ) ≤ _ := h1
    _ ≤ B * (X : ℝ) ^ (ε / 2) * (C * (X : ℝ) ^ (3 / 5 + ε / 2)) := by gcongr
    _ = B * C * ((X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (3 / 5 + ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith)]; congr 2; ring

end AbelianPlanarDifferenceSets
