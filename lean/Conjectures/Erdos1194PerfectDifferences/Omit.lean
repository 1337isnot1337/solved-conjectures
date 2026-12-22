import Conjectures.Erdos1194PerfectDifferences.Endpoints

/-!
# Erdős #1194: labels omitted by the identifier condition

Labels of level `k` that are multiples of `q^{eL k}` are not used.  There are at most
`(9q)^{k - k/4000} / 2` of them, half of the omission budget of `Primary`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace Erdos1194PerfectDifferences

/-- At most `N / Q + 1` multiples of `Q` lie below `N`. -/
theorem card_multiples_le (N Q : ℕ) :
    ((range N).filter (fun n => n % Q = 0)).card ≤ N / Q + 1 := by
  calc ((range N).filter (fun n => n % Q = 0)).card
      ≤ ((range (N / Q + 1)).image (· * Q)).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_range] at hn
        simp only [mem_image, mem_range]
        refine ⟨n / Q, ?_, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn.2)⟩
        have := Nat.div_le_div_right (c := Q) hn.1.le
        omega
    _ ≤ (range (N / Q + 1)).card := card_image_le
    _ = N / Q + 1 := card_range _

theorem eL_ge {k : ℕ} (hk : k0s ≤ k) : k ≤ 2100 * eL k + 2100 := by
  have h2 := two_le_blkOf hk
  have h3 := lt_Bk_blkOf_succ k
  unfold eL tE
  rw [show blkOf k - 2 + 3 = blkOf k + 1 by omega]
  omega

variable {q : ℕ} (hq : 2 ^ Gq ≤ q)
include hq

/-- Labels of level `k` excluded by the identifier condition. -/
theorem card_not_Lab_le {k : ℕ} (hk : k0s ≤ k) :
    ((levelSet (9 * q) k).filter (fun n => n ∉ Lab q k)).card ≤
      (9 * q) ^ (k - k / 4000) / 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hB := B0_le_of_k0s hk
  set a := k / 4000
  set M := (9 * q) ^ (k - a)
  set Q := q ^ eL k
  have hQ : 0 < Q := by positivity
  have hsub : (levelSet (9 * q) k).filter (fun n => n ∉ Lab q k) ⊆
      (range ((9 * q) ^ k)).filter (fun n => n % Q = 0) := by
    intro n hn
    simp only [Lab, levelSet, mem_filter, mem_range, not_and, not_not] at hn ⊢
    exact ⟨hn.1.1, hn.2 hn.1⟩
  refine le_trans (card_le_card hsub) (le_trans (card_multiples_le _ _) ?_)
  -- `Q ≥ 4 · 9^a · q^a`
  have hb : 4 * 9 ^ a ≤ q ^ ((4 * a + 4) / Gq + 1) := by
    calc 4 * 9 ^ a ≤ 4 * 16 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (4 * a + 2) := by rw [pow_add, pow_mul]; norm_num; ring
      _ ≤ 2 ^ (4 * a + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q ^ ((4 * a + 4) / Gq + 1) := two_pow_le_q_pow hq _
  have he := eL_ge hk
  have hexp : a + ((4 * a + 4) / Gq + 1) ≤ eL k := by
    have : (4 * a + 4) / Gq ≤ (4 * a + 4) / 1000000000 := Nat.div_le_div_left (by rw [Gq_def]; norm_num)
      (by norm_num)
    unfold B0 at hB
    omega
  have hQ' : 4 * (9 ^ a * q ^ a) ≤ Q := by
    calc 4 * (9 ^ a * q ^ a) = q ^ a * (4 * 9 ^ a) := by ring
      _ ≤ q ^ a * q ^ ((4 * a + 4) / Gq + 1) := Nat.mul_le_mul_left _ hb
      _ = q ^ (a + ((4 * a + 4) / Gq + 1)) := by rw [← pow_add]
      _ ≤ Q := Nat.pow_le_pow_right hq0 hexp
  have hN : (9 * q) ^ k = M * (9 ^ a * q ^ a) := by
    rw [← mul_pow, ← pow_add]; congr 1; omega
  have hpos : 0 < 9 ^ a * q ^ a := by positivity
  have h1 : (9 * q) ^ k / Q ≤ M / 4 := by
    calc (9 * q) ^ k / Q ≤ (9 * q) ^ k / (4 * (9 ^ a * q ^ a)) :=
          Nat.div_le_div_left hQ' (by positivity)
      _ = M / 4 := by
          rw [hN, mul_comm 4, mul_comm M, Nat.mul_div_mul_left _ _ hpos]
  have hM : 4 ≤ M := by
    have : 9 ≤ 9 * q := by omega
    calc 4 ≤ 9 := by norm_num
      _ ≤ (9 * q) ^ 1 := by simpa using this
      _ ≤ M := Nat.pow_le_pow_right (by omega) (by unfold B0 at hB; omega)
  omega

end Erdos1194PerfectDifferences
