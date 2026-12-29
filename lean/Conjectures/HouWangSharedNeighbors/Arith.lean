import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Binomial estimates and the concentration inequality

The numerical part of the pair counting lemma: if a sum of binomial coefficients is nearly as large
as possible, every upper index is close to `0` or to `n`.
-/

open Finset

namespace HouWangSharedNeighbors

/-- Binomial coefficients with a slightly smaller top have the full order of magnitude. -/
lemma pow_le_mul_choose (s a : ℕ) :
    ∃ K n₀, 0 < K ∧ ∀ n ≥ n₀, n ^ s ≤ K * (n - a).choose s := by
  refine ⟨2 ^ s * s.factorial, 2 * (a + s), by positivity, fun n hn => ?_⟩
  have h1 := Nat.pow_sub_le_descFactorial (n - a) s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  calc n ^ s ≤ (2 * (n - a + 1 - s)) ^ s := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ s * (n - a + 1 - s) ^ s := mul_pow _ _ _
    _ ≤ 2 ^ s * (s.factorial * (n - a).choose s) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

lemma mul_choose_pred (s n : ℕ) : (s + 1) * (n + 1).choose (s + 1) = (n + 1) * n.choose s := by
  rw [Nat.add_one_mul_choose_eq]; ring

lemma mul_choose_le {s x y : ℕ} (hs : 1 ≤ s) (h : x ≤ y) :
    y * x.choose s ≤ x * y.choose s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rcases x with _ | x
  · simp
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  have h1 := mul_choose_pred s x
  have h2 := mul_choose_pred s y
  have h3 := Nat.choose_le_choose s (show x ≤ y by omega)
  refine Nat.le_of_mul_le_mul_left (c := s + 1) ?_ (by omega)
  calc (s + 1) * ((y + 1) * (x + 1).choose (s + 1))
      = (y + 1) * ((s + 1) * (x + 1).choose (s + 1)) := by ring
    _ = (y + 1) * (x + 1) * x.choose s := by rw [h1]; ring
    _ ≤ (y + 1) * (x + 1) * y.choose s := Nat.mul_le_mul_left _ h3
    _ = (x + 1) * ((s + 1) * (y + 1).choose (s + 1)) := by rw [h2]; ring
    _ = _ := by ring

/-- One term of the sum, in two forms. -/
lemma term_le {s N p : ℕ} (hs : 1 ≤ s) (hp : p ≤ N + 1) :
    (s + 1) * p.choose (s + 1) ≤ p * N.choose s ∧
      (s + 1) * p.choose (s + 1) * N + p * (N + 1 - p) * N.choose s ≤ p * N * N.choose s := by
  rcases p with _ | p
  · simp
  have h1 := mul_choose_pred s p
  have h2 := mul_choose_le hs (show p ≤ N by omega)
  have h3 := Nat.choose_le_choose s (show p ≤ N by omega)
  rw [h1]
  refine ⟨Nat.mul_le_mul_left _ h3, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, N = p + q := ⟨N - p, by omega⟩
  rw [show p + q + 1 - (p + 1) = q by omega]
  have := Nat.mul_le_mul_left (p + 1) h2
  nlinarith

/-- The two-pair term, present only for uniformity four, is absorbed. -/
lemma two_pairs_le {s l g N : ℕ} (hs : 1 ≤ s) (_hl : 1 ≤ l) (hN : 2 ≤ N) (hG : g ≤ l * (N + 1)) :
    2 * (s + 1) * (if s + 3 = 4 then g.choose 2 else 0) + l * g * N.choose s ≤
      4 * l * g * N.choose s := by
  split_ifs with h
  · obtain rfl : s = 1 := by omega
    rw [Nat.choose_one_right]
    rcases g with _ | g
    · simp
    · have h2 : (g + 1).choose 2 * 2 = (g + 1) * g := by
        have := Nat.add_one_mul_choose_eq g 1
        rw [Nat.choose_one_right] at this; exact this.symm
      have h3 : 2 * g ≤ 3 * (l * N) := by nlinarith
      have h4 := Nat.mul_le_mul_left (g + 1) h3
      calc 2 * (1 + 1) * (g + 1).choose 2 + l * (g + 1) * N
          = 2 * ((g + 1).choose 2 * 2) + l * (g + 1) * N := by ring
        _ = (g + 1) * (2 * g) + l * (g + 1) * N := by rw [h2]; ring
        _ ≤ (g + 1) * (3 * (l * N)) + l * (g + 1) * N := Nat.add_le_add_right h4 _
        _ = _ := by ring
  · nlinarith [Nat.zero_le (l * g * N.choose s)]

/-- **Concentration.** -/
theorem concentration {r l : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) (C C' : ℕ) :
    ∃ n₀ B, ∀ n ≥ n₀, ∀ {ι : Type*} (G : Finset ι) (p : ι → ℕ) (U a : ℕ),
      (∀ e ∈ G, p e ≤ n) → ∑ e ∈ G, p e + 2 * l * G.card ≤ U * n → G.card ≤ l * n →
      a ≤ ∑ e ∈ G, (p e).choose (r - 2) + (if r = 4 then G.card.choose 2 else 0) + C * n ^ (r - 3) →
      a ≤ U * n.choose (r - 2) + C * n ^ (r - 3) ∧
      (U * n.choose (r - 2) ≤ a + C' * n ^ (r - 3) → G.card ≤ B ∧
        (∀ e ∈ G, p e ≤ B ∨ n ≤ p e + B) ∧ U ≤ (G.filter fun e => n ≤ p e + B).card) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  have hs : 1 ≤ s := by omega
  obtain ⟨K, n₁, hK, h₁⟩ := pow_le_mul_choose s 1
  obtain ⟨K', n₂, hK', h₂⟩ := pow_le_mul_choose (s + 1) 0
  set B₁ := 2 * (s + 1) * (C + C') * K with hB₁
  set B₂ := (s + 1) * (C' + C + B₁ ^ 2) * K with hB₂
  set B := B₁ + 2 * B₂ with hB
  set n₀ := n₁ + n₂ + 3 + K' * (C' + B₁ * B ^ (s + 1) + B₁ ^ 2 + C) with hn₀
  refine ⟨n₀, B, fun n hn ι G p U a hp hsum hG ha => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [show s + 3 - 2 = s + 1 by omega, show s + 3 - 3 = s by omega] at *
  have hN : 2 ≤ N := by omega
  set Q := N.choose s with hQ
  set g := G.card with hg
  set D := (if s + 3 = 4 then g.choose 2 else 0) with hD
  have hnQ : (s + 1) * (N + 1).choose (s + 1) = (N + 1) * Q := mul_choose_pred s N
  have hpow : (N + 1) ^ s ≤ K * Q := by
    have := h₁ (N + 1) (by omega); rwa [Nat.add_sub_cancel] at this
  have hone : 1 ≤ (N + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have hD1 : 2 * (s + 1) * D + l * g * Q ≤ 4 * l * g * Q := two_pairs_le hs hl hN (by simpa using hG)
  have hD2 : D ≤ g ^ 2 := by
    rw [hD]; split_ifs
    · exact Nat.choose_le_pow _ _
    · simp
  clear_value D
  have t1 : (s + 1) * ∑ e ∈ G, (p e).choose (s + 1) ≤ (∑ e ∈ G, p e) * Q := by
    rw [mul_sum, sum_mul]; exact sum_le_sum fun e he => (term_le hs (hp e he)).1
  have hsumQ := Nat.mul_le_mul_right Q hsum
  have key : 2 * (s + 1) * a + l * g * Q ≤
      2 * (s + 1) * (U * (N + 1).choose (s + 1) + C * (N + 1) ^ s) := by
    have h1 := Nat.mul_le_mul_left (2 * (s + 1)) ha
    have h2 : U * ((s + 1) * (N + 1).choose (s + 1)) = U * ((N + 1) * Q) := by rw [hnQ]
    linarith
  refine ⟨?_, fun hlow => ?_⟩
  · refine Nat.le_of_mul_le_mul_left (c := 2 * (s + 1)) ?_ (by omega)
    exact le_trans (Nat.le_add_right _ _) key
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h] at hpow; omega
    · exact h
  have hgB : g ≤ B₁ := by
    have h1 := Nat.mul_le_mul_left (2 * (s + 1)) hlow
    have h2 : l * g * Q ≤ 2 * (s + 1) * (C + C') * (N + 1) ^ s := by linarith
    have h3 := Nat.mul_le_mul_left (2 * (s + 1) * (C + C')) hpow
    have h4 : g * Q ≤ B₁ * Q := by
      have : g * Q ≤ l * g * Q := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hl
      rw [hB₁]; linarith
    exact Nat.le_of_mul_le_mul_right h4 hQ0
  have hDB : D ≤ B₁ ^ 2 * (N + 1) ^ s :=
    (hD2.trans (Nat.pow_le_pow_left hgB 2)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have t2 : (s + 1) * (∑ e ∈ G, (p e).choose (s + 1)) * N +
      (∑ e ∈ G, p e * (N + 1 - p e)) * Q ≤ (∑ e ∈ G, p e) * N * Q := by
    rw [mul_sum, sum_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun e he => (term_le hs (hp e he)).2
  have hloss : ∑ e ∈ G, p e * (N + 1 - p e) ≤ B₂ * N := by
    have h1 := Nat.mul_le_mul_left ((s + 1) * N) (hlow.trans (Nat.add_le_add_right ha _))
    have h2 : (∑ e ∈ G, p e) * N * Q ≤ U * (N + 1) * N * Q := by
      gcongr; omega
    have h3 : (s + 1) * N * (U * (N + 1).choose (s + 1)) = U * (N + 1) * N * Q := by
      rw [show (s + 1) * N * (U * (N + 1).choose (s + 1)) =
        U * N * ((s + 1) * (N + 1).choose (s + 1)) by ring, hnQ]; ring
    have h4 : (∑ e ∈ G, p e * (N + 1 - p e)) * Q ≤
        (s + 1) * N * (D + C * (N + 1) ^ s + C' * (N + 1) ^ s) := by linarith
    have h5 : D + C * (N + 1) ^ s + C' * (N + 1) ^ s ≤ (C' + C + B₁ ^ 2) * (K * Q) := by
      calc _ ≤ (C' + C + B₁ ^ 2) * (N + 1) ^ s := by linarith
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
    have h6 := Nat.mul_le_mul_left ((s + 1) * N) h5
    refine Nat.le_of_mul_le_mul_right (c := Q) ?_ hQ0
    calc _ ≤ _ := h4.trans h6
      _ = B₂ * N * Q := by rw [hB₂]; ring
  have hsplit : ∀ e ∈ G, p e ≤ B ∨ N + 1 ≤ p e + B := by
    intro e he
    have h1 : p e * (N + 1 - p e) ≤ B₂ * N :=
      (single_le_sum (f := fun e => p e * (N + 1 - p e)) (fun _ _ => Nat.zero_le _) he).trans hloss
    obtain ⟨q, hq⟩ : ∃ q, N + 1 = p e + q := ⟨_, (Nat.add_sub_cancel' (hp e he)).symm⟩
    rw [show N + 1 - p e = q by omega] at h1
    by_contra hcon; push Not at hcon
    have c1 : 2 * B₂ + 1 ≤ p e := by omega
    have c2 : 2 * B₂ + 1 ≤ q := by omega
    rcases le_total (p e) q with h | h
    · have := Nat.mul_le_mul_right q c1
      have := Nat.mul_le_mul_left B₂ (show N ≤ 2 * q by omega)
      linarith
    · have := Nat.mul_le_mul_left (p e) c2
      have := Nat.mul_le_mul_left B₂ (show N ≤ 2 * p e by omega)
      linarith
  refine ⟨by omega, hsplit, ?_⟩
  by_contra hcon; push Not at hcon
  set b := (G.filter fun e => N + 1 ≤ p e + B).card with hb
  have h1 : ∑ e ∈ G, (p e).choose (s + 1) ≤ b * (N + 1).choose (s + 1) + g * B ^ (s + 1) := by
    rw [← sum_filter_add_sum_filter_not G (fun e => N + 1 ≤ p e + B)]
    refine Nat.add_le_add ?_ ?_
    · rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun e he => Nat.choose_le_choose _ (hp e (mem_filter.mp he).1)
    · refine (sum_le_card_nsmul _ _ (B ^ (s + 1)) fun e he => ?_).trans ?_
      · obtain ⟨he, hn⟩ := mem_filter.mp he
        exact (Nat.choose_le_pow _ _).trans
          (Nat.pow_le_pow_left ((hsplit e he).resolve_right hn) _)
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have h2 : (N + 1).choose (s + 1) ≤ (C' + B₁ * B ^ (s + 1) + B₁ ^ 2 + C) * (N + 1) ^ s := by
    have h3 : (b + 1) * (N + 1).choose (s + 1) ≤ U * (N + 1).choose (s + 1) :=
      Nat.mul_le_mul_right _ hcon
    have h4 : g * B ^ (s + 1) ≤ B₁ * B ^ (s + 1) * (N + 1) ^ s :=
      (Nat.mul_le_mul_right _ hgB).trans (Nat.le_mul_of_pos_right _ (by omega))
    linarith
  have h3 := h₂ (N + 1) (by omega)
  rw [Nat.sub_zero, pow_succ] at h3
  have h4 := h3.trans (Nat.mul_le_mul_left K' h2)
  have h5 : (N + 1) ^ s * (N + 1) ≤
      (N + 1) ^ s * (K' * (C' + B₁ * B ^ (s + 1) + B₁ ^ 2 + C)) := by
    calc _ ≤ _ := h4
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left h5 (by omega)
  omega

end HouWangSharedNeighbors
