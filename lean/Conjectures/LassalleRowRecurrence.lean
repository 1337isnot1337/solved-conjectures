/-
Adapted from pmaster's Lean proof of the Lassalle refinement (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/blob/7d1633914c8c93173906c5541d67d887a6c3c6d7/proofs/arxiv-1809.01340.lean
See lean/LICENSE-formalpedia for the Apache 2.0 terms.
Ported to Lean 4.35. Uses the existing catalogue definitions and certificates.
The Bernstein stencil, box coverage and finite-row framework are due to
Cinna Davis, solved-conjectures #466 (MIT).
-/

import Conjectures.LassalleCatalanQuotient
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

-- Module: Conjectures.LassalleQuotientRecurrence
namespace LassalleRefinement

/-- Hockey-stick binomial identity: `∑_{t=0}^N t.choose A = (N+1).choose (A+1)`. -/
theorem sum_range_choose_upper (A : ℕ) :
    ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), t.choose A = (N + 1).choose (A + 1)
  | 0 => by
    rw [Finset.sum_range_one]
    cases A with
    | zero => simp
    | succ A =>
      rw [Nat.choose_zero_succ]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_range_choose_upper A N, add_comm]
    exact (Nat.choose_succ_succ (N + 1) A).symm

/-- Upper-index Chu-Vandermonde identity:
    `∑_{t=0}^N (t.choose A) * ((N - t).choose B) = (N + 1).choose (A + B + 1)`. -/
theorem sum_choose_mul_choose (A : ℕ) :
    ∀ (N B : ℕ), ∑ t ∈ Finset.range (N + 1), t.choose A * (N - t).choose B = (N + 1).choose (A + B + 1)
  | 0, B => by
    rw [Finset.sum_range_one, Nat.sub_zero]
    cases A with
    | zero =>
      cases B with
      | zero => simp
      | succ B =>
        rw [Nat.choose_zero_right, one_mul, Nat.choose_zero_succ, Nat.zero_add]
        exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ A =>
      rw [Nat.choose_zero_succ, zero_mul]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | N + 1, 0 => by
    simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
    exact sum_range_choose_upper A (N + 1)
  | N + 1, B + 1 => by
    rw [Finset.sum_range_succ _ (N + 1), Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
    have hpas : ∑ t ∈ Finset.range (N + 1), t.choose A * (N + 1 - t).choose (B + 1) =
        (∑ t ∈ Finset.range (N + 1), t.choose A * (N - t).choose (B + 1)) +
        (∑ t ∈ Finset.range (N + 1), t.choose A * (N - t).choose B) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [show N + 1 - t = (N - t) + 1 by omega, Nat.choose_succ_succ, mul_add]
      ring
    rw [hpas, sum_choose_mul_choose A N (B + 1), sum_choose_mul_choose A N B]
    rw [show A + (B + 1) + 1 = (A + B + 1) + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (N + 1) (A + B + 1)).symm

/-- Signed Catalan convolution identity:
    `∑_{p=0}^m signedCatalan p * signedCatalan (m - p) = - signedCatalan (m + 1)`. -/
theorem signedCatalan_conv (m : ℕ) :
    ∑ p ∈ Finset.range (m + 1), signedCatalan p * signedCatalan (m - p) = - signedCatalan (m + 1) := by
  simp_rw [signedCatalan_eq]
  have hterm : ∑ p ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ p * (catalan p : ℤ)) * ((-1 : ℤ) ^ (m - p) * (catalan (m - p) : ℤ)) =
      (-1 : ℤ) ^ m * (∑ p ∈ Finset.range (m + 1), (catalan p * catalan (m - p) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.mp hp
    have hpow : (-1 : ℤ) ^ p * (-1 : ℤ) ^ (m - p) = (-1 : ℤ) ^ m := by
      rw [← pow_add]; congr 1; omega
    calc
      ((-1 : ℤ) ^ p * (catalan p : ℤ)) * ((-1 : ℤ) ^ (m - p) * (catalan (m - p) : ℤ))
        = ((-1 : ℤ) ^ p * (-1 : ℤ) ^ (m - p)) * ((catalan p : ℤ) * (catalan (m - p) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ m * ((catalan p : ℤ) * (catalan (m - p) : ℤ)) := by rw [hpow]
  rw [hterm, ← Nat.cast_sum, ← Fin.sum_univ_eq_sum_range, ← catalan_succ, pow_succ]
  ring

/-- Row sum of `quotientRow j` equals the `(2j + 1)`-th Lassalle cumulant
    `∑_{m=0}^j (- signedCatalan (m + 1)) * ((2j + 1).choose (2m + 1)) * inverseCatalan (j - m)`. -/
theorem quotientRow_rowSum_eq_cumulant (j : ℕ) :
    ∑ t ∈ Finset.range (2 * j + 1), quotientRow j t =
      ∑ m ∈ Finset.range (j + 1),
        (- signedCatalan (m + 1)) * ((2 * j + 1).choose (2 * m + 1) : ℤ) * inverseCatalan (j - m) := by
  have hexp : ∀ t ∈ Finset.range (2 * j + 1),
      quotientRow j t = ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1 - p),
        (t.choose (2 * p) : ℤ) * ((2 * j - t).choose (2 * q) : ℤ) *
        signedCatalan p * signedCatalan q * inverseCatalan (j - p - q) := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    unfold quotientRow
    simp_rw [chooseFast_eq]
    calc
      _ = ∑ p ∈ Finset.range (t / 2 + 1), ∑ q ∈ Finset.range (j + 1 - p),
            (t.choose (2 * p) : ℤ) * ((2 * j - t).choose (2 * q) : ℤ) *
            signedCatalan p * signedCatalan q * inverseCatalan (j - p - q) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_range.mp hp
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro q _ hq
        have hgt : 2 * j - t < 2 * q := by simp only [Finset.mem_range] at hq; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro p _ hp
        have hgt : t < 2 * p := by simp only [Finset.mem_range] at hp; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  -- Swap `t` inside `q` as well
  have hswap : ∑ p ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (2 * j + 1),
      ∑ q ∈ Finset.range (j + 1 - p),
        (t.choose (2 * p) : ℤ) * ((2 * j - t).choose (2 * q) : ℤ) *
        signedCatalan p * signedCatalan q * inverseCatalan (j - p - q) =
      ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1 - p),
        ((2 * j + 1).choose (2 * (p + q) + 1) : ℤ) *
        (signedCatalan p * signedCatalan q) * inverseCatalan (j - (p + q)) := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    have hchu := congrArg (fun x : ℕ => (x : ℤ)) (sum_choose_mul_choose (2 * p) (2 * j) (2 * q))
    push_cast at hchu
    rw [show 2 * p + 2 * q + 1 = 2 * (p + q) + 1 by omega] at hchu
    rw [show j - p - q = j - (p + q) by omega]
    calc
      ∑ t ∈ Finset.range (2 * j + 1),
          (t.choose (2 * p) : ℤ) * ((2 * j - t).choose (2 * q) : ℤ) *
          signedCatalan p * signedCatalan q * inverseCatalan (j - (p + q))
        = (∑ t ∈ Finset.range (2 * j + 1), (t.choose (2 * p) : ℤ) * ((2 * j - t).choose (2 * q) : ℤ)) *
          ((signedCatalan p * signedCatalan q) * inverseCatalan (j - (p + q))) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _; ring
      _ = _ := by rw [hchu]; ring
  rw [hswap]
  -- Regroup triangle `(p, q)` with `p + q ≤ j` by `m = p + q`
  have htri : ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1 - p),
      ((2 * j + 1).choose (2 * (p + q) + 1) : ℤ) *
      (signedCatalan p * signedCatalan q) * inverseCatalan (j - (p + q)) =
      ∑ m ∈ Finset.range (j + 1), ∑ p ∈ Finset.range (m + 1),
        ((2 * j + 1).choose (2 * (p + (m - p)) + 1) : ℤ) *
        (signedCatalan p * signedCatalan (m - p)) * inverseCatalan (j - (p + (m - p))) := by
    classical
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      dsimp only at h1 h2; subst h2
      have : q1 = q2 := by omega
      subst this; rfl
    · rintro ⟨m, p⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      refine ⟨⟨p, m - p⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · have hp : p + (m - p) = m := by omega
        dsimp only
        rw [hp]
    · rintro ⟨p, q⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      have hq : p + q - p = q := by omega
      rw [hq]
  rw [htri]
  apply Finset.sum_congr rfl
  intro m _
  have hm_eq : ∑ p ∈ Finset.range (m + 1),
      ((2 * j + 1).choose (2 * (p + (m - p)) + 1) : ℤ) *
      (signedCatalan p * signedCatalan (m - p)) * inverseCatalan (j - (p + (m - p))) =
      (∑ p ∈ Finset.range (m + 1), signedCatalan p * signedCatalan (m - p)) *
      (((2 * j + 1).choose (2 * m + 1) : ℤ) * inverseCatalan (j - m)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_range.mp hp
    rw [show p + (m - p) = m by omega]
    ring
  rw [hm_eq, signedCatalan_conv]
  ring

end LassalleRefinement

-- Module: Conjectures.LassalleQuotientRowRecurrence
namespace LassalleRefinement

theorem quotientRow_zero_zero : quotientRow 0 0 = 1 := by
  decide +kernel

/-- Defining convolution identity of `inverseCatalan`: `F * U = 1`. -/
theorem inverseCatalan_conv (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1),
      ((2 * d).choose (2 * i) : ℤ) * signedCatalan i * inverseCatalan (d - i) =
    if d = 0 then 1 else 0 := by
  cases d with
  | zero =>
    simp [signedCatalan, chooseFast, inverseCatalan_zero]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Finset.sum_range_succ']
    have h0 : ((2 * (k + 1)).choose (2 * 0) : ℤ) * signedCatalan 0 * inverseCatalan (k + 1 - 0) =
        inverseCatalan (k + 1) := by
      simp [signedCatalan, chooseFast]
    rw [h0, ← Fin.sum_univ_eq_sum_range]
    have hsucc := inverseCatalan_succ k
    simp_rw [chooseFast_eq] at hsucc
    linarith

theorem quotientRow_right_zero (k : ℕ) : quotientRow (k + 1) (2 * (k + 1)) = 0 := by
  unfold quotientRow
  simp_rw [chooseFast_eq]
  rw [show (2 * (k + 1)) / 2 + 1 = (k + 1) + 1 by omega,
      show (2 * (k + 1) - 2 * (k + 1)) / 2 + 1 = 1 by omega]
  have hinner : ∀ i ∈ Finset.range (k + 1 + 1),
      ∑ j ∈ Finset.range 1,
        ((2 * (k + 1)).choose (2 * i) : ℤ) * ((2 * (k + 1) - 2 * (k + 1)).choose (2 * j) : ℤ) *
        signedCatalan i * signedCatalan j * inverseCatalan (k + 1 - i - j) =
      ((2 * (k + 1)).choose (2 * i) : ℤ) * signedCatalan i * inverseCatalan (k + 1 - i) := by
    intro i _
    rw [Finset.sum_range_one]
    simp [signedCatalan, chooseFast]
  rw [Finset.sum_congr rfl hinner, inverseCatalan_conv (k + 1), ite_eq_right (Nat.succ_ne_zero k)]

/-- Lower-index Vandermonde identity on `Finset.range`. -/
theorem vandermonde_range :
    ∀ (A B N : ℕ), ∑ p ∈ Finset.range (N + 1), A.choose p * B.choose (N - p) = (A + B).choose N
  | 0, B, N => by
    rw [Nat.zero_add, Finset.sum_eq_single 0]
    · simp
    · intro p _ hp
      cases p with
      | zero => contradiction
      | succ p => simp
    · simp
  | A + 1, B, 0 => by simp
  | A + 1, B, N + 1 => by
    rw [Finset.sum_range_succ']
    have hpas : ∑ k ∈ Finset.range (N + 1), (A + 1).choose (k + 1) * B.choose (N + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (N + 1), A.choose (k + 1) * B.choose (N - k)) +
        (∑ k ∈ Finset.range (N + 1), A.choose k * B.choose (N - k)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ A k, add_mul, add_comm]
    have hshift : (∑ k ∈ Finset.range (N + 1), A.choose (k + 1) * B.choose (N - k)) +
        (A + 1).choose 0 * B.choose (N + 1 - 0) =
        ∑ p ∈ Finset.range (N + 2), A.choose p * B.choose (N + 1 - p) := by
      rw [Finset.sum_range_succ' _ (N + 1)]
      simp
    calc
      (∑ k ∈ Finset.range (N + 1), (A + 1).choose (k + 1) * B.choose (N + 1 - (k + 1))) +
          (A + 1).choose 0 * B.choose (N + 1 - 0)
        = ((∑ k ∈ Finset.range (N + 1), A.choose (k + 1) * B.choose (N - k)) +
            (A + 1).choose 0 * B.choose (N + 1 - 0)) +
          (∑ k ∈ Finset.range (N + 1), A.choose k * B.choose (N - k)) := by
            rw [hpas]; ring
      _ = (A + B).choose (N + 1) + (A + B).choose N := by
            rw [hshift, vandermonde_range A B (N + 1), vandermonde_range A B N]
      _ = (A + 1 + B).choose (N + 1) := by
            rw [show A + 1 + B = (A + B) + 1 by omega, Nat.choose_succ_succ, add_comm]

/-- Trinomial-Vandermonde collapse used for both `unrestricted` and `subtracted` sums. -/
theorem sum_trinom_vandermonde (A B M u v : ℕ) (huv : u + v ≤ M) :
    ∑ p ∈ Finset.range (M + 1),
      (A.choose p * p.choose u) * (B.choose (M - p) * (M - p).choose v) =
    A.choose u * B.choose v * (A - u + (B - v)).choose (M - u - v) := by
  by_cases hu : u ≤ A
  · by_cases hv : v ≤ B
    · rw [show M + 1 = u + ((M - u - v + 1) + v) by omega, Finset.sum_range_add, Finset.sum_range_add]
      have hhead : ∑ p ∈ Finset.range u,
          (A.choose p * p.choose u) * (B.choose (M - p) * (M - p).choose v) = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hp)]; simp
      have htail : ∑ r ∈ Finset.range v,
          (A.choose (u + (M - u - v + 1 + r)) * (u + (M - u - v + 1 + r)).choose u) *
          (B.choose (M - (u + (M - u - v + 1 + r))) *
            (M - (u + (M - u - v + 1 + r))).choose v) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [Nat.choose_eq_zero_of_lt (show M - (u + (M - u - v + 1 + r)) < v by omega)]; simp
      rw [hhead, htail, zero_add, add_zero]
      calc
        ∑ k ∈ Finset.range (M - u - v + 1),
            (A.choose (u + k) * (u + k).choose u) *
            (B.choose (M - (u + k)) * (M - (u + k)).choose v)
          = ∑ k ∈ Finset.range (M - u - v + 1),
              (A.choose u * B.choose v) *
              ((A - u).choose k * (B - v).choose (M - u - v - k)) := by
            apply Finset.sum_congr rfl; intro k hk
            have hk' := Finset.mem_range.mp hk
            have h1 : A.choose (u + k) * (u + k).choose u = A.choose u * (A - u).choose k := by
              rw [Nat.choose_mul (Nat.le_add_right u k), Nat.add_sub_cancel_left]
            have h2 : B.choose (M - (u + k)) * (M - (u + k)).choose v =
                B.choose v * (B - v).choose (M - u - v - k) := by
              rw [Nat.choose_mul (by omega), show M - (u + k) - v = M - u - v - k by omega]
            rw [h1, h2]; ring
        _ = (A.choose u * B.choose v) *
              ∑ k ∈ Finset.range (M - u - v + 1),
                (A - u).choose k * (B - v).choose (M - u - v - k) := by
            rw [← Finset.mul_sum]
        _ = A.choose u * B.choose v * (A - u + (B - v)).choose (M - u - v) := by
            rw [vandermonde_range]
    · rw [Nat.choose_eq_zero_of_lt (by omega : B < v), mul_zero, zero_mul]
      apply Finset.sum_eq_zero; intro p _
      by_cases hmp : M - p ≤ B
      · rw [Nat.choose_eq_zero_of_lt (by omega : M - p < v)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : B < M - p)]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : A < u), zero_mul, zero_mul]
    apply Finset.sum_eq_zero; intro p _
    by_cases hp : p ≤ A
    · rw [Nat.choose_eq_zero_of_lt (by omega : p < u)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : A < p)]; simp

/-- Uniform expansion of `quotientRow i p` for `p ≤ 2 * i`. -/
theorem quotientRow_expand_uniform {i p : ℕ} (hp : p ≤ 2 * i) :
    quotientRow i p = ∑ α ∈ Finset.range (i + 1), ∑ β ∈ Finset.range (i + 1 - α),
      (p.choose (2 * α) : ℤ) * ((2 * i - p).choose (2 * β) : ℤ) *
      signedCatalan α * signedCatalan β * inverseCatalan (i - α - β) := by
  unfold quotientRow
  simp_rw [chooseFast_eq]
  calc
    _ = ∑ α ∈ Finset.range (p / 2 + 1), ∑ β ∈ Finset.range (i + 1 - α),
          (p.choose (2 * α) : ℤ) * ((2 * i - p).choose (2 * β) : ℤ) *
          signedCatalan α * signedCatalan β * inverseCatalan (i - α - β) := by
      apply Finset.sum_congr rfl; intro α hα
      have hα' := Finset.mem_range.mp hα
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro β _ hβ
      have hgt : 2 * i - p < 2 * β := by simp only [Finset.mem_range] at hβ; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro α _ hα
      have hgt : p < 2 * α := by simp only [Finset.mem_range] at hα; omega
      simp [Nat.choose_eq_zero_of_lt hgt]

/-- Row sum of `quotientRow j`. -/
def rowSumQ (j : ℕ) : ℤ := ∑ t ∈ Finset.range (2 * j + 1), quotientRow j t

/-- Derivative identity `(1/F)' = (1/F) * (-F'/F)` in coefficient form:
    `inverseCatalan (m + 1) = ∑_{u=0}^m ((2m+1).choose (2u)) * inverseCatalan u * rowSumQ (m - u)`. -/
theorem inverseCatalan_succ_eq_rowSum_conv :
    ∀ m : ℕ, inverseCatalan (m + 1) =
      ∑ u ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (2 * u) : ℤ) * inverseCatalan u * rowSumQ (m - u) := by
  let W (m : ℕ) : ℤ :=
    ∑ u ∈ Finset.range (m + 1),
      ((2 * m + 1).choose (2 * u) : ℤ) * inverseCatalan u * rowSumQ (m - u)
  have hU_rel : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i) : ℤ) * signedCatalan i * inverseCatalan (n - i + 1) =
      rowSumQ n := by
    intro n
    have hc := inverseCatalan_conv (n + 1)
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.sum_range_succ'] at hc
    have h0 : ((2 * (n + 1)).choose (2 * 0) : ℤ) * signedCatalan 0 * inverseCatalan (n + 1 - 0) =
        inverseCatalan (n + 1) := by simp [signedCatalan, chooseFast]
    rw [h0] at hc
    have hpas : ∑ k ∈ Finset.range (n + 1),
        ((2 * (n + 1)).choose (2 * (k + 1)) : ℤ) * signedCatalan (k + 1) *
          inverseCatalan (n + 1 - (k + 1)) =
        (∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * (k + 1)) : ℤ) * signedCatalan (k + 1) *
            inverseCatalan (n - k)) - rowSumQ n := by
      rw [rowSumQ, quotientRow_rowSum_eq_cumulant]
      have hsplit : ∑ k ∈ Finset.range (n + 1),
          ((2 * (n + 1)).choose (2 * (k + 1)) : ℤ) * signedCatalan (k + 1) *
            inverseCatalan (n + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            ((2 * n + 1).choose (2 * k + 2) : ℤ) * signedCatalan (k + 1) *
              inverseCatalan (n - k)) +
          (∑ k ∈ Finset.range (n + 1),
            ((2 * n + 1).choose (2 * k + 1) : ℤ) * signedCatalan (k + 1) *
              inverseCatalan (n - k)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        have hch : (2 * (n + 1)).choose (2 * (k + 1)) =
            (2 * n + 1).choose (2 * k + 2) + (2 * n + 1).choose (2 * k + 1) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
              show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
        rw [Nat.succ_sub_succ_eq_sub, hch]; push_cast; ring
      rw [hsplit, Finset.sum_range_succ _ n]
      have htop : ((2 * n + 1).choose (2 * n + 2) : ℤ) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      rw [htop, zero_mul, zero_mul, add_zero]
      have hneg : ∑ k ∈ Finset.range (n + 1),
          ((2 * n + 1).choose (2 * k + 1) : ℤ) * signedCatalan (k + 1) * inverseCatalan (n - k) =
          - ∑ m ∈ Finset.range (n + 1),
            (- signedCatalan (m + 1)) * ((2 * n + 1).choose (2 * m + 1) : ℤ) *
              inverseCatalan (n - m) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hneg]; ring
    rw [hpas] at hc
    have hcomb : ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i) : ℤ) * signedCatalan i * inverseCatalan (n - i + 1) =
        (∑ k ∈ Finset.range n,
          ((2 * n + 1).choose (2 * (k + 1)) : ℤ) * signedCatalan (k + 1) * inverseCatalan (n - k)) +
        inverseCatalan (n + 1) := by
      rw [Finset.sum_range_succ']
      have hz : ((2 * n + 1).choose (2 * 0) : ℤ) * signedCatalan 0 * inverseCatalan (n - 0 + 1) =
          inverseCatalan (n + 1) := by simp [signedCatalan, chooseFast]
      rw [hz]
      congr 1; apply Finset.sum_congr rfl; intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show n - (k + 1) + 1 = n - k by omega]
    linarith
  have hW_rel : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i) : ℤ) * signedCatalan i * W (n - i) =
      rowSumQ n := by
    intro n
    have hexp : ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i) : ℤ) * signedCatalan i * W (n - i) =
        ∑ i ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (n + 1 - i),
          ((2 * n + 1).choose (2 * i) : ℤ) * ((2 * (n - i) + 1).choose (2 * u) : ℤ) *
          signedCatalan i * inverseCatalan u * rowSumQ (n - i - u) := by
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      dsimp only [W]
      rw [show n - i + 1 = n + 1 - i by omega, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hexp]
    have htri : ∑ i ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (n + 1 - i),
        ((2 * n + 1).choose (2 * i) : ℤ) * ((2 * (n - i) + 1).choose (2 * u) : ℤ) *
        signedCatalan i * inverseCatalan u * rowSumQ (n - i - u) =
        ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
          ((2 * n + 1).choose (2 * d) : ℤ) * ((2 * d).choose (2 * i) : ℤ) *
          signedCatalan i * inverseCatalan (d - i) * rowSumQ (n - d) := by
      classical
      simp only [Finset.sum_sigma']
      refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, u⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
      · rintro ⟨i1, u1⟩ _ ⟨i2, u2⟩ _ heq
        have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
        dsimp only at h1 h2; subst h2
        have : u1 = u2 := by omega
        subst this; rfl
      · rintro ⟨d, i⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        refine ⟨⟨i, d - i⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · dsimp only; rw [show i + (d - i) = d by omega]
      · rintro ⟨i, u⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        have hmul : (2 * n + 1).choose (2 * i) * (2 * (n - i) + 1).choose (2 * u) =
            (2 * n + 1).choose (2 * (i + u)) * (2 * (i + u)).choose (2 * i) := by
          have hc := Nat.choose_mul (n := 2 * n + 1) (k := 2 * (i + u)) (s := 2 * i) (by omega)
          rw [show 2 * n + 1 - 2 * i = 2 * (n - i) + 1 by omega,
              show 2 * (i + u) - 2 * i = 2 * u by omega] at hc
          exact hc.symm
        have hmulZ := congrArg (fun x : ℕ => (x : ℤ)) hmul
        push_cast at hmulZ
        dsimp only
        rw [show i + u - i = u by omega, show n - i - u = n - (i + u) by omega, hmulZ]
    rw [htri, Finset.sum_eq_single 0]
    · rw [Finset.sum_range_one]
      simp [signedCatalan, chooseFast, inverseCatalan_zero]
    · intro d _ hd0
      have hfac : ∑ i ∈ Finset.range (d + 1),
          ((2 * n + 1).choose (2 * d) : ℤ) * ((2 * d).choose (2 * i) : ℤ) *
          signedCatalan i * inverseCatalan (d - i) * rowSumQ (n - d) =
          (((2 * n + 1).choose (2 * d) : ℤ) * rowSumQ (n - d)) *
          (∑ i ∈ Finset.range (d + 1),
            ((2 * d).choose (2 * i) : ℤ) * signedCatalan i * inverseCatalan (d - i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hfac, inverseCatalan_conv d, ite_eq_right hd0, mul_zero]
    · simp
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdiff : ∑ i ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (2 * i) : ℤ) * signedCatalan i *
          (inverseCatalan (m - i + 1) - W (m - i)) = 0 := by
      have hsub : ∑ i ∈ Finset.range (m + 1),
          ((2 * m + 1).choose (2 * i) : ℤ) * signedCatalan i *
            (inverseCatalan (m - i + 1) - W (m - i)) =
          (∑ i ∈ Finset.range (m + 1),
            ((2 * m + 1).choose (2 * i) : ℤ) * signedCatalan i * inverseCatalan (m - i + 1)) -
          (∑ i ∈ Finset.range (m + 1),
            ((2 * m + 1).choose (2 * i) : ℤ) * signedCatalan i * W (m - i)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsub, hU_rel m, hW_rel m, sub_self]
    rw [Finset.sum_range_succ'] at hdiff
    have hrest : ∑ k ∈ Finset.range m,
        ((2 * m + 1).choose (2 * (k + 1)) : ℤ) * signedCatalan (k + 1) *
          (inverseCatalan (m - (k + 1) + 1) - W (m - (k + 1))) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [ih (m - (k + 1)) (by omega), sub_self, mul_zero]
    rw [hrest, zero_add] at hdiff
    have hz : ((2 * m + 1).choose (2 * 0) : ℤ) * signedCatalan 0 = 1 := by
      simp [signedCatalan, chooseFast]
    simp only [Nat.sub_zero] at hdiff
    rw [hz, one_mul] at hdiff
    exact sub_eq_zero.mp hdiff

end LassalleRefinement

-- Module: Conjectures.LassalleQuotientRowStep
namespace LassalleRefinement

/-- Weighted binomial sum against `quotientRow i p` via `sum_trinom_vandermonde`. -/
theorem sum_choose_quotientRow (A B i : ℕ) :
    ∑ p ∈ Finset.range (2 * i + 1),
      (A.choose p : ℤ) * (B.choose (2 * i - p) : ℤ) * quotientRow i p =
    ∑ α ∈ Finset.range (i + 1), ∑ β ∈ Finset.range (i + 1 - α),
      (A.choose (2 * α) : ℤ) * (B.choose (2 * β) : ℤ) *
      ((A - 2 * α + (B - 2 * β)).choose (2 * (i - α - β)) : ℤ) *
      signedCatalan α * signedCatalan β * inverseCatalan (i - α - β) := by
  have hexp : ∀ p ∈ Finset.range (2 * i + 1),
      (A.choose p : ℤ) * (B.choose (2 * i - p) : ℤ) * quotientRow i p =
      ∑ α ∈ Finset.range (i + 1), ∑ β ∈ Finset.range (i + 1 - α),
        ((A.choose p * p.choose (2 * α) : ℕ) : ℤ) *
        ((B.choose (2 * i - p) * (2 * i - p).choose (2 * β) : ℕ) : ℤ) *
        (signedCatalan α * signedCatalan β * inverseCatalan (i - α - β)) := by
    intro p hp
    rw [quotientRow_expand_uniform (by have := Finset.mem_range.mp hp; omega), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro β _
    push_cast; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro α hα
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro β hβ
  have hα' := Finset.mem_range.mp hα
  have hβ' := Finset.mem_range.mp hβ
  have htv := congrArg (fun x : ℕ => (x : ℤ))
    (sum_trinom_vandermonde A B (2 * i) (2 * α) (2 * β) (by omega))
  push_cast at htv
  rw [show 2 * i - 2 * α - 2 * β = 2 * (i - α - β) by omega] at htv
  calc
    ∑ p ∈ Finset.range (2 * i + 1),
        ((A.choose p * p.choose (2 * α) : ℕ) : ℤ) *
        ((B.choose (2 * i - p) * (2 * i - p).choose (2 * β) : ℕ) : ℤ) *
        (signedCatalan α * signedCatalan β * inverseCatalan (i - α - β))
      = (∑ p ∈ Finset.range (2 * i + 1),
          ((A.choose p * p.choose (2 * α) : ℕ) : ℤ) *
          ((B.choose (2 * i - p) * (2 * i - p).choose (2 * β) : ℕ) : ℤ)) *
        (signedCatalan α * signedCatalan β * inverseCatalan (i - α - β)) := by
          rw [Finset.sum_mul]
    _ = _ := by
          push_cast; rw [htv]; ring

/-- Closed form for the unrestricted term in the lonely-tree recurrence. -/
theorem quotientRow_unrestricted_sum (k a : ℕ) (ha : a ≤ 2 * k + 1) :
    ∑ i ∈ Finset.range (k + 1),
      (∑ p ∈ Finset.range (2 * i + 1),
        (a.choose p : ℤ) * ((2 * k + 1 - a).choose (2 * i - p) : ℤ) * quotientRow i p) *
      rowSumQ (k - i) =
    ∑ α ∈ Finset.range (k + 1), ∑ β ∈ Finset.range (k + 1 - α),
      (a.choose (2 * α) : ℤ) * ((2 * k + 1 - a).choose (2 * β) : ℤ) *
      signedCatalan α * signedCatalan β * inverseCatalan (k + 1 - α - β) := by
  set b := 2 * k + 1 - a
  have hab : a + b = 2 * k + 1 := by omega
  have hstep1 : ∑ i ∈ Finset.range (k + 1),
      (∑ p ∈ Finset.range (2 * i + 1),
        (a.choose p : ℤ) * (b.choose (2 * i - p) : ℤ) * quotientRow i p) *
      rowSumQ (k - i) =
      ∑ i ∈ Finset.range (k + 1), ∑ α ∈ Finset.range (i + 1), ∑ β ∈ Finset.range (i + 1 - α),
        (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
        (((2 * (k - α - β) + 1).choose (2 * (i - α - β)) : ℕ) : ℤ) *
        signedCatalan α * signedCatalan β * inverseCatalan (i - α - β) * rowSumQ (k - i) := by
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [sum_choose_quotientRow a b i, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro α hα
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro β hβ
    have hα' := Finset.mem_range.mp hα
    have hβ' := Finset.mem_range.mp hβ
    by_cases haα : 2 * α ≤ a
    · by_cases hbβ : 2 * β ≤ b
      · rw [show a - 2 * α + (b - 2 * β) = 2 * (k - α - β) + 1 by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega : b < 2 * β)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * α)]; simp
  rw [hstep1]
  have hbij : ∑ i ∈ Finset.range (k + 1), ∑ α ∈ Finset.range (i + 1), ∑ β ∈ Finset.range (i + 1 - α),
      (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
      (((2 * (k - α - β) + 1).choose (2 * (i - α - β)) : ℕ) : ℤ) *
      signedCatalan α * signedCatalan β * inverseCatalan (i - α - β) * rowSumQ (k - i) =
      ∑ α ∈ Finset.range (k + 1), ∑ β ∈ Finset.range (k + 1 - α),
        ∑ u ∈ Finset.range (k - α - β + 1),
          (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
          (((2 * (k - α - β) + 1).choose (2 * u) : ℕ) : ℤ) *
          signedCatalan α * signedCatalan β * inverseCatalan u * rowSumQ (k - α - β - u) := by
    classical
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (x : Σ _ : ℕ, Σ _ : ℕ, ℕ) _ => ⟨x.2.1, x.2.2, x.1 - x.2.1 - x.2.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, α, β⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨i1, α1, β1⟩ h1 ⟨i2, α2, β2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      have e1 := congrArg Sigma.fst heq
      have e2 := congrArg (fun z => z.2.1) heq
      have e3 := congrArg (fun z => z.2.2) heq
      dsimp only at e1 e2 e3; subst e1; subst e2
      have : i1 = i2 := by omega
      subst this; rfl
    · rintro ⟨α, β, u⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      refine ⟨⟨α + β + u, α, β⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · dsimp only; congr 2; omega
    · rintro ⟨i, α, β⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      dsimp only
      rw [show k - α - β - (i - α - β) = k - i by omega]
  rw [hbij]
  apply Finset.sum_congr rfl; intro α hα
  apply Finset.sum_congr rfl; intro β hβ
  have hα' := Finset.mem_range.mp hα
  have hβ' := Finset.mem_range.mp hβ
  calc
    ∑ u ∈ Finset.range (k - α - β + 1),
        (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
        (((2 * (k - α - β) + 1).choose (2 * u) : ℕ) : ℤ) *
        signedCatalan α * signedCatalan β * inverseCatalan u * rowSumQ (k - α - β - u)
      = ((a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) * signedCatalan α * signedCatalan β) *
        (∑ u ∈ Finset.range (k - α - β + 1),
          ((2 * (k - α - β) + 1).choose (2 * u) : ℤ) * inverseCatalan u *
            rowSumQ (k - α - β - u)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _; ring
    _ = _ := by
          rw [← inverseCatalan_succ_eq_rowSum_conv (k - α - β),
              show k - α - β + 1 = k + 1 - α - β by omega]

private lemma sum_range_ite_lt (N B : ℕ) (f : ℕ → ℤ) :
    ∑ s ∈ Finset.range (N + 1), (if s < B then f s else 0) =
    ∑ s ∈ Finset.range B, (if s ≤ N then f s else 0) := by
  have h1 : ∑ s ∈ Finset.range (min (N + 1) B), f s =
      ∑ s ∈ Finset.range (N + 1), (if s < B then f s else 0) := by
    calc
      ∑ s ∈ Finset.range (min (N + 1) B), f s
        = ∑ s ∈ Finset.range (min (N + 1) B), (if s < B then f s else 0) := by
            apply Finset.sum_congr rfl; intro s hs
            simp only [Finset.mem_range] at hs
            rw [ite_eq_left (by omega)]
      _ = ∑ s ∈ Finset.range (N + 1), (if s < B then f s else 0) := by
            apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))
            intro s hs hnot
            simp only [Finset.mem_range] at hs hnot
            rw [ite_eq_right (by omega)]
  have h2 : ∑ s ∈ Finset.range (min (N + 1) B), f s =
      ∑ s ∈ Finset.range B, (if s ≤ N then f s else 0) := by
    calc
      ∑ s ∈ Finset.range (min (N + 1) B), f s
        = ∑ s ∈ Finset.range (min (N + 1) B), (if s ≤ N then f s else 0) := by
            apply Finset.sum_congr rfl; intro s hs
            simp only [Finset.mem_range] at hs
            rw [ite_eq_left (by omega)]
      _ = ∑ s ∈ Finset.range B, (if s ≤ N then f s else 0) := by
            apply Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _))
            intro s hs hnot
            simp only [Finset.mem_range] at hs hnot
            rw [ite_eq_right (by omega)]
  exact h1.symm.trans h2

private lemma inverseCatalan_conv_reflect (d : ℕ) :
    ∑ u ∈ Finset.range (d + 1),
      ((2 * d).choose (2 * u) : ℤ) * signedCatalan (d - u) * inverseCatalan u =
    if d = 0 then 1 else 0 := by
  rw [← Finset.sum_range_reflect]
  have hcongr : ∑ x ∈ Finset.range (d + 1),
      ((2 * d).choose (2 * (d + 1 - 1 - x)) : ℤ) *
        signedCatalan (d - (d + 1 - 1 - x)) * inverseCatalan (d + 1 - 1 - x) =
      ∑ x ∈ Finset.range (d + 1),
        ((2 * d).choose (2 * x) : ℤ) * signedCatalan x * inverseCatalan (d - x) := by
    apply Finset.sum_congr rfl; intro x hx
    have hx' := Finset.mem_range.mp hx
    have hsymm : (2 * d).choose (2 * (d - x)) = (2 * d).choose (2 * x) := by
      rw [show 2 * (d - x) = 2 * d - 2 * x by omega]
      exact Nat.choose_symm (by omega)
    rw [show d + 1 - 1 - x = d - x by omega, show d - (d - x) = x by omega, hsymm]
  rw [hcongr, inverseCatalan_conv]

private lemma subtracted_for_fixed_s (k a b s : ℕ) (hab : a + b = 2 * k + 1) (hs : s < b) :
    ∑ i ∈ Finset.range (k + 1),
      (if s ≤ 2 * (k - i) then
        (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
          (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) *
          ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
          signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
        quotientRow (k - i) (2 * (k - i) - s)
      else 0) =
    ∑ α₁ ∈ Finset.range (k + 1), ∑ β₁ ∈ Finset.range (k + 1 - α₁),
      ∑ β₂ ∈ Finset.range (k + 1 - α₁ - β₁),
        (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
        signedCatalan α₁ * signedCatalan β₁ * signedCatalan β₂ *
        inverseCatalan (k - α₁ - β₁ - β₂) := by
  have hexp : ∀ i ∈ Finset.range (k + 1),
      (if s ≤ 2 * (k - i) then
        (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
          (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) *
          ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
          signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
        quotientRow (k - i) (2 * (k - i) - s)
      else 0) =
      ∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
        ∑ α₂ ∈ Finset.range (k - i + 1), ∑ β₂ ∈ Finset.range (k - i + 1 - α₂),
          if s ≤ 2 * (k - i) then
            (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
            ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
            (((2 * (k - i) - s).choose (2 * α₂) : ℕ) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * signedCatalan α₂ * signedCatalan β₂ *
            inverseCatalan (i - α₁ - β₁) * inverseCatalan (k - i - α₂ - β₂)
          else 0 := by
    intro i _
    by_cases hle : s ≤ 2 * (k - i)
    · rw [ite_eq_left hle, quotientRow_expand_uniform (by omega : 2 * (k - i) - s ≤ 2 * (k - i))]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro β₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β₂ _
      rw [ite_eq_left hle, show 2 * (k - i) - (2 * (k - i) - s) = s by omega]
      ring
    · rw [ite_eq_right hle]
      symm
      apply Finset.sum_eq_zero; intro _ _
      apply Finset.sum_eq_zero; intro _ _
      apply Finset.sum_eq_zero; intro _ _
      apply Finset.sum_eq_zero; intro _ _
      rw [ite_eq_right hle]
  rw [Finset.sum_congr rfl hexp]
  have hbij : ∑ i ∈ Finset.range (k + 1),
      ∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
        ∑ α₂ ∈ Finset.range (k - i + 1), ∑ β₂ ∈ Finset.range (k - i + 1 - α₂),
          (if s ≤ 2 * (k - i) then
            (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
            ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
            (((2 * (k - i) - s).choose (2 * α₂) : ℕ) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * signedCatalan α₂ * signedCatalan β₂ *
            inverseCatalan (i - α₁ - β₁) * inverseCatalan (k - i - α₂ - β₂)
          else 0) =
      ∑ α₁ ∈ Finset.range (k + 1), ∑ β₁ ∈ Finset.range (k + 1 - α₁),
        ∑ β₂ ∈ Finset.range (k + 1 - α₁ - β₁),
          ∑ d ∈ Finset.range (k - α₁ - β₁ - β₂ + 1), ∑ u₁ ∈ Finset.range (d + 1),
            (if s ≤ 2 * (β₂ + (k - α₁ - β₁ - β₂) - u₁) then
              (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
              ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * u₁) : ℤ) *
              (((2 * (β₂ + (k - α₁ - β₁ - β₂) - u₁) - s).choose (2 * (d - u₁)) : ℕ) : ℤ) *
              signedCatalan α₁ * signedCatalan β₁ * signedCatalan (d - u₁) * signedCatalan β₂ *
              inverseCatalan u₁ * inverseCatalan (k - α₁ - β₁ - β₂ - d)
            else 0) := by
    classical
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (x : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) _ =>
        ⟨x.2.1, x.2.2.1, x.2.2.2.2, (x.1 - x.2.1 - x.2.2.1) + x.2.2.2.1, x.1 - x.2.1 - x.2.2.1⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨i, α₁, β₁, α₂, β₂⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨i1, a1, b1, c1, d1⟩ h1 ⟨i2, a2, b2, c2, d2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      have e1 := congrArg Sigma.fst heq
      have e2 := congrArg (fun z => z.2.1) heq
      have e3 := congrArg (fun z => z.2.2.1) heq
      have e4 := congrArg (fun z => z.2.2.2.1) heq
      have e5 := congrArg (fun z => z.2.2.2.2) heq
      dsimp only at e1 e2 e3 e4 e5; subst e1; subst e2; subst e3
      have hi : i1 = i2 := by omega
      subst hi
      have hc : c1 = c2 := by omega
      subst hc; rfl
    · rintro ⟨α₁, β₁, β₂, d, u₁⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      refine ⟨⟨α₁ + β₁ + u₁, α₁, β₁, d - u₁, β₂⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · dsimp only
        have h1 : α₁ + β₁ + u₁ - α₁ - β₁ + (d - u₁) = d := by omega
        have h2 : α₁ + β₁ + u₁ - α₁ - β₁ = u₁ := by omega
        rw [h1, h2]
    · rintro ⟨i, α₁, β₁, α₂, β₂⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      dsimp only
      rw [show β₂ + (k - α₁ - β₁ - β₂) - (i - α₁ - β₁) = k - i by omega,
          show i - α₁ - β₁ + α₂ - (i - α₁ - β₁) = α₂ by omega,
          show k - α₁ - β₁ - β₂ - (i - α₁ - β₁ + α₂) = k - i - α₂ - β₂ by omega]
  rw [hbij]
  apply Finset.sum_congr rfl; intro α₁ hα₁
  apply Finset.sum_congr rfl; intro β₁ hβ₁
  apply Finset.sum_congr rfl; intro β₂ hβ₂
  have hα₁' := Finset.mem_range.mp hα₁
  have hβ₁' := Finset.mem_range.mp hβ₁
  have hβ₂' := Finset.mem_range.mp hβ₂
  set n := k - α₁ - β₁ - β₂
  by_cases haα : 2 * α₁ ≤ a
  · by_cases hbβ : 2 * β₁ ≤ b - 1 - s
    · have hs_le : s ≤ 2 * β₂ + 2 * n := by omega
      set M := 2 * β₂ + 2 * n - s
      have hterm : ∀ d ∈ Finset.range (n + 1), ∀ u₁ ∈ Finset.range (d + 1),
          (if s ≤ 2 * (β₂ + n - u₁) then
            (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
            ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * u₁) : ℤ) *
            (((2 * (β₂ + n - u₁) - s).choose (2 * (d - u₁)) : ℕ) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * signedCatalan (d - u₁) * signedCatalan β₂ *
            inverseCatalan u₁ * inverseCatalan (n - d)
          else 0) =
          ((a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * signedCatalan β₂ *
            inverseCatalan (n - d) * (M.choose (2 * d) : ℤ)) *
          (((2 * d).choose (2 * u₁) : ℤ) * signedCatalan (d - u₁) * inverseCatalan u₁) := by
        intro d hd u₁ hu₁
        have hd' := Finset.mem_range.mp hd
        have hu₁' := Finset.mem_range.mp hu₁
        by_cases hle : s ≤ 2 * (β₂ + n - u₁)
        · rw [ite_eq_left hle]
          have hM1 : a - 2 * α₁ + (b - 1 - s - 2 * β₁) = M := by omega
          have hM2 : 2 * (β₂ + n - u₁) - s = M - 2 * u₁ := by omega
          have hch : M.choose (2 * u₁) * (M - 2 * u₁).choose (2 * (d - u₁)) =
              M.choose (2 * d) * (2 * d).choose (2 * u₁) := by
            have hc := Nat.choose_mul (n := M) (k := 2 * d) (s := 2 * u₁) (by omega)
            rw [show 2 * d - 2 * u₁ = 2 * (d - u₁) by omega] at hc
            exact hc.symm
          have hchZ := congrArg (fun x : ℕ => (x : ℤ)) hch
          push_cast at hchZ
          rw [hM1, hM2]
          calc
            _ = ((a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) *
                  (s.choose (2 * β₂) : ℤ) * signedCatalan α₁ * signedCatalan β₁ *
                  signedCatalan β₂ * inverseCatalan (n - d)) *
                ((M.choose (2 * u₁) : ℤ) * ((M - 2 * u₁).choose (2 * (d - u₁)) : ℤ)) *
                (signedCatalan (d - u₁) * inverseCatalan u₁) := by ring
            _ = _ := by rw [hchZ]; ring
        · rw [ite_eq_right hle]
          have hgt : M < 2 * d := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
      have hd_sum : ∀ d ∈ Finset.range (n + 1),
          ∑ u₁ ∈ Finset.range (d + 1),
            (if s ≤ 2 * (β₂ + n - u₁) then
              (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
              ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * u₁) : ℤ) *
              (((2 * (β₂ + n - u₁) - s).choose (2 * (d - u₁)) : ℕ) : ℤ) *
              signedCatalan α₁ * signedCatalan β₁ * signedCatalan (d - u₁) * signedCatalan β₂ *
              inverseCatalan u₁ * inverseCatalan (n - d)
            else 0) =
          ((a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * signedCatalan β₂ *
            inverseCatalan (n - d) * (M.choose (2 * d) : ℤ)) *
          (if d = 0 then 1 else 0) := by
        intro d hd
        rw [Finset.sum_congr rfl (hterm d hd), ← Finset.mul_sum, inverseCatalan_conv_reflect d]
      rw [Finset.sum_congr rfl hd_sum, Finset.sum_eq_single 0]
      · simp
      · intro d _ hd0; rw [ite_eq_right hd0, mul_zero]
      · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : b - 1 - s < 2 * β₁)]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      apply Finset.sum_eq_zero; intro d _
      apply Finset.sum_eq_zero; intro u₁ _
      split_ifs <;> simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * α₁)]
    simp only [Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero; intro d _
    apply Finset.sum_eq_zero; intro u₁ _
    split_ifs <;> simp

/-- Closed form for the subtracted term in the lonely-tree recurrence. -/
theorem quotientRow_subtracted_sum (k a : ℕ) (ha : a ≤ 2 * k + 1) :
    ∑ i ∈ Finset.range (k + 1),
      ∑ p ∈ Finset.range (2 * i + 1),
      ∑ q ∈ Finset.range (2 * (k - i) + 1),
        (if a ≤ 2 * i + q then
          (a.choose p : ℤ) * ((2 * i + q - a).choose (2 * i - p) : ℤ)
        else 0) * quotientRow i p * quotientRow (k - i) q =
    ∑ α ∈ Finset.range (k + 1), ∑ β ∈ Finset.range (k + 1 - α),
      (a.choose (2 * α) : ℤ) * ((2 * k + 1 - a).choose (2 * β + 1) : ℤ) *
      signedCatalan α * (- signedCatalan (β + 1)) * inverseCatalan (k - α - β) := by
  set b := 2 * k + 1 - a
  have hab : a + b = 2 * k + 1 := by omega
  have hstep1 : ∑ i ∈ Finset.range (k + 1),
      ∑ p ∈ Finset.range (2 * i + 1),
      ∑ q ∈ Finset.range (2 * (k - i) + 1),
        (if a ≤ 2 * i + q then
          (a.choose p : ℤ) * ((2 * i + q - a).choose (2 * i - p) : ℤ)
        else 0) * quotientRow i p * quotientRow (k - i) q =
      ∑ s ∈ Finset.range b, ∑ i ∈ Finset.range (k + 1),
        (if s ≤ 2 * (k - i) then
          (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
            (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) *
            ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
          quotientRow (k - i) (2 * (k - i) - s)
        else 0) := by
    rw [← Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Finset.sum_comm]
    have hq_simp : ∀ q ∈ Finset.range (2 * (k - i) + 1),
        ∑ p ∈ Finset.range (2 * i + 1),
          (if a ≤ 2 * i + q then
            (a.choose p : ℤ) * ((2 * i + q - a).choose (2 * i - p) : ℤ)
          else 0) * quotientRow i p * quotientRow (k - i) q =
        if a ≤ 2 * i + q then
          (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
            (a.choose (2 * α₁) : ℤ) * ((2 * i + q - a).choose (2 * β₁) : ℤ) *
            ((a - 2 * α₁ + (2 * i + q - a - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
          quotientRow (k - i) q
        else 0 := by
      intro q _
      by_cases hle : a ≤ 2 * i + q
      · rw [ite_eq_left hle, ← sum_choose_quotientRow a (2 * i + q - a) i, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _; rw [ite_eq_left hle]
      · rw [ite_eq_right hle]
        apply Finset.sum_eq_zero; intro p _; rw [ite_eq_right hle]; simp
    rw [Finset.sum_congr rfl hq_simp, ← Finset.sum_range_reflect]
    have href : ∑ s ∈ Finset.range (2 * (k - i) + 1),
        (if a ≤ 2 * i + (2 * (k - i) + 1 - 1 - s) then
          (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
            (a.choose (2 * α₁) : ℤ) *
            ((2 * i + (2 * (k - i) + 1 - 1 - s) - a).choose (2 * β₁) : ℤ) *
            ((a - 2 * α₁ + (2 * i + (2 * (k - i) + 1 - 1 - s) - a - 2 * β₁)).choose
              (2 * (i - α₁ - β₁)) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
          quotientRow (k - i) (2 * (k - i) + 1 - 1 - s)
        else 0) =
        ∑ s ∈ Finset.range (2 * (k - i) + 1),
          if s < b then
            (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
              (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) *
              ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
              signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
            quotientRow (k - i) (2 * (k - i) - s)
          else 0 := by
      apply Finset.sum_congr rfl; intro s hs
      have hs' := Finset.mem_range.mp hs
      rw [show 2 * (k - i) + 1 - 1 - s = 2 * (k - i) - s by omega]
      by_cases hsb : s < b
      · rw [ite_eq_left (by omega : a ≤ 2 * i + (2 * (k - i) - s)), ite_eq_left hsb,
            show 2 * i + (2 * (k - i) - s) - a = b - 1 - s by omega]
      · rw [ite_eq_right (by omega : ¬ a ≤ 2 * i + (2 * (k - i) - s)), ite_eq_right hsb]
    rw [href, sum_range_ite_lt (2 * (k - i)) b]
  rw [hstep1]
  have hs_eval : ∀ s ∈ Finset.range b,
      ∑ i ∈ Finset.range (k + 1),
        (if s ≤ 2 * (k - i) then
          (∑ α₁ ∈ Finset.range (i + 1), ∑ β₁ ∈ Finset.range (i + 1 - α₁),
            (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) *
            ((a - 2 * α₁ + (b - 1 - s - 2 * β₁)).choose (2 * (i - α₁ - β₁)) : ℤ) *
            signedCatalan α₁ * signedCatalan β₁ * inverseCatalan (i - α₁ - β₁)) *
          quotientRow (k - i) (2 * (k - i) - s)
        else 0) =
      ∑ α₁ ∈ Finset.range (k + 1), ∑ β₁ ∈ Finset.range (k + 1 - α₁),
        ∑ β₂ ∈ Finset.range (k + 1 - α₁ - β₁),
          (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
          signedCatalan α₁ * signedCatalan β₁ * signedCatalan β₂ *
          inverseCatalan (k - α₁ - β₁ - β₂) :=
    fun s hs => subtracted_for_fixed_s k a b s hab (Finset.mem_range.mp hs)
  rw [Finset.sum_congr rfl hs_eval, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro α₁ hα₁
  have hα₁' := Finset.mem_range.mp hα₁
  rw [Finset.sum_comm]
  have hs_sum : ∀ β₁ ∈ Finset.range (k + 1 - α₁),
      ∑ s ∈ Finset.range b, ∑ β₂ ∈ Finset.range (k + 1 - α₁ - β₁),
        (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
        signedCatalan α₁ * signedCatalan β₁ * signedCatalan β₂ *
        inverseCatalan (k - α₁ - β₁ - β₂) =
      ∑ β₂ ∈ Finset.range (k + 1 - α₁ - β₁),
        (a.choose (2 * α₁) : ℤ) * (b.choose (2 * (β₁ + β₂) + 1) : ℤ) *
        (signedCatalan β₁ * signedCatalan β₂) *
        (signedCatalan α₁ * inverseCatalan (k - α₁ - (β₁ + β₂))) := by
    intro β₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro β₂ _
    have hchu_b : ∑ s ∈ Finset.range b,
        ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) =
        (b.choose (2 * (β₁ + β₂) + 1) : ℤ) := by
      cases b with
      | zero => simp [Nat.choose_zero_succ]
      | succ b' =>
        have hc := congrArg (fun x : ℕ => (x : ℤ))
          (sum_choose_mul_choose (2 * β₂) b' (2 * β₁))
        push_cast at hc
        rw [show 2 * β₂ + 2 * β₁ + 1 = 2 * (β₁ + β₂) + 1 by omega] at hc
        rw [← hc]
        apply Finset.sum_congr rfl; intro s _; simp; ring
    calc
      ∑ s ∈ Finset.range b,
          (a.choose (2 * α₁) : ℤ) * ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ) *
          signedCatalan α₁ * signedCatalan β₁ * signedCatalan β₂ *
          inverseCatalan (k - α₁ - β₁ - β₂)
        = (∑ s ∈ Finset.range b, ((b - 1 - s).choose (2 * β₁) : ℤ) * (s.choose (2 * β₂) : ℤ)) *
          ((a.choose (2 * α₁) : ℤ) * (signedCatalan β₁ * signedCatalan β₂) *
            (signedCatalan α₁ * inverseCatalan (k - α₁ - (β₁ + β₂)))) := by
            rw [Finset.sum_mul, show k - α₁ - β₁ - β₂ = k - α₁ - (β₁ + β₂) by omega]
            apply Finset.sum_congr rfl; intro s _; ring
      _ = _ := by rw [hchu_b]; ring
  rw [Finset.sum_congr rfl hs_sum]
  have htri : ∑ β₁ ∈ Finset.range (k + 1 - α₁), ∑ β₂ ∈ Finset.range (k + 1 - α₁ - β₁),
      (a.choose (2 * α₁) : ℤ) * (b.choose (2 * (β₁ + β₂) + 1) : ℤ) *
      (signedCatalan β₁ * signedCatalan β₂) *
      (signedCatalan α₁ * inverseCatalan (k - α₁ - (β₁ + β₂))) =
      ∑ β ∈ Finset.range (k + 1 - α₁), ∑ β₁ ∈ Finset.range (β + 1),
        (a.choose (2 * α₁) : ℤ) * (b.choose (2 * β + 1) : ℤ) *
        (signedCatalan β₁ * signedCatalan (β - β₁)) *
        (signedCatalan α₁ * inverseCatalan (k - α₁ - β)) := by
    classical
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨β₁, β₂⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ heq
      have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
      dsimp only at h1 h2; subst h2
      have : q1 = q2 := by omega
      subst this; rfl
    · rintro ⟨β, β₁⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      refine ⟨⟨β₁, β - β₁⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · dsimp only; rw [show β₁ + (β - β₁) = β by omega]
    · rintro ⟨β₁, β₂⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      dsimp only; rw [show β₁ + β₂ - β₁ = β₂ by omega]
  rw [htri]
  apply Finset.sum_congr rfl; intro β _
  calc
    ∑ β₁ ∈ Finset.range (β + 1),
        (a.choose (2 * α₁) : ℤ) * (b.choose (2 * β + 1) : ℤ) *
        (signedCatalan β₁ * signedCatalan (β - β₁)) *
        (signedCatalan α₁ * inverseCatalan (k - α₁ - β))
      = (∑ β₁ ∈ Finset.range (β + 1), signedCatalan β₁ * signedCatalan (β - β₁)) *
        ((a.choose (2 * α₁) : ℤ) * (b.choose (2 * β + 1) : ℤ) *
          signedCatalan α₁ * inverseCatalan (k - α₁ - β)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro β₁ _; ring
    _ = _ := by rw [signedCatalan_conv β]; ring

/-- Master recurrence for `quotientRow (k + 1) a` (`a ≤ 2 * k + 1`), matching the lonely-tree split! -/
theorem quotientRow_succ_recurrence (k a : ℕ) (ha : a ≤ 2 * k + 1) :
    quotientRow (k + 1) a =
      (∑ i ∈ Finset.range (k + 1),
        (∑ p ∈ Finset.range (2 * i + 1),
          (a.choose p : ℤ) * ((2 * k + 1 - a).choose (2 * i - p) : ℤ) * quotientRow i p) *
        rowSumQ (k - i)) -
      (∑ i ∈ Finset.range (k + 1),
        ∑ p ∈ Finset.range (2 * i + 1),
        ∑ q ∈ Finset.range (2 * (k - i) + 1),
          (if a ≤ 2 * i + q then
            (a.choose p : ℤ) * ((2 * i + q - a).choose (2 * i - p) : ℤ)
          else 0) * quotientRow i p * quotientRow (k - i) q) := by
  rw [quotientRow_unrestricted_sum k a ha, quotientRow_subtracted_sum k a ha]
  set b := 2 * k + 1 - a
  have hab : a + b = 2 * k + 1 := by omega
  rw [quotientRow_expand_uniform (by omega : a ≤ 2 * (k + 1)),
      show 2 * (k + 1) - a = b + 1 by omega]
  rw [Finset.sum_range_succ _ (k + 1)]
  have htop_α : ∑ β ∈ Finset.range (k + 1 + 1 - (k + 1)),
      (a.choose (2 * (k + 1)) : ℤ) * ((b + 1).choose (2 * β) : ℤ) *
      signedCatalan (k + 1) * signedCatalan β * inverseCatalan (k + 1 - (k + 1) - β) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * (k + 1))]; simp
  rw [htop_α, add_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro α hα
  have hα' := Finset.mem_range.mp hα
  rw [show k + 1 + 1 - α = (k + 1 - α) + 1 by omega, Finset.sum_range_succ' _ (k + 1 - α)]
  -- Split `unrestricted` inner sum at `β = 0` vs `β + 1` as well:
  have hunres_split : ∑ β ∈ Finset.range (k + 1 - α),
      (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
      signedCatalan α * signedCatalan β * inverseCatalan (k + 1 - α - β) =
      (∑ β ∈ Finset.range (k + 1 - α),
        (a.choose (2 * α) : ℤ) * (b.choose (2 * (β + 1)) : ℤ) *
        signedCatalan α * signedCatalan (β + 1) * inverseCatalan (k - α - β)) +
      (a.choose (2 * α) : ℤ) * ((b + 1).choose (2 * 0) : ℤ) *
        signedCatalan α * signedCatalan 0 * inverseCatalan (k + 1 - α - 0) := by
    have h1 : ∑ β ∈ Finset.range (k + 1 - α + 1),
        (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
        signedCatalan α * signedCatalan β * inverseCatalan (k + 1 - α - β) =
        (∑ β ∈ Finset.range (k + 1 - α),
          (a.choose (2 * α) : ℤ) * (b.choose (2 * β) : ℤ) *
          signedCatalan α * signedCatalan β * inverseCatalan (k + 1 - α - β)) + 0 := by
      rw [Finset.sum_range_succ _ (k + 1 - α)]
      congr 1
      by_cases ha_top : 2 * α ≤ a
      · rw [Nat.choose_eq_zero_of_lt (by omega : b < 2 * (k + 1 - α))]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * α)]; simp
    rw [add_zero] at h1
    rw [← h1, Finset.sum_range_succ' _ (k + 1 - α)]
    simp only [Nat.mul_zero, Nat.choose_zero_right]
    congr 1
    apply Finset.sum_congr rfl; intro β _
    rw [show k + 1 - α - (β + 1) = k - α - β by omega]
  rw [hunres_split]
  have hpas : ∑ β ∈ Finset.range (k + 1 - α),
      (a.choose (2 * α) : ℤ) * ((b + 1).choose (2 * (β + 1)) : ℤ) *
      signedCatalan α * signedCatalan (β + 1) * inverseCatalan (k + 1 - α - (β + 1)) =
      (∑ β ∈ Finset.range (k + 1 - α),
        (a.choose (2 * α) : ℤ) * (b.choose (2 * (β + 1)) : ℤ) *
        signedCatalan α * signedCatalan (β + 1) * inverseCatalan (k - α - β)) -
      (∑ β ∈ Finset.range (k + 1 - α),
        (a.choose (2 * α) : ℤ) * (b.choose (2 * β + 1) : ℤ) *
        signedCatalan α * (- signedCatalan (β + 1)) * inverseCatalan (k - α - β)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro β _
    have hch : (b + 1).choose (2 * (β + 1)) = b.choose (2 * (β + 1)) + b.choose (2 * β + 1) := by
      rw [show 2 * (β + 1) = (2 * β + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
    rw [show k + 1 - α - (β + 1) = k - α - β by omega, hch]
    push_cast; ring
  rw [hpas]
  ring

end LassalleRefinement
