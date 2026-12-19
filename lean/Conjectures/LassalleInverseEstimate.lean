/-
Adapted from pmaster's Lean proof of the Lassalle refinement (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/blob/7d1633914c8c93173906c5541d67d887a6c3c6d7/proofs/arxiv-1809.01340.lean
See lean/LICENSE-formalpedia for the Apache 2.0 terms.
Ported to Lean 4.35. Uses the existing catalogue definitions and certificates.
The Bernstein stencil, box coverage and finite-row framework are due to
Cinna Davis, solved-conjectures #466 (MIT).
-/

import Conjectures.LassalleCatalanQuotient
import Conjectures.LassalleBesselRealRoot
import Conjectures.LassalleTailWeight
import Mathlib.Analysis.SpecificLimits.Normed

-- Module: Conjectures.LassalleBesselFreeCore
namespace LassalleRefinement

private theorem catalan_mul_fac (i : ℕ) :
    catalan i * i.factorial * (i + 1).factorial = (2 * i).factorial := by
  calc
    _ = ((i + 1) * catalan i) * i.factorial * i.factorial := by rw [Nat.factorial_succ]; ring
    _ = (2 * i).choose i * i.factorial * i.factorial := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom, Nat.two_mul]
    _ = _ := by
      have hh := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ 2 * i)
      rwa [show 2 * i - i = i by omega] at hh

noncomputable def uSeq (R : ℝ) (m : ℕ) : ℝ :=
  R ^ m / ((2 * m).factorial : ℝ) * (inverseCatalan m : ℝ)

noncomputable def fSeq (R : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * besselTerm R i

theorem uSeq_zero (R : ℝ) : uSeq R 0 = 1 := by
  simp [uSeq, inverseCatalan_zero]

theorem fSeq_zero (R : ℝ) : fSeq R 0 = 1 := by
  simp [fSeq, besselTerm]

theorem fSeq_conv_uSeq (R : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), fSeq R i * uSeq R (n - i) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [fSeq_zero, uSeq_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ', fSeq_zero, one_mul, Nat.sub_zero]
    have hu : uSeq R (k + 1) = - ∑ i ∈ Finset.range (k + 1), fSeq R (i + 1) * uSeq R (k - i) := by
      unfold uSeq
      rw [inverseCatalan_succ]
      push_cast
      rw [mul_neg, ← Fin.sum_univ_eq_sum_range]
      simp_rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro idx _
      set i := idx.val
      have hi : i < k + 1 := idx.isLt
      rw [chooseFast_eq, signedCatalan_eq]
      push_cast
      have hch := congrArg (fun x : ℕ => (x : ℝ))
        (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * (i + 1) ≤ 2 * (k + 1)))
      rw [show 2 * (k + 1) - 2 * (i + 1) = 2 * (k - i) by omega] at hch
      have hcat := congrArg (fun x : ℕ => (x : ℝ)) (catalan_mul_fac (i + 1))
      push_cast at hch hcat
      have hp : R ^ (k + 1) = R ^ (i + 1) * R ^ (k - i) := by
        rw [← pow_add]; congr 1; omega
      unfold fSeq besselTerm
      have hf1 : (((i + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hf2 : (((i + 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hf3 : (((2 * (k - i)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      have hf4 : (((2 * (k + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hp]
      field_simp
      rw [← hch, ← hcat]
      ring
    have halign : ∑ x ∈ Finset.range (k + 1), fSeq R (x + 1) * uSeq R (k + 1 - (x + 1)) =
        ∑ x ∈ Finset.range (k + 1), fSeq R (x + 1) * uSeq R (k - x) := by
      apply Finset.sum_congr rfl
      intro x _; congr 2; omega
    rw [halign, hu]
    ring

noncomputable def qSeq (R : ℝ) (k : ℕ) : ℝ := besselRealPartial R (k + 1)

noncomputable def gSeq (R : ℝ) : ℕ → ℝ
  | 0 => uSeq R 0
  | m + 1 => uSeq R (m + 1) - uSeq R m

theorem sum_gSeq (R : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), gSeq R j = uSeq R m := by
  induction m with
  | zero => simp [gSeq]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, gSeq]
    ring

theorem qSeq_zero (R : ℝ) : qSeq R 0 = 1 := by
  simp [qSeq, besselRealPartial, besselTerm]

theorem qSeq_succ_sub (R : ℝ) (k : ℕ) : qSeq R (k + 1) - qSeq R k = fSeq R (k + 1) := by
  unfold qSeq besselRealPartial fSeq
  rw [Finset.sum_range_succ]
  ring

theorem qSeq_conv_gSeq (R : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), qSeq R k * gSeq R (n - k) = if n = 0 then 1 else 0 := by
  rw [← fSeq_conv_uSeq R n]
  cases n with
  | zero => simp [qSeq_zero, fSeq_zero, gSeq]
  | succ m =>
    rw [Finset.sum_range_succ]
    have hstep : ∑ k ∈ Finset.range (m + 1), qSeq R k * gSeq R (m + 1 - k) =
        (∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m + 1 - k)) -
        (∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m - k)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show m + 1 - k = (m - k) + 1 by omega, gSeq]
      ring
    rw [hstep, show m + 1 - (m + 1) = 0 by omega, gSeq]
    have hcomb : (∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m + 1 - k)) +
        qSeq R (m + 1) * uSeq R 0 =
        ∑ k ∈ Finset.range (m + 2), qSeq R k * uSeq R (m + 1 - k) := by
      rw [Finset.sum_range_succ _ (m + 1), Nat.sub_self]
    have hre : (∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m + 1 - k) -
        ∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m - k)) + qSeq R (m + 1) * uSeq R 0 =
        (∑ k ∈ Finset.range (m + 2), qSeq R k * uSeq R (m + 1 - k)) -
        ∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m - k) := by linarith [hcomb]
    rw [hre, Finset.sum_range_succ' _ (m + 1), qSeq_zero, one_mul, Nat.sub_zero]
    have halign : ∑ k ∈ Finset.range (m + 1), qSeq R (k + 1) * uSeq R (m + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (m + 1), qSeq R (k + 1) * uSeq R (m - k) := by
      apply Finset.sum_congr rfl
      intro k _; congr 2; omega
    rw [halign]
    have hdiff : (∑ k ∈ Finset.range (m + 1), qSeq R (k + 1) * uSeq R (m - k) + uSeq R (m + 1)) -
        ∑ k ∈ Finset.range (m + 1), qSeq R k * uSeq R (m - k) =
        (∑ k ∈ Finset.range (m + 1), (qSeq R (k + 1) - qSeq R k) * uSeq R (m - k)) + uSeq R (m + 1) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    simp_rw [qSeq_succ_sub]
    rw [Finset.sum_range_succ' _ (m + 1), fSeq_zero, one_mul, Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro k _; congr 2; omega

theorem conv_assoc (b c : ℕ → ℝ) (n : ℕ) : ∀ (a : ℕ → ℝ),
    ∑ i ∈ Finset.range (n + 1), a i * (∑ j ∈ Finset.range (n - i + 1), b j * c (n - i - j)) =
    ∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * c (n - k) := by
  induction n with
  | zero => intro a; simp [mul_assoc]
  | succ n ih =>
    intro a
    rw [Finset.sum_range_succ' _ (n + 1), Nat.sub_zero]
    have h1 : ∑ k ∈ Finset.range (n + 1),
        a (k + 1) * ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1), b j * c (n + 1 - (k + 1) - j) =
        ∑ k ∈ Finset.range (n + 1),
        (fun i => a (i + 1)) k * ∑ j ∈ Finset.range (n - k + 1), b j * c (n - k - j) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show n + 1 - (k + 1) = n - k by omega]
    rw [h1, ih (fun i => a (i + 1))]
    rw [Finset.sum_range_succ' _ (n + 1), mul_add, Finset.mul_sum]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.sub_zero]
    have h2 : (∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), a (i + 1) * b (k - i)) * c (n - k)) +
        ((∑ x ∈ Finset.range (n + 1), a 0 * (b (x + 1) * c (n + 1 - (x + 1)))) + a 0 * (b 0 * c (n + 1))) =
        (∑ k ∈ Finset.range (n + 1), ((∑ i ∈ Finset.range (k + 1), a (i + 1) * b (k - i)) + a 0 * b (k + 1)) * c (n - k)) +
        (a 0 * b 0) * c (n + 1) := by
      have hm : ∑ x ∈ Finset.range (n + 1), a 0 * (b (x + 1) * c (n + 1 - (x + 1))) =
          ∑ k ∈ Finset.range (n + 1), (a 0 * b (k + 1)) * c (n - k) := by
        apply Finset.sum_congr rfl
        intro k _; rw [show n + 1 - (k + 1) = n - k by omega]; ring
      rw [hm, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro k _; ring
      · ring
    rw [h2]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [show n + 1 - (k + 1) = n - k by omega]
      congr 1
      rw [Finset.sum_range_succ' _ (k + 1), Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; congr 2; omega
    · simp

def pRat : ℕ → ℚ
  | 0 => 1
  | 1 => 14013108 / 16777216
  | 2 => 6881562 / 16777216
  | 3 => 2658142 / 16777216
  | 4 => 907199 / 16777216
  | 5 => 290005 / 16777216
  | 6 => 89583 / 16777216
  | 7 => 27190 / 16777216
  | 8 => 8180 / 16777216
  | 9 => 2450 / 16777216
  | _ => 0

def pSeq (j : ℕ) : ℝ := (pRat j : ℝ)

theorem pRat_nonneg (j : ℕ) : 0 ≤ pRat j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => unfold pRat; norm_num
  | n + 10 => simp [pRat]

theorem pSeq_nonneg (j : ℕ) : 0 ≤ pSeq j := by
  unfold pSeq; exact_mod_cast pRat_nonneg j

theorem pSeq_eq_zero_of_ge {j : ℕ} (hj : 10 ≤ j) : pSeq j = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 10 := ⟨j - 10, by omega⟩
  simp [pSeq, pRat]

noncomputable def eSeq (R : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => - ∑ j ∈ Finset.range (k + 2), pSeq j * qSeq R (k + 1 - j)


def dLoRat : ℚ := 7697581 / 2097152
def dHiRat : ℚ := 61580649 / 16777216

theorem dLo_dHi_enclose : dLoRat ≤ rootLo ∧ rootHi ≤ dHiRat := by decide +kernel

def qLoRat (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), besselFinite (if i % 2 = 1 then dHiRat else dLoRat) i

def qHiRat (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), besselFinite (if i % 2 = 1 then dLoRat else dHiRat) i

def ebRat : ℕ → ℚ
  | 0 => 0
  | 1 => 1 / 16777216
  | 2 => 1 / 16777216
  | 3 => 2 / 16777216
  | 4 => 2 / 16777216
  | 5 => 2 / 16777216
  | 6 => 2 / 16777216
  | 7 => 2 / 16777216
  | 8 => 2 / 16777216
  | 9 => 3 / 16777216
  | 10 => 735 / 16777216
  | 11 => 395 / 16777216
  | 12 => 96 / 16777216
  | 13 => 15 / 16777216
  | 14 => 4 / 16777216
  | 15 => 2 / 16777216
  | 16 => 2 / 16777216
  | _ => 0

theorem pq_rat_enclosure :
    ∀ k ∈ Finset.Icc 1 16,
      - ebRat k ≤ ∑ j ∈ Finset.range (k + 1), pRat j * qLoRat (k - j) ∧
      ∑ j ∈ Finset.range (k + 1), pRat j * qHiRat (k - j) ≤ ebRat k := by
  decide +kernel

theorem bessel_free_rat_certs :
    (∑ j ∈ Finset.range 10, pRat j * 2 ^ j) < 8 ∧
    (12 / 5 : ℚ) < (∑ j ∈ Finset.range 10, pRat j) ∧
    (∑ k ∈ Finset.range 17, ebRat k * 2 ^ k) +
      2 * (∑ j ∈ Finset.range 10, pRat j * 2 ^ j) * (besselPositive 4 9 * 2 ^ 8) < 1 / 6 := by
  decide +kernel

end LassalleRefinement

-- Module: Conjectures.LassalleBesselFreeBridge
namespace LassalleRefinement

theorem gSeq_rec (R : ℝ) (n : ℕ) :
    gSeq R n = pSeq n + ∑ k ∈ Finset.range (n + 1), eSeq R k * gSeq R (n - k) := by
  have hassoc := conv_assoc (qSeq R) (gSeq R) n pSeq
  simp_rw [qSeq_conv_gSeq] at hassoc
  have hlhs : ∑ i ∈ Finset.range (n + 1), pSeq i * (if n - i = 0 then (1 : ℝ) else 0) = pSeq n := by
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left rfl, mul_one]
    have hz : ∑ x ∈ Finset.range n, pSeq x * (if n - x = 0 then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [ite_eq_right (by omega), mul_zero]
    rw [hz, zero_add]
  rw [hlhs] at hassoc
  have hrhs : ∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), pSeq i * qSeq R (k - i)) * gSeq R (n - k) =
      gSeq R n - ∑ k ∈ Finset.range (n + 1), eSeq R k * gSeq R (n - k) := by
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
    have h0 : (∑ i ∈ Finset.range (0 + 1), pSeq i * qSeq R (0 - i)) * gSeq R (n - 0) = gSeq R n := by
      simp [pSeq, pRat, qSeq_zero]
    have he0 : eSeq R 0 * gSeq R (n - 0) = 0 := by simp [eSeq]
    rw [h0, he0, add_zero]
    have hsum : ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1 + 1), pSeq i * qSeq R (k + 1 - i)) * gSeq R (n - (k + 1)) =
        - ∑ k ∈ Finset.range n, eSeq R (k + 1) * gSeq R (n - (k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      show (∑ i ∈ Finset.range (k + 2), pSeq i * qSeq R (k + 1 - i)) * gSeq R (n - (k + 1)) =
        - (eSeq R (k + 1) * gSeq R (n - (k + 1)))
      unfold eSeq
      ring
    rw [hsum]; ring
  linarith

theorem qSeq_bounds {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ)) (k : ℕ) :
    (qLoRat k : ℝ) ≤ qSeq R k ∧ qSeq R k ≤ (qHiRat k : ℝ) := by
  have hdlo : (dLoRat : ℝ) ≤ R := (show (dLoRat : ℝ) ≤ (rootLo : ℝ) by exact_mod_cast dLo_dHi_enclose.1).trans hlo
  have hdhi : R ≤ (dHiRat : ℝ) := hhi.trans (by exact_mod_cast dLo_dHi_enclose.2)
  have hR0 : 0 ≤ (dLoRat : ℝ) := by norm_num [dLoRat]
  unfold qLoRat qHiRat qSeq besselRealPartial
  push_cast
  constructor <;> (apply Finset.sum_le_sum; intro i _)
  · rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · obtain ⟨m, rfl⟩ := Nat.even_iff.mpr h0
      have hm : ¬ ((m + m) % 2 = 1) := by omega
      rw [ite_eq_right hm, show m + m = 2 * m by omega]
      unfold besselFinite besselTerm
      push_cast
      have hden : (0 : ℝ) ≤ ((2 * m).factorial : ℝ) * ((2 * m + 1).factorial : ℝ) := by positivity
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hden
      have hp1 : (- (dLoRat : ℝ)) ^ (2 * m) = (dLoRat : ℝ) ^ (2 * m) := Even.neg_pow ⟨m, by omega⟩ _
      have hp2 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
      rw [hp1, hp2, one_mul]
      exact pow_le_pow_left₀ hR0 hdlo _
    · rw [ite_eq_left h1]
      obtain ⟨m, rfl⟩ := Nat.odd_iff.mpr h1
      unfold besselFinite besselTerm
      push_cast
      have hden : (0 : ℝ) ≤ ((2 * m + 1).factorial : ℝ) * ((2 * m + 1 + 1).factorial : ℝ) := by positivity
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hden
      have hp1 : (- (dHiRat : ℝ)) ^ (2 * m + 1) = - ((dHiRat : ℝ) ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ _
      have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [hp1, hp2, neg_one_mul, neg_le_neg_iff]
      exact pow_le_pow_left₀ (hR0.trans hdlo) hdhi _
  · rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · obtain ⟨m, rfl⟩ := Nat.even_iff.mpr h0
      have hm : ¬ ((m + m) % 2 = 1) := by omega
      rw [ite_eq_right hm, show m + m = 2 * m by omega]
      unfold besselFinite besselTerm
      push_cast
      have hden : (0 : ℝ) ≤ ((2 * m).factorial : ℝ) * ((2 * m + 1).factorial : ℝ) := by positivity
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hden
      have hp1 : (- (dHiRat : ℝ)) ^ (2 * m) = (dHiRat : ℝ) ^ (2 * m) := Even.neg_pow ⟨m, by omega⟩ _
      have hp2 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
      rw [hp1, hp2, one_mul]
      exact pow_le_pow_left₀ (hR0.trans hdlo) hdhi _
    · rw [ite_eq_left h1]
      obtain ⟨m, rfl⟩ := Nat.odd_iff.mpr h1
      unfold besselFinite besselTerm
      push_cast
      have hden : (0 : ℝ) ≤ ((2 * m + 1).factorial : ℝ) * ((2 * m + 1 + 1).factorial : ℝ) := by positivity
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hden
      have hp1 : (- (dLoRat : ℝ)) ^ (2 * m + 1) = - ((dLoRat : ℝ) ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ _
      have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [hp1, hp2, neg_one_mul, neg_le_neg_iff]
      exact pow_le_pow_left₀ hR0 hdlo _

theorem abs_eSeq_le_ebRat {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    {k : ℕ} (hk : k ≤ 16) : |eSeq R k| ≤ (ebRat k : ℝ) := by
  cases k with
  | zero => simp [eSeq, ebRat]
  | succ m =>
    have hmem : m + 1 ∈ Finset.Icc 1 16 := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    have hrat := pq_rat_enclosure (m + 1) hmem
    have hlo_r : (- (ebRat (m + 1) : ℝ)) ≤ ∑ j ∈ Finset.range (m + 2), pSeq j * (qLoRat (m + 1 - j) : ℝ) := by
      have h1 : ((- ebRat (m + 1) : ℚ) : ℝ) ≤ ((∑ j ∈ Finset.range (m + 2), pRat j * qLoRat (m + 1 - j) : ℚ) : ℝ) :=
        by exact_mod_cast hrat.1
      push_cast at h1; exact h1
    have hhi_r : ∑ j ∈ Finset.range (m + 2), pSeq j * (qHiRat (m + 1 - j) : ℝ) ≤ (ebRat (m + 1) : ℝ) := by
      have h2 : ((∑ j ∈ Finset.range (m + 2), pRat j * qHiRat (m + 1 - j) : ℚ) : ℝ) ≤ (ebRat (m + 1) : ℝ) :=
        by exact_mod_cast hrat.2
      push_cast at h2; exact h2
    have hmid_lo : ∑ j ∈ Finset.range (m + 2), pSeq j * (qLoRat (m + 1 - j) : ℝ) ≤
        ∑ j ∈ Finset.range (m + 2), pSeq j * qSeq R (m + 1 - j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (qSeq_bounds hlo hhi _).1 (pSeq_nonneg j)
    have hmid_hi : ∑ j ∈ Finset.range (m + 2), pSeq j * qSeq R (m + 1 - j) ≤
        ∑ j ∈ Finset.range (m + 2), pSeq j * (qHiRat (m + 1 - j) : ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (qSeq_bounds hlo hhi _).2 (pSeq_nonneg j)
    unfold eSeq
    rw [abs_neg, abs_le]
    exact ⟨hlo_r.trans hmid_lo, hmid_hi.trans hhi_r⟩

theorem besselTerm_weighted_decay_aux (d : ℕ) :
    besselTerm (rootHi : ℝ) (8 + d + 1) * (2 : ℝ) ^ (8 + d) ≤
      (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hR0 : 0 ≤ (rootHi : ℝ) := by norm_num [rootHi]
    have hR4 : (rootHi : ℝ) ≤ 4 := by norm_num [rootHi]
    have hstep := besselTerm_small_ratio hR0 (by omega : 8 ≤ 8 + (d + 1) + 1)
    rw [show 8 + (d + 1) + 1 - 1 = 8 + d + 1 by omega] at hstep
    have hrat : (rootHi : ℝ) / 72 * 2 ≤ 1 / 4 := by linarith
    calc
      besselTerm (rootHi : ℝ) (8 + (d + 1) + 1) * (2 : ℝ) ^ (8 + (d + 1))
        = (besselTerm (rootHi : ℝ) (8 + (d + 1) + 1) * 2) * (2 : ℝ) ^ (8 + d) := by
          rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ]; ring
      _ ≤ ((rootHi : ℝ) / 72 * 2) * (besselTerm (rootHi : ℝ) (8 + d + 1) * (2 : ℝ) ^ (8 + d)) := by
          have hp : 0 ≤ (2 : ℝ) ^ (8 + d) := by positivity
          nlinarith [besselTerm_nonneg hR0 (8 + d + 1)]
      _ ≤ (1 / 2 : ℝ) * ((besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ d) := by
          have hb0 : 0 ≤ besselTerm (rootHi : ℝ) (8 + d + 1) * (2 : ℝ) ^ (8 + d) :=
            mul_nonneg (besselTerm_nonneg hR0 _) (by positivity)
          have hb1 : 0 ≤ (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ d :=
            mul_nonneg (mul_nonneg (besselTerm_nonneg hR0 _) (by positivity)) (by positivity)
          nlinarith [ih]
      _ = (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ (d + 1) := by
          rw [pow_succ]; ring

theorem besselTerm_weighted_decay {m : ℕ} (hm : 8 ≤ m) :
    besselTerm (rootHi : ℝ) (m + 1) * (2 : ℝ) ^ m ≤
      (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ (m - 8) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 8 + d := ⟨m - 8, by omega⟩
  rw [Nat.add_sub_cancel_left]
  exact besselTerm_weighted_decay_aux d

theorem abs_eSeq_tail_bound {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    (hroot : besselRealSeries R = 0) (r : ℕ) :
    |eSeq R (17 + r)| * (2 : ℝ) ^ (17 + r) ≤
      ((∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
        (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8)) * (1 / 2 : ℝ) ^ r := by
  have hR0 : 0 ≤ R := (by norm_num [rootLo] : (0 : ℝ) ≤ (rootLo : ℝ)).trans hlo
  have hR4 : R ≤ 4 := hhi.trans (by norm_num [rootHi])
  have he : eSeq R (17 + r) = - ∑ j ∈ Finset.range 10, pSeq j * qSeq R (17 + r - j) := by
    rw [show 17 + r = (16 + r) + 1 by omega, eSeq]
    congr 1
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : 10 ≤ 16 + r + 2))
    intro j _ hj10
    rw [pSeq_eq_zero_of_ge (by simp only [Finset.mem_range, not_lt] at hj10; exact hj10), zero_mul]
  rw [he, abs_neg]
  calc
    |∑ j ∈ Finset.range 10, pSeq j * qSeq R (17 + r - j)| * (2 : ℝ) ^ (17 + r)
      ≤ (∑ j ∈ Finset.range 10, |pSeq j * qSeq R (17 + r - j)|) * (2 : ℝ) ^ (17 + r) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j ∈ Finset.range 10, (pSeq j * (2 : ℝ) ^ j) *
          (|qSeq R (17 + r - j)| * (2 : ℝ) ^ (17 + r - j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [abs_mul, abs_of_nonneg (pSeq_nonneg j)]
        have hp : (2 : ℝ) ^ (17 + r) = (2 : ℝ) ^ j * (2 : ℝ) ^ (17 + r - j) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
    _ ≤ ∑ j ∈ Finset.range 10, (pSeq j * (2 : ℝ) ^ j) *
          ((besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ r) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pSeq_nonneg j) (by positivity))
        have hq : |qSeq R (17 + r - j)| ≤ besselTerm (rootHi : ℝ) (17 + r - j + 1) := by
          have herr := besselRealSeries_error hR0 hR4 (17 + r - j)
          rw [hroot, zero_sub, abs_neg] at herr
          refine herr.trans ?_
          unfold besselTerm
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hR0 hhi _) (by positivity)
        have hdec := besselTerm_weighted_decay (by omega : 8 ≤ 17 + r - j)
        have hpow : (1 / 2 : ℝ) ^ (17 + r - j - 8) ≤ (1 / 2 : ℝ) ^ r :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hRHi0 : 0 ≤ besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8 :=
          mul_nonneg (besselTerm_nonneg (by norm_num [rootHi]) _) (by positivity)
        calc
          |qSeq R (17 + r - j)| * (2 : ℝ) ^ (17 + r - j)
            ≤ besselTerm (rootHi : ℝ) (17 + r - j + 1) * (2 : ℝ) ^ (17 + r - j) :=
              mul_le_mul_of_nonneg_right hq (by positivity)
          _ ≤ (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ (17 + r - j - 8) := hdec
          _ ≤ (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) * (1 / 2 : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left hpow hRHi0
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem sum_eSeq_weighted_le {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    (hroot : besselRealSeries R = 0) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), |eSeq R k| * (2 : ℝ) ^ k ≤ 1 / 6 := by
  have h17 : ∑ k ∈ Finset.range 17, |eSeq R k| * (2 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range 17, (ebRat k : ℝ) * (2 : ℝ) ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right
      (abs_eSeq_le_ebRat hlo hhi (by have := Finset.mem_range.mp hk; omega)) (by positivity)
  have hcert := bessel_free_rat_certs.2.2
  have hcert_r : ((∑ k ∈ Finset.range 17, ebRat k * 2 ^ k +
      2 * (∑ j ∈ Finset.range 10, pRat j * 2 ^ j) * (besselPositive 4 9 * 2 ^ 8) : ℚ) : ℝ) <
      ((1 / 6 : ℚ) : ℝ) := by exact_mod_cast hcert
  have hb4 : besselTerm (rootHi : ℝ) 9 ≤ (besselPositive 4 9 : ℝ) := by
    rw [besselTerm_cast]
    unfold besselTerm
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num [rootHi]) (by norm_num [rootHi]) _) (by positivity)
  push_cast at hcert_r
  by_cases hN : N + 1 ≤ 17
  · have hsub : ∑ k ∈ Finset.range (N + 1), |eSeq R k| * (2 : ℝ) ^ k ≤
        ∑ k ∈ Finset.range 17, |eSeq R k| * (2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        (fun _ _ _ => mul_nonneg (abs_nonneg _) (by positivity))
    have htail_pos : 0 ≤ 2 * (∑ j ∈ Finset.range 10, (pRat j : ℝ) * (2 : ℝ) ^ j) *
        ((besselPositive 4 9 : ℝ) * (2 : ℝ) ^ 8) := by
      have hp : 0 ≤ ∑ j ∈ Finset.range 10, (pRat j : ℝ) * (2 : ℝ) ^ j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (pSeq_nonneg j) (by positivity)
      exact mul_nonneg (mul_nonneg (by norm_num) hp)
        (mul_nonneg (by rw [besselTerm_cast]; exact besselTerm_nonneg (by norm_num) _) (by positivity))
    push_cast [besselPositive] at htail_pos hcert_r
    linarith [hsub.trans h17]
  · obtain ⟨M, hM⟩ : ∃ M, N + 1 = 17 + M := ⟨N + 1 - 17, by omega⟩
    rw [hM, Finset.sum_range_add]
    have hgeom : ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ r ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hp : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
      have hd : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
      rw [hd]; linarith
    have hC0 : 0 ≤ (∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
        (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8) :=
      mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (pSeq_nonneg j) (by positivity))
        (mul_nonneg (besselTerm_nonneg (by norm_num [rootHi]) _) (by positivity))
    have hp0 : 0 ≤ ∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (pSeq_nonneg j) (by positivity)
    have htail : ∑ r ∈ Finset.range M, |eSeq R (17 + r)| * (2 : ℝ) ^ (17 + r) ≤
        2 * (∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
          ((besselPositive 4 9 : ℝ) * (2 : ℝ) ^ 8) := by
      calc
        _ ≤ ∑ r ∈ Finset.range M,
            ((∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
              (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8)) * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum fun r _ => abs_eSeq_tail_bound hlo hhi hroot r
        _ = ((∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
              (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8)) * (∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ r) := by
          rw [← Finset.mul_sum]
        _ ≤ ((∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
              (besselTerm (rootHi : ℝ) 9 * (2 : ℝ) ^ 8)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hC0
        _ ≤ ((∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j) *
              ((besselPositive 4 9 : ℝ) * (2 : ℝ) ^ 8)) * 2 := by nlinarith
        _ = _ := by ring
    unfold pSeq at htail
    push_cast [besselPositive] at htail hcert_r
    linarith [h17, htail, hcert_r]

theorem conv_l1_le (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (N : ℕ) :
    ∀ (A : ℕ → ℝ), (∀ k, 0 ≤ A k) →
      ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1), A k * B (n - k) ≤
        (∑ k ∈ Finset.range (N + 1), A k) * (∑ m ∈ Finset.range (N + 1), B m) := by
  induction N with
  | zero => intro A _; simp
  | succ N ih =>
    intro A hA
    rw [Finset.sum_range_succ' _ (N + 1)]
    have hz0 : ∑ k ∈ Finset.range (0 + 1), A k * B (0 - k) = A 0 * B 0 := by simp
    rw [hz0]
    have hsplit : ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1 + 1), A k * B (m + 1 - k) =
        (∑ m ∈ Finset.range (N + 1), A 0 * B (m + 1)) +
        ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), A (k + 1) * B (m - k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_range_succ' _ (m + 1), Nat.sub_zero]
      have halign : ∑ k ∈ Finset.range (m + 1), A (k + 1) * B (m + 1 - (k + 1)) =
          ∑ k ∈ Finset.range (m + 1), A (k + 1) * B (m - k) := by
        apply Finset.sum_congr rfl; intro k _; congr 2; omega
      rw [halign]; ring
    rw [hsplit]
    have hih := ih (fun k => A (k + 1)) (fun k => hA (k + 1))
    have hBmono : ∑ m ∈ Finset.range (N + 1), B m ≤ ∑ m ∈ Finset.range (N + 2), B m := by
      rw [Finset.sum_range_succ B (N + 1)]; linarith [hB (N + 1)]
    have hApos : 0 ≤ ∑ k ∈ Finset.range (N + 1), A (k + 1) :=
      Finset.sum_nonneg fun k _ => hA (k + 1)
    have hih2 : (∑ k ∈ Finset.range (N + 1), A (k + 1)) * (∑ m ∈ Finset.range (N + 1), B m) ≤
        (∑ k ∈ Finset.range (N + 1), A (k + 1)) * (∑ m ∈ Finset.range (N + 2), B m) :=
      mul_le_mul_of_nonneg_left hBmono hApos
    have hA0 : (∑ m ∈ Finset.range (N + 1), A 0 * B (m + 1)) + A 0 * B 0 =
        A 0 * ∑ m ∈ Finset.range (N + 2), B m := by
      rw [Finset.sum_range_succ' B (N + 1), mul_add, Finset.mul_sum]
    have htot : A 0 * (∑ m ∈ Finset.range (N + 2), B m) +
        (∑ k ∈ Finset.range (N + 1), A (k + 1)) * (∑ m ∈ Finset.range (N + 2), B m) =
        (∑ k ∈ Finset.range (N + 2), A k) * (∑ m ∈ Finset.range (N + 2), B m) := by
      rw [Finset.sum_range_succ' A (N + 1)]; ring
    linarith [hih, hih2, hA0, htot]

theorem sum_pSeq_weighted_le (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), pSeq n * (2 : ℝ) ^ n ≤ 8 := by
  have hcert : ((∑ j ∈ Finset.range 10, pRat j * 2 ^ j : ℚ) : ℝ) < (8 : ℝ) :=
    by exact_mod_cast bessel_free_rat_certs.1
  push_cast at hcert
  have hsub : ∑ n ∈ Finset.range (N + 1), pSeq n * (2 : ℝ) ^ n ≤
      ∑ j ∈ Finset.range 10, pSeq j * (2 : ℝ) ^ j := by
    by_cases hN : N + 1 ≤ 10
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        (fun j _ _ => mul_nonneg (pSeq_nonneg j) (by positivity))
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : 10 ≤ N + 1))]
      intro j _ hj10
      rw [pSeq_eq_zero_of_ge (by simp only [Finset.mem_range, not_lt] at hj10; exact hj10), zero_mul]
  unfold pSeq at hsub ⊢
  linarith

theorem abs_gSeq_sub_pSeq_weighted {R : ℝ} (n : ℕ) :
    |gSeq R n - pSeq n| * (2 : ℝ) ^ n ≤
      ∑ k ∈ Finset.range (n + 1), (|eSeq R k| * (2 : ℝ) ^ k) * (|gSeq R (n - k)| * (2 : ℝ) ^ (n - k)) := by
  have h := gSeq_rec R n
  have hsub : gSeq R n - pSeq n = ∑ k ∈ Finset.range (n + 1), eSeq R k * gSeq R (n - k) := by linarith
  rw [hsub]
  calc
    |∑ k ∈ Finset.range (n + 1), eSeq R k * gSeq R (n - k)| * (2 : ℝ) ^ n
      ≤ (∑ k ∈ Finset.range (n + 1), |eSeq R k * gSeq R (n - k)|) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [abs_mul]
      have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; ring

theorem sum_gSeq_weighted_le {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    (hroot : besselRealSeries R = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), |gSeq R n| * (2 : ℝ) ^ n ≤ 48 / 5 := by
  have hconv : ∑ n ∈ Finset.range (N + 1), |gSeq R n - pSeq n| * (2 : ℝ) ^ n ≤
      (1 / 6 : ℝ) * (∑ m ∈ Finset.range (N + 1), |gSeq R m| * (2 : ℝ) ^ m) := by
    calc
      _ ≤ ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
            (|eSeq R k| * (2 : ℝ) ^ k) * (|gSeq R (n - k)| * (2 : ℝ) ^ (n - k)) :=
        Finset.sum_le_sum fun n _ => abs_gSeq_sub_pSeq_weighted n
      _ ≤ (∑ k ∈ Finset.range (N + 1), |eSeq R k| * (2 : ℝ) ^ k) *
            (∑ m ∈ Finset.range (N + 1), |gSeq R m| * (2 : ℝ) ^ m) :=
        conv_l1_le _ (fun m => mul_nonneg (abs_nonneg _) (by positivity)) N _
          (fun k => mul_nonneg (abs_nonneg _) (by positivity))
      _ ≤ (1 / 6 : ℝ) * (∑ m ∈ Finset.range (N + 1), |gSeq R m| * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right (sum_eSeq_weighted_le hlo hhi hroot N)
          (Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (by positivity))
  have htri : ∑ n ∈ Finset.range (N + 1), |gSeq R n| * (2 : ℝ) ^ n ≤
      (∑ n ∈ Finset.range (N + 1), pSeq n * (2 : ℝ) ^ n) +
      (∑ n ∈ Finset.range (N + 1), |gSeq R n - pSeq n| * (2 : ℝ) ^ n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    have ha : |gSeq R n| ≤ pSeq n + |gSeq R n - pSeq n| := by
      have h1 := abs_add_le (pSeq n) (gSeq R n - pSeq n)
      rw [add_sub_cancel, abs_of_nonneg (pSeq_nonneg n)] at h1
      exact h1
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have hp := sum_pSeq_weighted_le N
  linarith

private theorem tsum_le_of_sum_range_le_real {f : ℕ → ℝ} {c : ℝ}
    (hf : Summable f) (hb : ∀ N, ∑ n ∈ Finset.range N, f n ≤ c) :
    (∑' n, f n) ≤ c :=
  le_of_tendsto' hf.hasSum.tendsto_sum_nat hb

theorem gSeq_weighted_summable {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    (hroot : besselRealSeries R = 0) :
    Summable (fun n => |gSeq R n| * (2 : ℝ) ^ n) := by
  refine summable_of_sum_range_le (c := 48 / 5) (fun n => mul_nonneg (abs_nonneg _) (by positivity)) (fun N => ?_)
  cases N with
  | zero => simp; norm_num
  | succ N => exact sum_gSeq_weighted_le hlo hhi hroot N

theorem gSeq_summable {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    (hroot : besselRealSeries R = 0) : Summable (gSeq R) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (gSeq_weighted_summable hlo hhi hroot)
  rw [Real.norm_eq_abs]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith [abs_nonneg (gSeq R n)]

theorem sum_abs_gSeq_sub_pSeq_le {R : ℝ} (hlo : (rootLo : ℝ) ≤ R) (hhi : R ≤ (rootHi : ℝ))
    (hroot : besselRealSeries R = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), |gSeq R n - pSeq n| ≤ 4 / 5 := by
  have hz : gSeq R 0 - pSeq 0 = 0 := by simp [gSeq, uSeq_zero, pSeq, pRat]
  have h2 : ∑ n ∈ Finset.range (N + 1), |gSeq R n - pSeq n| * 2 ≤
      ∑ n ∈ Finset.range (N + 1), |gSeq R n - pSeq n| * (2 : ℝ) ^ n := by
    apply Finset.sum_le_sum
    intro n _
    cases n with
    | zero => simp [hz]
    | succ m =>
      have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have hconv : ∑ n ∈ Finset.range (N + 1), |gSeq R n - pSeq n| * (2 : ℝ) ^ n ≤ 8 / 5 := by
    calc
      _ ≤ ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
            (|eSeq R k| * (2 : ℝ) ^ k) * (|gSeq R (n - k)| * (2 : ℝ) ^ (n - k)) :=
        Finset.sum_le_sum fun n _ => abs_gSeq_sub_pSeq_weighted n
      _ ≤ (∑ k ∈ Finset.range (N + 1), |eSeq R k| * (2 : ℝ) ^ k) *
            (∑ m ∈ Finset.range (N + 1), |gSeq R m| * (2 : ℝ) ^ m) :=
        conv_l1_le _ (fun m => mul_nonneg (abs_nonneg _) (by positivity)) N _
          (fun k => mul_nonneg (abs_nonneg _) (by positivity))
      _ ≤ (1 / 6 : ℝ) * (48 / 5 : ℝ) := by
        have he := sum_eSeq_weighted_le hlo hhi hroot N
        have hg := sum_gSeq_weighted_le hlo hhi hroot N
        have hg0 : 0 ≤ ∑ m ∈ Finset.range (N + 1), |gSeq R m| * (2 : ℝ) ^ m :=
          Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (by positivity)
        nlinarith
      _ = 8 / 5 := by norm_num
  rw [← Finset.sum_mul] at h2
  linarith

theorem sum_pSeq_gt_twelve_fifths : (12 / 5 : ℝ) < ∑ j ∈ Finset.range 10, pSeq j := by
  have hq := bessel_free_rat_certs.2.1
  have hr : ((12 / 5 : ℚ) : ℝ) < ((∑ j ∈ Finset.range 10, pRat j : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hr
  exact hr

/-- Elementary Bessel-free theorem proving the normalized inverse-Catalan bounds
    required for the eventual approximation step. -/
theorem bessel_free_inverse_bounds :
    ∃ R M : ℝ, (rootLo : ℝ) ≤ R ∧ R ≤ (rootHi : ℝ) ∧ 0 < M ∧
      ∀ m : ℕ, |uSeq R m / M| ≤ 2 ∧ |uSeq R m / M - 1| ≤ 32 * (1 / 2 : ℝ) ^ m := by
  obtain ⟨R, ⟨hlo, hhi⟩, hroot⟩ := besselRealSeries_root_in_bracket
  have hg_sum := gSeq_summable hlo hhi hroot
  have hgw_sum := gSeq_weighted_summable hlo hhi hroot
  have hgw_tsum : (∑' n, |gSeq R n| * (2 : ℝ) ^ n) ≤ 48 / 5 := by
    refine tsum_le_of_sum_range_le_real hgw_sum (fun N => ?_)
    cases N with
    | zero => simp; norm_num
    | succ N => exact sum_gSeq_weighted_le hlo hhi hroot N
  have hp_sum : Summable pSeq :=
    summable_of_ne_finset_zero (s := Finset.range 10) fun j hj =>
      pSeq_eq_zero_of_ge (by simp only [Finset.mem_range, not_lt] at hj; exact hj)
  have hp_tsum : (∑' j, pSeq j) = ∑ j ∈ Finset.range 10, pSeq j :=
    tsum_eq_sum fun j hj =>
      pSeq_eq_zero_of_ge (by simp only [Finset.mem_range, not_lt] at hj; exact hj)
  have hdiff_abs_sum : Summable (fun n => |gSeq R n - pSeq n|) := by
    refine summable_of_sum_range_le (c := 4 / 5) (fun _ => abs_nonneg _) (fun N => ?_)
    cases N with
    | zero => simp; norm_num
    | succ N => exact sum_abs_gSeq_sub_pSeq_le hlo hhi hroot N
  have hdiff_norm_sum : Summable (fun n => ‖gSeq R n - pSeq n‖) := by
    simpa only [Real.norm_eq_abs] using hdiff_abs_sum
  have hM_sub : |(∑' n, gSeq R n) - ∑ j ∈ Finset.range 10, pSeq j| ≤ 4 / 5 := by
    have heq : (∑' n, gSeq R n) - ∑ j ∈ Finset.range 10, pSeq j = ∑' n, (gSeq R n - pSeq n) := by
      rw [← hp_tsum, ← hg_sum.tsum_sub hp_sum]
    rw [heq]
    calc
      |∑' n, (gSeq R n - pSeq n)| = ‖∑' n, (gSeq R n - pSeq n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖gSeq R n - pSeq n‖ := norm_tsum_le_tsum_norm hdiff_norm_sum
      _ = ∑' n, |gSeq R n - pSeq n| := by simp only [Real.norm_eq_abs]
      _ ≤ 4 / 5 := tsum_le_of_sum_range_le_real hdiff_abs_sum fun N => by
        cases N with
        | zero => simp; norm_num
        | succ N => exact sum_abs_gSeq_sub_pSeq_le hlo hhi hroot N
  have hp_gt := sum_pSeq_gt_twelve_fifths
  generalize hM_def : (∑' n, gSeq R n) = M at hM_sub
  generalize hP_def : (∑ j ∈ Finset.range 10, pSeq j) = P10 at hM_sub hp_gt
  have hM_gt : (8 / 5 : ℝ) < M := by linarith [(abs_le.mp hM_sub).1]
  have hM_pos : 0 < M := by linarith
  refine ⟨R, M, hlo, hhi, hM_pos, fun m => ?_⟩
  have htail : |uSeq R m - M| ≤ (24 / 5 : ℝ) * (1 / 2 : ℝ) ^ m := by
    have hsplit := hg_sum.sum_add_tsum_nat_add (m + 1)
    rw [sum_gSeq, hM_def] at hsplit
    have hdiff : uSeq R m - M = - ∑' j, gSeq R (j + (m + 1)) := by linarith
    rw [hdiff, abs_neg]
    have hsh_w : Summable (fun j => |gSeq R (j + (m + 1))| * (2 : ℝ) ^ (j + (m + 1))) :=
      hgw_sum.comp_injective (add_left_injective (m + 1))
    have hsh_abs : Summable (fun j => |gSeq R (j + (m + 1))|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hsh_w
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (j + (m + 1)) := one_le_pow₀ (by norm_num)
      nlinarith [abs_nonneg (gSeq R (j + (m + 1)))]
    have hsh_norm : Summable (fun j => ‖gSeq R (j + (m + 1))‖) := by
      simpa only [Real.norm_eq_abs] using hsh_abs
    have hsh_tsum : (∑' j, |gSeq R (j + (m + 1))| * (2 : ℝ) ^ (j + (m + 1))) ≤ 48 / 5 := by
      have hpart := hgw_sum.sum_add_tsum_nat_add (m + 1)
      have hpos : 0 ≤ ∑ i ∈ Finset.range (m + 1), |gSeq R i| * (2 : ℝ) ^ i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)
      linarith [hgw_tsum]
    calc
      |∑' j, gSeq R (j + (m + 1))| = ‖∑' j, gSeq R (j + (m + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖gSeq R (j + (m + 1))‖ := norm_tsum_le_tsum_norm hsh_norm
      _ = ∑' j, |gSeq R (j + (m + 1))| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' j, ((1 / 2 : ℝ) ^ (m + 1) * (|gSeq R (j + (m + 1))| * (2 : ℝ) ^ (j + (m + 1)))) := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsh_abs (hsh_w.mul_left _)
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hm1 : (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (j + (m + 1)) = (2 : ℝ) ^ j := by
          rw [pow_add (2 : ℝ) j (m + 1), mul_comm ((2 : ℝ) ^ j), ← mul_assoc, ← mul_pow]
          norm_num
        calc
          |gSeq R (j + (m + 1))| ≤ |gSeq R (j + (m + 1))| * (2 : ℝ) ^ j := by
            nlinarith [abs_nonneg (gSeq R (j + (m + 1)))]
          _ = _ := by rw [← hm1]; ring
      _ = (1 / 2 : ℝ) ^ (m + 1) * ∑' j, (|gSeq R (j + (m + 1))| * (2 : ℝ) ^ (j + (m + 1))) := tsum_mul_left
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) * (48 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hsh_tsum (by positivity)
      _ = (24 / 5 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring
  have hres3 : |uSeq R m / M - 1| ≤ 3 * (1 / 2 : ℝ) ^ m := by
    have hdiv : uSeq R m / M - 1 = (uSeq R m - M) / M := by field_simp
    rw [hdiv, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    have hp0 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  constructor
  · match m with
    | 0 =>
      rw [uSeq_zero, abs_div, abs_one, abs_of_pos hM_pos]
      exact (div_le_iff₀ hM_pos).mpr (by linarith)
    | 1 =>
      have hi1 : inverseCatalan 1 = 1 := by decide +kernel
      have hu1 : uSeq R 1 = R / 2 := by
        unfold uSeq; rw [hi1]; norm_num
      have hR0 : 0 ≤ R := (by norm_num [rootLo] : (0 : ℝ) ≤ (rootLo : ℝ)).trans hlo
      have hR4 : R ≤ 4 := hhi.trans (by norm_num [rootHi])
      rw [hu1, abs_div, abs_of_nonneg (by linarith), abs_of_pos hM_pos]
      exact (div_le_iff₀ hM_pos).mpr (by linarith)
    | n + 2 =>
      have hp2 : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hr : |uSeq R (n + 2) / M - 1| ≤ 3 / 4 := by linarith
      have habs := abs_add_le (1 : ℝ) (uSeq R (n + 2) / M - 1)
      rw [add_sub_cancel, abs_one] at habs
      linarith
  · have hp0 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith

end LassalleRefinement
