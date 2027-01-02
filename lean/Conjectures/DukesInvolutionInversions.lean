import Conjectures.DukesInvolutionInversions.Statement
import Conjectures.DukesInvolutionInversions.LeftEnd
import Conjectures.DukesInvolutionInversions.RightEnd
import Conjectures.DukesInvolutionInversions.Ranks00To80
import Conjectures.DukesInvolutionInversions.Ranks81To100
import Conjectures.DukesInvolutionInversions.Ranks101To115
import Conjectures.DukesInvolutionInversions.Ranks116To124
import Conjectures.DukesInvolutionInversions.Ranks125To131

/-!
# Dukes, Conjecture 4.1(ii): step-two log-concavity of inversions in involutions

`count n k` is the number of permutations `w` of `Fin n` with `w (w i) = i` for all `i`
(the identity included) having exactly `k` inversions.  The conjecture, with the
classification of equality from the written proof, is

  `count n (k-2) * count n (k+2) ≤ count n k ^ 2` for `n ≥ 4`, `2 ≤ k ≤ n.choose 2 - 2`,
  with equality exactly at `(n,k) = (4,2), (4,4), (6,3), (6,5)`.

* `step_two_le_131` proves it unconditionally for `4 ≤ n ≤ 131`, by a packed-integer checker
  evaluated by the kernel on the rows produced by Dukes's recurrence (`gf_rec`, proved from
  the definition).
* `strict_right` proves strictness unconditionally for every `n ≥ 132` at the indices
  within 128 of the top degree `n.choose 2` (the range of `RIGHT.md`, "The last 128 places",
  by a prefix-sum argument), and `strict_left` proves it for every `n ≥ 4096` at
  `2 ≤ k ≤ 60` (`LEFT.md`, "The first 60 places").
* `step_two` proves the conjecture for every `n ≥ 4` from two hypotheses that are claims of
  the written proof itself, not formalized here: `CertificateClaim` (strictness for
  `132 ≤ n ≤ 4095` at the indices `2 ≤ k ≤ n.choose 2 - 129`, the part of the written
  proof's C++ certificate beyond the kernel range) and `AnalyticClaim` (strictness for
  `n ≥ 4096` at `61 ≤ k ≤ n.choose 2 - 129`, the analytic part of the written proof).
* `parity_unimodal_le_131` and `parity_unimodal` give the unimodality of each parity
  subsequence `j ↦ count n (2j+q)`.
-/

namespace DukesInvolutionInversions

open DukesSignedInvolutions (oneMode)

lemma tie_iff (n c : ℕ) : tie n c = true ↔ IsTie n c := by
  simp [tie, IsTie]

lemma of_okC {n c d0 d2 d4 : ℕ} (h : okC n c d0 d2 d4 = true) :
    0 < d2 ∧ d0 * d4 ≤ d2 ^ 2 ∧ (d0 * d4 = d2 ^ 2 ↔ IsTie n c) := by
  rw [← tie_iff]
  unfold okC at h
  cases ht : tie n c <;> simp only [ht, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.false_eq_true, ite_false, ite_true] at h <;> obtain ⟨h0, h1⟩ := h
  · refine ⟨h0, by rw [sq]; exact h1.le, fun e => absurd e ?_, fun e => absurd e (by simp)⟩
    rw [sq]; exact h1.ne
  · exact ⟨h0, by rw [sq, h1], fun _ => rfl, fun _ => by rw [sq, h1]⟩

lemma okC_le_131 (n c : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 131) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true := by
  rcases Nat.lt_or_ge n 81 with h | h
  · exact okC_0_80 n c hn (by omega) (by omega) hc hc'
  rcases Nat.lt_or_ge n 101 with h | h
  · exact okC_81_100 n c hn (by omega) (by omega) hc hc'
  rcases Nat.lt_or_ge n 116 with h | h
  · exact okC_101_115 n c hn (by omega) (by omega) hc hc'
  rcases Nat.lt_or_ge n 125 with h | h
  · exact okC_116_124 n c hn (by omega) (by omega) hc hc'
  exact okC_125_131 n c hn (by omega) hn' hc hc'

/-- The conjecture with its equality cases and the positivity of the interior coefficients,
for the ranks `4 ≤ n ≤ 131`. -/
theorem stepTwo_posAt_le_131 (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 131) : StepTwo n ∧ PosAt n := by
  refine ⟨fun k hk hk' => (of_okC (okC_le_131 n k hn hn' hk hk')).2, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · interval_cases i
    · rw [count_zero]; norm_num
    · rw [count_one]; omega
  · exact (of_okC (okC_le_131 n i hn hn' h2 hi)).1

/-- Dukes, Conjecture 4.1(ii), with the classification of equality, for `4 ≤ n ≤ 131`. -/
theorem step_two_le_131 (n k : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 131) (hl : 2 ≤ k)
    (hu : k + 2 ≤ n.choose 2) :
    count n (k-2) * count n (k+2) ≤ (count n k)^2 ∧
    (count n (k-2) * count n (k+2) = (count n k)^2 ↔
      (n = 4 ∧ (k = 2 ∨ k = 4)) ∨ (n = 6 ∧ (k = 3 ∨ k = 5))) :=
  (stepTwo_posAt_le_131 n hn hn').1 k hl hu

/-- The ranks `132 ≤ n ≤ 4095` of the written proof's finite certificate
(`check_determinants.cpp`), which are beyond the kernel evaluation here, at the indices not
covered by `strict_right`: strict step-two inequalities for `2 ≤ k` and
`k + 129 ≤ n.choose 2`.  A claim of the written proof, assumed. -/
def CertificateClaim : Prop :=
  ∀ n, 132 ≤ n → n ≤ 4095 → ∀ k, 2 ≤ k → k + 129 ≤ n.choose 2 →
    count n (k-2) * count n (k+2) < count n k ^ 2

/-- The analytic part of the written proof (`MIDDLE.md`, `RIGHT.md`, `LEFT.md`, resting on
`PATH.md` and `FOURIER.md`) at the indices it does not treat by the direct calculations
formalized in `strict_left` and `strict_right`: strict step-two inequalities for every rank
`n ≥ 4096` and every index `61 ≤ k` with `k + 129 ≤ n.choose 2`.  A claim of the written
proof, assumed. -/
def AnalyticClaim : Prop :=
  ∀ n, 4096 ≤ n → ∀ k, 61 ≤ k → k + 129 ≤ n.choose 2 →
    count n (k-2) * count n (k+2) < count n k ^ 2

/-- Strictness at every interior index of a rank `n ≥ 132`, from the two claims and the
formalized end ranges `strict_left`, `strict_right`. -/
lemma strictAt_of_claims (hc : CertificateClaim) (ha : AnalyticClaim) (n : ℕ) (hn : 132 ≤ n) :
    StrictAt n := by
  intro k hk hk'
  rcases Nat.lt_or_ge (n.choose 2) (k + 129) with h | h
  · exact strict_right n k hn hk hk' (by omega)
  rcases Nat.lt_or_ge n 4096 with h' | h'
  · exact hc n hn (by omega) k hk h
  rcases Nat.lt_or_ge k 61 with h'' | h''
  · exact strict_left n k h' hk (by omega)
  · exact ha n h' k h'' h

lemma stepTwo_posAt (hc : CertificateClaim) (ha : AnalyticClaim) (n : ℕ) (hn : 4 ≤ n) :
    StepTwo n ∧ PosAt n := by
  rcases Nat.lt_or_ge n 132 with h | h
  · exact stepTwo_posAt_le_131 n hn (by omega)
  have hs : StrictAt n := strictAt_of_claims hc ha n h
  exact ⟨stepTwo_of_strict (by omega) hs, posAt_of_strict (by omega) hs⟩

/-- Dukes, Conjecture 4.1(ii), with the classification of equality, for every `n ≥ 4`,
conditional on the two claims of the written proof that are not formalized. -/
theorem step_two (hc : CertificateClaim) (ha : AnalyticClaim) (n k : ℕ) (hn : 4 ≤ n)
    (hl : 2 ≤ k) (hu : k + 2 ≤ n.choose 2) :
    count n (k-2) * count n (k+2) ≤ (count n k)^2 ∧
    (count n (k-2) * count n (k+2) = (count n k)^2 ↔
      (n = 4 ∧ (k = 2 ∨ k = 4)) ∨ (n = 6 ∧ (k = 3 ∨ k = 5))) :=
  (stepTwo_posAt hc ha n hn).1 k hl hu

/-- Each parity subsequence `j ↦ count n (2j+q)` is unimodal, for `4 ≤ n ≤ 131`. -/
theorem parity_unimodal_le_131 (n q : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 131) (hq : q < 2) :
    oneMode (fun j => count n (2*j+q)) :=
  oneMode_of_stepTwo hn (stepTwo_posAt_le_131 n hn hn').1 (stepTwo_posAt_le_131 n hn hn').2 q hq

/-- Each parity subsequence `j ↦ count n (2j+q)` is unimodal, for every `n ≥ 4`,
conditional on the two claims of the written proof that are not formalized. -/
theorem parity_unimodal (hc : CertificateClaim) (ha : AnalyticClaim) (n q : ℕ) (hn : 4 ≤ n)
    (hq : q < 2) : oneMode (fun j => count n (2*j+q)) :=
  oneMode_of_stepTwo hn (stepTwo_posAt hc ha n hn).1 (stepTwo_posAt hc ha n hn).2 q hq

end DukesInvolutionInversions


namespace DukesInvolutionInversions

/-- Sanity check of the definition: the row of rank 4 is `1,3,1,2,1,1,1` (brute force gives
the same), read through the verified packed-row digits. -/
lemma count_four (k : ℕ) (hk : k < 7) :
    count 4 k = [1, 3, 1, 2, 1, 1, 1].getD k 0 := by
  have hb : gf 4 (1 : ℕ) < 2^16 := by
    have := totalPair_eq 4; simp only [Prod.ext_iff] at this
    rw [← this.1]; decide
  have e : row 16 4 = (rowPair 16 4).1 := by rw [rowPair_eq 16 4 (by norm_num)]
  rw [← digit_row 16 4 k hb, e]
  interval_cases k <;> decide +kernel

/-- The step-two tie at `(4, 2)` really occurs: `count 4 0 * count 4 4 = count 4 2 ^ 2`. -/
example : count 4 0 * count 4 4 = count 4 2 ^ 2 := by
  rw [count_four 0 (by norm_num), count_four 4 (by norm_num), count_four 2 (by norm_num)]; rfl

end DukesInvolutionInversions
