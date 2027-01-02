import Conjectures.DukesInvolutionInversions.Coefficients

/-!
# The statement and its consequences

`StepTwo n` is Dukes's Conjecture 4.1(ii) at rank `n`, with the exact equality cases.
`stepTwo_of_strict` reduces it, for a given rank, to the strict inequality at every interior
index; `oneMode_of_stepTwo` derives the unimodality of each parity subsequence.
-/

namespace DukesInvolutionInversions

open DukesSignedInvolutions (oneMode)

/-- The four exceptional pairs `(n, i)` of equality. -/
def IsTie (n i : ℕ) : Prop := (n = 4 ∧ (i = 2 ∨ i = 4)) ∨ (n = 6 ∧ (i = 3 ∨ i = 5))

/-- Dukes, Conjecture 4.1(ii), at rank `n`, together with the classification of equality. -/
def StepTwo (n : ℕ) : Prop :=
  ∀ k, 2 ≤ k → k + 2 ≤ n.choose 2 →
    count n (k-2) * count n (k+2) ≤ count n k ^ 2 ∧
    (count n (k-2) * count n (k+2) = count n k ^ 2 ↔ IsTie n k)

/-- The strict step-two inequality at every interior index of rank `n`. -/
def StrictAt (n : ℕ) : Prop :=
  ∀ k, 2 ≤ k → k + 2 ≤ n.choose 2 → count n (k-2) * count n (k+2) < count n k ^ 2

lemma not_isTie {n k : ℕ} (hn : 7 ≤ n) : ¬ IsTie n k := by
  unfold IsTie; omega

lemma stepTwo_of_strict {n : ℕ} (hn : 7 ≤ n) (h : StrictAt n) : StepTwo n := by
  intro k hk hk'
  have := h k hk hk'
  exact ⟨this.le, ⟨fun e => absurd e this.ne, fun t => absurd t (not_isTie hn)⟩⟩

/-- Positivity of the interior coefficients: `0 < count n i` for `i + 2 ≤ n.choose 2`. -/
def PosAt (n : ℕ) : Prop := ∀ i, i + 2 ≤ n.choose 2 → 0 < count n i

lemma posAt_of_strict {n : ℕ} (hn : 2 ≤ n) (h : StrictAt n) : PosAt n := by
  intro i hi
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · interval_cases i
    · rw [count_zero]; norm_num
    · rw [count_one]; omega
  · have := h i h2 hi
    rcases Nat.eq_zero_or_pos (count n i) with h0 | h0
    · rw [h0] at this; simp at this
    · exact h0

/-- A log-concave sequence of naturals in which a zero is followed by a zero, and which
vanishes eventually, is unimodal. -/
lemma oneMode_of_logConcave (b : ℕ → ℕ) (hz : ∀ j, b j = 0 → b (j+1) = 0)
    (hM : ∃ M, ∀ j ≥ M, b j = 0) (hlc : ∀ j, b j * b (j+2) ≤ b (j+1) ^ 2) : oneMode b := by
  classical
  by_cases hex : ∃ m, b (m+1) < b m
  · refine ⟨Nat.find hex, fun j hj => not_lt.mp (Nat.find_min hex hj), ?_⟩
    have key : ∀ j ≥ Nat.find hex, b (j+1) < b j ∨ b j = 0 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact Or.inl (Nat.find_spec hex)
      | succ j _ ih =>
        rcases ih with ih | ih
        · rcases Nat.eq_zero_or_pos (b (j+1)) with h0 | h0
          · exact Or.inr h0
          · left
            by_contra hc
            have hc : b (j+1) ≤ b (j+2) := not_lt.mp hc
            have := hlc j
            have h1 : b (j+1) * b (j+1) < b j * b (j+1) := Nat.mul_lt_mul_of_pos_right ih h0
            have h2 : b j * b (j+1) ≤ b j * b (j+2) := Nat.mul_le_mul_left _ hc
            nlinarith
        · exact Or.inr (hz j ih)
    intro j hj
    rcases key j hj with h | h
    · exact h.le
    · rw [h, hz j h]
  · push Not at hex
    obtain ⟨M, hM⟩ := hM
    have hall : ∀ j, b j = 0 := by
      intro j
      have : ∀ t, b j ≤ b (j + t) := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih => exact ih.trans (hex (j+t))
      have := this M
      rw [hM (j+M) (by omega)] at this
      omega
    exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => by rw [hall, hall]⟩

/-- Each parity subsequence `j ↦ count n (2j+q)` is unimodal, given the step-two
inequalities and the positivity of the interior coefficients. -/
lemma oneMode_of_stepTwo {n : ℕ} (hn : 4 ≤ n) (h : StepTwo n) (hp : PosAt n) (q : ℕ)
    (hq : q < 2) : oneMode (fun j => count n (2*j+q)) := by
  have hN : 6 ≤ n.choose 2 := by
    have := Nat.choose_le_choose 2 hn
    have e : Nat.choose 4 2 = 6 := by decide
    omega
  apply oneMode_of_logConcave
  · intro j hj
    have : n.choose 2 < 2*j+q + 2 := by
      by_contra hc
      have := hp (2*j+q) (by omega)
      omega
    exact count_eq_zero n _ (by omega)
  · exact ⟨n.choose 2 + 1, fun j hj => count_eq_zero n _ (by omega)⟩
  · intro j
    have e1 : 2*(j+2)+q = (2*(j+1)+q) + 2 := by ring
    have e0 : 2*j+q = (2*(j+1)+q) - 2 := by omega
    simp only [e1, e0]
    by_cases hk : 2*(j+1)+q + 2 ≤ n.choose 2
    · exact (h _ (by omega) hk).1
    · rw [count_eq_zero n (2*(j+1)+q+2) (by omega)]; simp

end DukesInvolutionInversions
