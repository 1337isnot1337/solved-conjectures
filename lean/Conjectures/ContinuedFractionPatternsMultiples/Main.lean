import Conjectures.ContinuedFractionPatternsMultiples.Horizontal

/-!
# Recurrent continued fraction patterns in integer multiples

The theorem of `PROOF.md`, assuming the cited Theorem 1.11 of Einsiedler, Fishman and Shapira.
-/

namespace ContinuedFractionPatternsMultiples

open Filter
open QueffelecContinuedFractionNormal

/-- The case `M = 1`: some positive multiple contains the word infinitely often. -/
theorem exists_multiple_frequently_occurs (hE : EFSTheorem111) {c α : ℝ} (hc : 0 < c)
    (hb : Bad c α) {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ n : ℕ, 0 < n ∧ ∃ᶠ i in atTop, Occurs (n * α) w i := by
  by_contra h
  have hfin : ∀ n : ℕ, 0 < n → ∃ N₀, ∀ i, Occurs (n * α) w i → i < N₀ := by
    intro n hn
    have h' : ¬ ∃ᶠ i in atTop, Occurs (n * α) w i := fun hf => h ⟨n, hn, hf⟩
    rw [not_frequently, eventually_atTop] at h'
    obtain ⟨N₀, hN₀⟩ := h'
    exact ⟨N₀, fun i hi => by by_contra hle; exact hN₀ i (not_lt.1 hle) hi⟩
  obtain ⟨hav, havW⟩ := avoid_Qα hc hb hw hfin
  exact horizontal_contradiction hE hc hb hav havW

/-- **Theorem (conditional on the cited Theorem 1.11 of Einsiedler, Fishman and Shapira).** Let
`α` be badly approximable. For every finite word `w` of positive integers and every positive
integer `M` there is a positive multiple `n` of `M` such that `w` occurs infinitely often in the
partial quotients of `n α`. -/
theorem recurrent_patterns_of_EFS (hE : EFSTheorem111) {α : ℝ} (hα : ∃ c > 0, Bad c α)
    {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) {M : ℕ} (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ ∃ᶠ i in atTop, Occurs (n * α) w i := by
  obtain ⟨c, hc, hb⟩ := hα
  have hb' := bad_mul hb hM
  obtain ⟨n, hn, hf⟩ :=
    exists_multiple_frequently_occurs hE (div_pos hc (by exact_mod_cast hM)) hb' hw
  refine ⟨n * M, Nat.mul_pos hn hM, dvd_mul_left _ _, ?_⟩
  have e : ((n * M : ℕ) : ℝ) * α = n * (M * α) := by push_cast; ring
  rwa [e]

end ContinuedFractionPatternsMultiples
