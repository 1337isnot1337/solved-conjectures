import Conjectures.FerayWordCycleTail
import Conjectures.FerayWordFactorCycles

/-! Transport the uniform cycle bound to the two factors of Féray's word on its original inputs. -/

namespace FerayConjugatePowerWord.Cycles

open MeasureTheory

/-- For uniform ordered pairs in a finite group, the product is uniform on the group. -/
theorem uniform_product_inputs {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (s : Set G) :
    (Measure.uniformOfFinset (Finset.univ : Finset (G × G))).real {p | p.1 * p.2 ∈ s} =
      (Measure.uniformOfFinset (Finset.univ : Finset G)).real s := by
  classical
  let u := Finset.univ.filter (fun x : G => x ∈ s)
  have hcard : (Finset.univ.filter (fun p : G × G => p.1 * p.2 ∈ s)).card =
      u.card * Fintype.card G := by
    rw [← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_nbij' (fun p : G × G => (p.1 * p.2, p.2))
      (fun p : G × G => (p.1 * p.2⁻¹, p.2))
    · intro p hp
      simpa [u] using hp
    · intro p hp
      simpa [u] using hp
    · intro p _
      simp
    · intro p _
      simp
  simp only [measureReal_def, Measure.uniformOfFinset_apply, Set.mem_ofPred_eq,
    ENNReal.toReal_div, ENNReal.toReal_natCast, hcard, Finset.card_univ,
    Fintype.card_prod, Nat.cast_mul]
  apply mul_div_mul_right
  simp

/-- For the original uniform ordered inputs, the square or conjugate exceeds its cycle cutoff
with probability at most (n + 1)/n⁴. -/
theorem uniform_word_factor_tail {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Measure.uniformOfFinset
      (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)))).real
      {p | 8 * Real.logb 2 n < (cycleCount ((p.1 * p.2) ^ 2) : ℝ) ∨
        4 * Real.logb 2 n < (cycleCount (p.2⁻¹ * (p.1 * p.2) * p.2) : ℝ)} ≤
      ((n : ℝ) + 1) / (n : ℝ) ^ 4 := by
  let s := {g : Equiv.Perm (Fin n) | 4 * Real.logb 2 n < (cycleCount g : ℝ)}
  have hEvent : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) |
      8 * Real.logb 2 n < (cycleCount ((p.1 * p.2) ^ 2) : ℝ) ∨
      4 * Real.logb 2 n < (cycleCount (p.2⁻¹ * (p.1 * p.2) * p.2) : ℝ)} =
      {p | p.1 * p.2 ∈ s} := by
    ext ⟨σ, τ⟩
    obtain ⟨hsq, hconj⟩ := word_factor_cycleCounts σ τ
    have hsq' : (cycleCount ((σ * τ) ^ 2) : ℝ) ≤ 2 * (cycleCount (σ * τ) : ℝ) := by
      exact_mod_cast hsq
    simp only [Set.mem_ofPred_eq, hconj, s]
    constructor
    · rintro (h | h)
      · linarith
      · exact h
    · exact Or.inr
  rw [hEvent, uniform_product_inputs s]
  exact uniform_cycle_tail hn

end FerayConjugatePowerWord.Cycles
