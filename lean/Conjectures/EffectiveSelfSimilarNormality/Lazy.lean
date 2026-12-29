import Conjectures.PisotRajchmanNormality.Reduction

/-!
# A second system with the same invariant law

The maps `F i` and `F i ∘ F j`, with weights `p i / 2` and `p i p j / 2`, have the same invariant
law as the maps `F i`. Two letters of the new system differ in length by the length of any given
old letter. This replaces the additional identity map of the written proof: the new system is
still contracting.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped ENNReal

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- `c` writes the lengths `l` as combinations of at most two of the numbers `a`, and for each `j`
some two of these combinations differ by `a j` alone. -/
structure Table {M : ℕ} (l : Fin M → ℝ) (a : Fin m → ℝ) (c : Fin M → Fin m → ℕ) : Prop where
  sum_le : ∀ k, ∑ j, c k j ≤ 2
  eq : ∀ k, l k = ∑ j, (c k j : ℝ) * a j
  pair : ∀ j, ∃ α β, ∀ i, c β i = c α i + if i = j then 1 else 0

theorem exists_lazy (h : IsSelfSimilar μ p r t) (b : ℝ) :
    ∃ (M : ℕ) (p' r' t' : Fin M → ℝ) (c : Fin M → Fin m → ℕ), IsSelfSimilar μ p' r' t' ∧
      Table (lens b r') (lens b r) c := by
  classical
  have hP := h.prob
  let ι := Fin m ⊕ (Fin m × Fin m)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let P : ι → ℝ := Sum.elim (fun i => p i / 2) fun x => p x.1 * p x.2 / 2
  let R : ι → ℝ := Sum.elim r fun x => r x.1 * r x.2
  let U : ι → ℝ := Sum.elim t fun x => r x.1 * t x.2 + t x.1
  have hlr : ∀ i j, lens b (R ∘ e) (e.symm (Sum.inr (i, j))) = lens b r i + lens b r j := by
    intro i j
    simp only [lens, Function.comp, Equiv.apply_symm_apply, R, Sum.elim_inr, abs_mul]
    rw [Real.logb_mul (abs_pos.2 (h.ratio_ne i)).ne' (abs_pos.2 (h.ratio_ne j)).ne']; ring
  have hll : ∀ i, lens b (R ∘ e) (e.symm (Sum.inl i)) = lens b r i := by
    intro i
    simp [lens, R]
  have hmeas : ∀ a c : ℝ, Measurable fun u : ℝ => a * u + c := fun a c => by fun_prop
  let c : ι → Fin m → ℕ := Sum.elim (fun i j => if j = i then 1 else 0)
    fun x j => (if j = x.1 then 1 else 0) + if j = x.2 then 1 else 0
  refine ⟨Fintype.card ι, P ∘ e, R ∘ e, U ∘ e, c ∘ e, ⟨hP, ⟨fun k => ?_, ?_⟩, fun k => ?_, fun k => ?_, ?_⟩,
    ⟨fun k => ?_, fun k => ?_, fun j => ⟨e.symm (Sum.inl j), e.symm (Sum.inr (j, j)), fun i => by
      simp [c]⟩⟩⟩
  · simp only [Function.comp]
    rcases e k with i | ⟨i, j⟩
    · exact half_pos (h.weights.pos i)
    · exact half_pos (mul_pos (h.weights.pos i) (h.weights.pos j))
  · simp only [Function.comp]
    rw [Equiv.sum_comp e P, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [P, Sum.elim_inl, Sum.elim_inr, ← sum_div, ← mul_sum, h.weights.sum, mul_one]
    norm_num
  · simp only [Function.comp]
    rcases e k with i | ⟨i, j⟩
    · exact h.ratio_ne i
    · exact mul_ne_zero (h.ratio_ne i) (h.ratio_ne j)
  · simp only [Function.comp]
    rcases e k with i | ⟨i, j⟩
    · exact h.ratio_lt i
    · simp only [R, Sum.elim_inr, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.ratio_lt j).le).trans_lt (h.ratio_lt i)
  · -- invariance
    ext A hA
    have hinv : ∀ B, MeasurableSet B → μ B
        = ∑ j, ENNReal.ofReal (p j) * μ ((fun u => r j * u + t j) ⁻¹' B) := by
      intro B hB
      conv_lhs => rw [h.invariant]
      rw [Measure.finsetSum_apply]
      exact sum_congr rfl fun j _ => by
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmeas _ _) hB]
    rw [Measure.finsetSum_apply]
    have e1 : ∀ k : Fin (Fintype.card ι),
        (ENNReal.ofReal ((P ∘ e) k) • μ.map fun u => (R ∘ e) k * u + (U ∘ e) k) A
          = (fun x : ι => ENNReal.ofReal (P x) * μ ((fun u => R x * u + U x) ⁻¹' A)) (e k) := by
      intro k
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hmeas _ _) hA]; rfl
    simp only [e1]
    rw [Equiv.sum_comp e fun x : ι => ENNReal.ofReal (P x) * μ ((fun u => R x * u + U x) ⁻¹' A),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [P, R, U, Sum.elim_inl, Sum.elim_inr]
    have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have e2 : ∑ i, ENNReal.ofReal (p i / 2) * μ ((fun u => r i * u + t i) ⁻¹' A)
        = ENNReal.ofReal (1 / 2) * μ A := by
      rw [hinv A hA, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    have e3 : ∑ i, ∑ j, ENNReal.ofReal (p i * p j / 2)
        * μ ((fun u => r i * r j * u + (r i * t j + t i)) ⁻¹' A)
          = ENNReal.ofReal (1 / 2) * μ A := by
      conv_rhs => rw [hinv A hA, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hinv _ (hmeas (r i) (t i) hA), mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (h.weights.pos i).le)]
      congr 2
      · ring
      · ext u
        simp only [Set.mem_preimage]
        rw [show r i * r j * u + (r i * t j + t i) = r i * (r j * u + t j) + t i by ring]
    rw [e2, e3, ← add_mul, h2, one_mul]
  · simp only [Function.comp]
    rcases e k with i | ⟨i, j⟩ <;> simp [c, sum_add_distrib]
  · obtain ⟨x, rfl⟩ := e.symm.surjective k
    rcases x with i | ⟨i, j⟩
    · rw [hll]; simp [c]
    · rw [hlr]; simp [c, add_mul, sum_add_distrib]

end EffectiveSelfSimilarNormality
