import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.Data.Nat.ModEq

/-!
# Balanced labellings

Random independent cyclic shifts of the rows of a square array make all generalized diagonals of
finitely many arrays nearly balanced. This is an application of Hoeffding's inequality.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace HausdorffMeasuresPlaneLine

/-- Summation over a shifted residue. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : 0 < b) (s : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.range b, f ((t + s) % b) = ∑ t ∈ Finset.range b, f t := by
  refine Finset.sum_bij (fun t _ => (t + s) % b) (fun t _ => Finset.mem_range.2 (Nat.mod_lt _ hb))
    (fun t ht u hu h => ?_) (fun u hu => ?_) (fun _ _ => rfl)
  · have h1 : t ≡ u [MOD b] := Nat.ModEq.add_right_cancel' s h
    have := h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.1 ht),
      Nat.mod_eq_of_lt (Finset.mem_range.1 hu)] at this
  · refine ⟨(u + (b - s % b)) % b, Finset.mem_range.2 (Nat.mod_lt _ hb), ?_⟩
    have h1 : s % b < b := Nat.mod_lt _ hb
    have h2 : (u + (b - s % b)) % b + s ≡ u [MOD b] := by
      calc (u + (b - s % b)) % b + s ≡ (u + (b - s % b)) + s % b [MOD b] :=
            (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
        _ = u + b := by omega
        _ ≡ u [MOD b] := by simp [Nat.ModEq]
    exact Eq.trans h2 (Nat.mod_eq_of_lt (Finset.mem_range.1 hu))

private theorem tail {b : ℕ} [NeZero b] {M δ : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (f : ℕ → ℕ → ℝ) (hf : ∀ c r, f c r ∈ Icc 0 M) (t : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (Measure.pi fun _ : Fin b => uniformOn (univ : Set (Fin b))).real
      {s | δ ≤ ε * (∑ r : Fin b, f ((t + s r) % b) r -
        (∑ c ∈ Finset.range b, ∑ r ∈ Finset.range b, f c r) / b)} ≤
      Real.exp (-(2 * δ ^ 2 / (b * M ^ 2))) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  set μ : Measure (Fin b) := uniformOn (univ : Set (Fin b))
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let g : Fin b → Fin b → ℝ := fun r s => ε * f ((t + s) % b) r
  let X : Fin b → (Fin b → Fin b) → ℝ := fun r s => g r (s r) - ∫ x, g r x ∂μ
  have hind : iIndepFun X (Measure.pi fun _ : Fin b => μ) :=
    iIndepFun_pi (X := fun r (x : Fin b) => g r x - ∫ x, g r x ∂μ)
      fun r => (measurable_of_finite _).aemeasurable
  have hsub : ∀ r ∈ (Finset.univ : Finset (Fin b)),
      HasSubgaussianMGF (X r) ((‖M‖₊ / 2) ^ 2) (Measure.pi fun _ : Fin b => μ) := by
    intro r _
    have h1 : HasSubgaussianMGF (fun x => g r x - ∫ x, g r x ∂μ) ((‖M‖₊ / 2) ^ 2) μ := by
      rcases hε with rfl | rfl
      · have := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g r) (a := 0) (b := M)
          (measurable_of_finite _).aemeasurable (Eventually.of_forall fun x => by
            simpa [g] using hf ((t + x) % b) r)
        simpa using this
      · have := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g r) (a := -M) (b := 0)
          (measurable_of_finite _).aemeasurable (Eventually.of_forall fun x => by
            have := hf ((t + x) % b) r
            simp only [g, mem_Icc] at this ⊢
            constructor <;> linarith [this.1, this.2])
        simpa using this
    have hmp := measurePreserving_eval (fun _ : Fin b => μ) r
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, g r x ∂μ := ⟨_, rfl⟩
    simp only [X]
    rw [← hm] at h1 ⊢
    rw [← hmp.map_eq] at h1
    exact HasSubgaussianMGF.of_map hmp.measurable.aemeasurable h1
  have hmain := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hδ
  have hmean : ∑ r, ∫ x, g r x ∂μ =
      ε * ((∑ c ∈ Finset.range b, ∑ r ∈ Finset.range b, f c r) / b) := by
    have h1 : ∀ r : Fin b, ∫ x, g r x ∂μ = ε * ((∑ c ∈ Finset.range b, f c r) / b) := by
      intro r
      rw [integral_fintype (Integrable.of_finite)]
      have : ∀ x : Fin b, μ.real {x} = (b : ℝ)⁻¹ := fun x => by
        simp [μ, uniformOn_univ, Measure.real]
      simp only [this, g, smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range fun c => f c r,
        ← Finset.sum_range (fun x => f ((t + x) % b) r), ← Finset.sum_range (fun c => f c r)]
      simp_rw [add_comm t]
      rw [sum_shift (NeZero.pos b) t fun c => f c r]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_range (fun r => ∑ c ∈ Finset.range b, f c r), Finset.sum_comm]
  have hset : {s : Fin b → Fin b | δ ≤ ε * (∑ r : Fin b, f ((t + s r) % b) r -
        (∑ c ∈ Finset.range b, ∑ r ∈ Finset.range b, f c r) / b)} =
      {s | δ ≤ ∑ r, X r s} := by
    ext s
    simp only [mem_ofPred_eq, X, Finset.sum_sub_distrib, hmean, g, ← Finset.mul_sum]
    rw [mul_sub]
  rw [hset]
  refine hmain.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    NNReal.coe_ofNat, abs_of_nonneg hM]
  by_cases h : M = 0
  · subst h; simp
  · field_simp

/-- Shifts that balance all diagonals of finitely many arrays. -/
theorem exists_shift {κ : Type*} (F : Finset κ) {b : ℕ} (hb : 0 < b) {M : ℝ} (hM : 0 ≤ M)
    (f : κ → ℕ → ℕ → ℝ) (hf : ∀ k ∈ F, ∀ c r, f k c r ∈ Icc 0 M) (δ : κ → ℝ) (hδ : ∀ k ∈ F, 0 ≤ δ k)
    (hsmall : ∑ k ∈ F, 2 * b * Real.exp (-(2 * δ k ^ 2 / (b * M ^ 2))) < 1) :
    ∃ s : ℕ → ℕ, ∀ k ∈ F, ∀ t < b,
      |∑ r ∈ Finset.range b, f k ((t + s r) % b) r -
        (∑ c ∈ Finset.range b, ∑ r ∈ Finset.range b, f k c r) / b| ≤ δ k := by
  have : NeZero b := ⟨hb.ne'⟩
  set P := Measure.pi fun _ : Fin b => uniformOn (univ : Set (Fin b))
  have hμ : IsProbabilityMeasure (uniformOn (univ : Set (Fin b))) :=
    isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let D : κ → ℕ → (Fin b → Fin b) → ℝ := fun k t s => ∑ r : Fin b, f k ((t + s r) % b) r -
        (∑ c ∈ Finset.range b, ∑ r ∈ Finset.range b, f k c r) / b
  let Bad : Set (Fin b → Fin b) := ⋃ k ∈ F, ⋃ t ∈ Finset.range b,
    ({s | δ k ≤ 1 * D k t s} ∪ {s | δ k ≤ (-1) * D k t s})
  have hBad : P.real Bad < 1 := by
    refine lt_of_le_of_lt ?_ hsmall
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have : ∀ t ∈ Finset.range b, P.real ({s | δ k ≤ 1 * D k t s} ∪ {s | δ k ≤ (-1) * D k t s}) ≤
        2 * Real.exp (-(2 * δ k ^ 2 / (b * M ^ 2))) := fun t _ => by
      refine (measureReal_union_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (tail (hδ k hk) hM _ (hf k hk) t 1 (Or.inl rfl))
        (tail (hδ k hk) hM _ (hf k hk) t (-1) (Or.inr rfl))
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  obtain ⟨s, hs⟩ : ∃ s, s ∉ Bad := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h] at hBad
    simp at hBad
  refine ⟨fun r => if h : r < b then s ⟨r, h⟩ else 0, fun k hk t ht => ?_⟩
  simp only [Bad, mem_iUnion, not_exists, mem_union, not_or, mem_ofPred_eq, not_le] at hs
  obtain ⟨h1, h2⟩ := hs k hk t (Finset.mem_range.2 ht)
  have h3 : ∑ r ∈ Finset.range b, f k ((t + if h : r < b then (s ⟨r, h⟩ : ℕ) else 0) % b) r =
      ∑ r : Fin b, f k ((t + s r) % b) r := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  have h4 : ∀ r, (((if h : r < b then s ⟨r, h⟩ else 0 : Fin b)) : ℕ) =
      if h : r < b then (s ⟨r, h⟩ : ℕ) else 0 := fun r => by split <;> simp
  rw [abs_le]
  simp only [D] at h1 h2
  simp only [h3]
  constructor <;> linarith

end HausdorffMeasuresPlaneLine
