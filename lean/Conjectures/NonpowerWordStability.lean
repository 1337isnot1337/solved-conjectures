import Conjectures.NonpowerWordEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-! The compactness step in the phase lemma. For a fixed word and finite alphabet,
uniformly small projection errors and shifted entropy deficit imply small total
variation distance to the product with the phase-zero marginal. -/

namespace FerayNonpower

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {I C : Type*} [Fintype I] [Fintype C]

theorem continuous_totalMass : Continuous (totalMass (I := I) (C := C)) :=
  continuous_finsetSum _ fun x _ => continuous_apply x

theorem continuous_cylinder (x : I → C) (s : Finset I) :
    Continuous (fun p => cylinder p x s) := by
  unfold cylinder
  apply continuous_finsetSum
  intro y _
  by_cases h : ∀ i ∈ s, y i = x i
  · simp only [ite_eq_left h]
    exact continuous_apply y
  · simp only [ite_eq_right h]
    exact continuous_const

variable [Nonempty C]

theorem continuous_projectedEntropy (s : Finset I) :
    Continuous (fun p : (I → C) → ℝ => projectedEntropy p s) := by
  let a := fun _ : I => Classical.arbitrary C
  simp_rw [fun p => projectedEntropy_eq p s a]
  apply Continuous.neg
  apply continuous_finsetSum
  intro y _
  by_cases h : Represents a y s
  · simp only [ite_eq_left h]
    exact Real.continuous_mul_log.comp (continuous_cylinder y s)
  · simp only [ite_eq_right h]
    exact continuous_const

theorem continuous_deficit (w : I → Bool) :
    Continuous (fun p : (I → C) → ℝ => deficit p w) :=
  ((continuous_projectedEntropy _).add (continuous_projectedEntropy _)).sub
    (continuous_projectedEntropy _)

/-- Per-event bound for the discrepancies in the two projected laws. -/
def NearMatches (p : (I → C) → ℝ) (w : I → Bool) (step : Equiv.Perm I) (δ : ℝ) : Prop :=
  ∀ x (s : Finset I) b,
    |cylinder p x (s.filter (fun i => w i = b)) -
      cylinder p (x ∘ step.symm) ((s.filter (fun i => w i = b)).map step.toEmbedding)| ≤ δ

omit [Nonempty C] in
theorem matches_limit {w : I → Bool} {step : Equiv.Perm I}
    {u : ℕ → (I → C) → ℝ} {p : (I → C) → ℝ} {r : ℕ → ℝ}
    (hp : Tendsto u atTop (𝓝 p)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ k, NearMatches (u k) w step (r k)) :
    Matches p w step := by
  intro x s b
  have ht := ((continuous_cylinder x (s.filter (fun i => w i = b))).sub
    (continuous_cylinder (x ∘ step.symm)
      ((s.filter (fun i => w i = b)).map step.toEmbedding))).abs
  have he := le_of_tendsto_of_tendsto' ((ht.tendsto p).comp hp) hr (fun k => h k x s b)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

omit [Nonempty C] in
theorem mass_box {p : (I → C) → ℝ} (ht : totalMass p = 1) (h : ∀ x, 0 ≤ p x) :
    p ∈ Set.Icc 0 1 := by
  refine ⟨fun x => h x, fun x => ?_⟩
  exact (cylinder_ge h x ∅).trans_eq (cylinder_empty ht x)

/-- Total variation from the law of independent samples from phase j. -/
def phaseDistance (p : (I → C) → ℝ) (j : I) : ℝ :=
  (∑ x, |p x - ∏ i, cylinder p (fun _ => x i) {j}|) / 2

omit [Nonempty C] in
theorem continuous_phaseDistance (j : I) :
    Continuous (fun p : (I → C) → ℝ => phaseDistance p j) := by
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact ((continuous_apply x).sub (continuous_finsetProd _ fun i _ =>
    continuous_cylinder (fun _ => x i) {j})).abs

/-- Uniform deterministic stability, with no assumption that the phase errors
or the entropy deficit are exactly zero. The same δ works for all row laws. -/
theorem phase_stability {n : ℕ} [NeZero n] {w : Fin n → Bool} (hw : NonPower w)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : (Fin n → C) → ℝ,
      totalMass p = 1 → (∀ x, 0 ≤ p x) →
      deficit p (w ∘ (finRotate n).symm) ≤ δ →
      NearMatches p w (finRotate n) δ → phaseDistance p 0 < ε := by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (k : ℕ) : 0 < r k := one_div_pos.mpr (by positivity)
  by_contra! hb
  choose u ht hn hd hm hb' using fun k => hb (r k) (pos k)
  obtain ⟨p,hp,φ,hφ,hu⟩ := isCompact_Icc.tendsto_subseq (fun k => mass_box (ht k) (hn k))
  have hr' := hr.comp hφ.tendsto_atTop
  have hm' := matches_limit hu hr' (fun k => hm (φ k))
  have ht' : totalMass p = 1 := by
    apply tendsto_nhds_unique ((continuous_totalMass.tendsto p).comp hu)
    simpa only [Function.comp_def, ht] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
  have hn' : ∀ x, 0 ≤ p x := fun x => hp.1 x
  have hd' : deficit p (w ∘ (finRotate n).symm) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto'
      (((continuous_deficit _).tendsto p).comp hu) hr' (fun k => hd (φ k)))
        (deficit_nonneg ht' hn' _)
  have hfar : ε ≤ phaseDistance p 0 :=
    ge_of_tendsto' (((continuous_phaseDistance 0).tendsto p).comp hu) (fun k => hb' (φ k))
  have hzero : phaseDistance p 0 = 0 := by
    unfold phaseDistance
    rw [sum_eq_zero, zero_div]
    intro x _
    rw [nonpower_product_of_entropy hw ht' hn' hd' hm' x, sub_self, abs_zero]
  exact he.not_ge (hfar.trans_eq hzero)

end
end FerayNonpower
