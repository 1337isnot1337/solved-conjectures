import Conjectures.GrinshpanAdjoint

/-!
# A bound for the real part of the centered coefficients

The test function is exp(t) times the budget. Its derivative is
nonnegative almost everywhere. At the terminal time all Jacobi
weights cancel except the coefficient being tested.
-/

namespace Grinshpan.Flow.Milin
open Finset Jacobi Generating Filter Real MeasureTheory
open scoped Topology
noncomputable section

private structure Test (g : ℝ → ℝ) : Prop where
  ac : ∀ x ≤ 0, AbsolutelyContinuousOnInterval g x 0
  bound : ∃ B, ∀ x ≤ 0, ‖g x‖ ≤ B

namespace Test

variable {g h : ℝ → ℝ} {v : ℝ → ℂ}

private theorem const (c : ℝ) : Test (fun _ => c) :=
  ⟨fun _ _ => (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval,
    ‖c‖,fun _ _ => le_rfl⟩

private theorem add (hg : Test g) (hh : Test h) : Test (fun t => g t + h t) := by
  obtain ⟨B,hB⟩ := hg.bound
  obtain ⟨D,hD⟩ := hh.bound
  exact ⟨fun x hx => (hg.ac x hx).add (hh.ac x hx),B+D,
    fun t ht => (norm_add_le _ _).trans (add_le_add (hB t ht) (hD t ht))⟩

private theorem sub (hg : Test g) (hh : Test h) : Test (fun t => g t - h t) := by
  obtain ⟨B,hB⟩ := hg.bound
  obtain ⟨D,hD⟩ := hh.bound
  exact ⟨fun x hx => (hg.ac x hx).sub (hh.ac x hx),B+D,
    fun t ht => (norm_sub_le _ _).trans (add_le_add (hB t ht) (hD t ht))⟩

private theorem mul (hg : Test g) (hh : Test h) : Test (fun t => g t * h t) := by
  obtain ⟨B,hB⟩ := hg.bound
  obtain ⟨D,hD⟩ := hh.bound
  refine ⟨fun x hx => (hg.ac x hx).mul (hh.ac x hx),B*D,fun t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB t ht) (hD t ht) (norm_nonneg _) ((norm_nonneg _).trans (hB t ht))

private theorem sum (n : ℕ) (a : ℕ → ℝ → ℝ) (ha : ∀ i, Test (a i)) :
    Test (fun t => ∑ i ∈ range n, a i t) := by
  induction n with
  | zero => simpa using const 0
  | succ n ih => simpa only [sum_range_succ] using ih.add (ha n)

private theorem re (hv : BoundedAC v) : Test (fun t => (v t).re) := by
  obtain ⟨B,hB⟩ := hv.bound
  exact ⟨fun x hx => Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hv.ac x hx),B,fun t ht => (Complex.abs_re_le_norm _).trans (hB t ht)⟩

private theorem loss (hv : BoundedAC v) : Test (fun t => deficit (v t)) := by
  obtain ⟨B,hB⟩ := hv.bound
  refine ⟨fun _ hx => hv.deficit_ac hx,1+B^2,fun t ht => ?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,Real.norm_of_nonneg (sq_nonneg _)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2)

private theorem weight (n j : ℕ) : Test (K n j) :=
  ⟨fun x _ => ((smooth n j).contDiffOn (s := Set.uIcc x 0)).absolutelyContinuousOnInterval,
    1,fun _ ht => K_bound _ _ ht⟩

end Test

variable {U : ℝ → ℕ → ℂ} {z : ℕ → ℂ} {s t : ℝ}

private theorem tested (hb : ∀ j, BoundedAC (fun t => U t j)) (n : ℕ) (s : ℝ) :
    Test (fun t => budget n s t (U t)) := by
  have hp (i : ℕ) : Test (fun t => spent (U t) i) :=
    Test.sum (i+1) (fun j t => (2*(j:ℝ)+1)*(deficit (U t j)-1))
      fun j => (Test.const _).mul ((Test.loss (hb j)).sub (Test.const _))
  have hw : Test (fun t => pairing n t (U t)) :=
    (Test.sum n (fun j t => (K n j t + K n (j+1) t)*(U t j).re)
      fun j => ((Test.weight n j).add (Test.weight n (j+1))).mul
        (Test.re (hb j))).add ((Test.weight _ _).mul (Test.re (hb _)))
  simp only [budget,div_eq_mul_inv]
  exact (((Test.const _).mul (Test.re (hb 0))).add
    ((Test.sum n (fun i t => spent (U t) i) hp).mul (Test.const _))).sub
      ((Test.const _).mul hw)

private theorem budget_derivative (hz : ∀ j, HasDerivAt (fun x => U x j) (z j) t)
    (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x => budget n s x (U x)) (budgetRate n s t (U t) z) t := by
  have hr (j : ℕ) : HasDerivAt (fun x => (U x j).re) (z j).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (hz j)
  have hp (i : ℕ) : HasDerivAt (fun x => spent (U x) i) (spentRate (U t) z i) t := by
    unfold spent spentRate
    apply HasDerivAt.fun_sum
    intro j _
    have hv : HasDerivAt (fun x => U x j) ((1:ℝ) • z j) t := by rw [one_smul]; exact hz j
    exact ((deficit_deriv hv).sub_const _).const_mul _
  have hw : HasDerivAt (fun x => pairing n x (U x)) (pairingRate n t (U t) z) t := by
    unfold pairing pairingRate
    apply HasDerivAt.add _ ((Jacobi.has _ _ _).mul (hr n))
    apply HasDerivAt.fun_sum
    exact fun j _ => ((Jacobi.has _ _ _).add (Jacobi.has _ _ _)).mul (hr j)
  have hs : HasDerivAt (fun x => ∑ i ∈ range n, spent (U x) i)
      (∑ i ∈ range n, spentRate (U t) z i) t := HasDerivAt.fun_sum (fun i _ => hp i)
  exact (((hr 0).const_mul _).add (hs.div_const _)).sub (hw.const_mul _)

theorem centered_estimate (hb : ∀ j, BoundedAC (fun t => U t j))
    (he : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ z l, Centered (U t) z l ∧
      ∀ j, HasDerivAt (fun x => U x j) (z j) t) (n : ℕ) :
    |(U 0 n).re| ≤ (2*(n:ℝ)+1)*(U 0 0).re := by
  apply endpoint_bound
  intro s hs
  have h := tested hb n s
  suffices hh : 0 ≤ exp 0 * budget n s 0 (U 0) by simpa using hh
  apply nonnegative (F := fun t => exp t * budget n s t (U t))
  · intro x hx
    exact ((Real.contDiff_exp (n := 1)).contDiffOn (s := Set.uIcc x 0)).absolutelyContinuousOnInterval.mul
      (h.ac x hx)
  · apply tendsto_exp_atBot.zero_mul_isBoundedUnder_le
    obtain ⟨B,hB⟩ := h.bound
    exact ⟨B,eventually_map.mpr ((eventually_le_atBot (0:ℝ)).mono fun x hx => hB x hx)⟩
  · filter_upwards [he] with t ht ht0
    obtain ⟨z,l,hl,hz⟩ := ht ht0
    rw [show deriv (fun x => exp x * budget n s x (U x)) t = _ from
      ((Real.hasDerivAt_exp t).mul (budget_derivative hz n s)).deriv,← mul_add]
    exact mul_nonneg (Real.exp_pos _).le (hl.increase hs ht0 n)

end
end Grinshpan.Flow.Milin
