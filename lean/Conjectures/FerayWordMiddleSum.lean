import Conjectures.FerayWordSupportWeight

/-! Sum the dimension weights by support size. This supplies the
restricted dimension hypothesis in Féray's four conclusions. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


theorem eventually_support_small :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ middleModes n,
      2 * supportSize i ≤ n ∧ (128 * supportSize i ^ 5)^2 ≤ n := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_middle_polynomial 2 (by norm_num) 1,
    eventually_middle_polynomial 16384 (by norm_num) 10] with n hn h₁ h₂
  intro i hi
  have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h : (supportSize i : ℝ) ≤ (supportSize i : ℝ) + 8 * Real.logb 2 n + 1 := by linarith
  constructor
  · have he := h₁ i hi
    rw [pow_one] at he
    exact_mod_cast (show 2 * (supportSize i : ℝ) ≤ n by linarith)
  · have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 10)
      (by norm_num : (0 : ℝ) ≤ 16384)).trans (h₂ i hi)
    rw [show (128 * supportSize i ^ 5)^2 = 16384 * supportSize i ^ 10 by ring]
    exact_mod_cast he

private theorem support_slice (hn : 6 ≤ n) (hn' : 2 ≤ n) (hsmall : ∀ i ∈ middleModes n,
    2 * supportSize i ≤ n ∧ (128 * supportSize i ^ 5)^2 ≤ n) (r : ℕ) (hr : r ≤ n) :
    (∑ i ∈ (middleModes n).filter (fun i => supportSize i = r),
      (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ)) ≤
      (62208 / (n : ℝ)^2) * (1/2 : ℝ)^r := by
  let s := (middleModes n).filter (fun i => supportSize i = r)
  by_cases hz : r = 0
  · have he : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
      have h := middle_supportSize_ge hn' hm
      omega
    change (∑ i ∈ s, _) ≤ _
    rw [he, Finset.sum_empty]
    positivity
  have hc : (s.card : ℝ) ≤ 2 * (r : ℝ)^r := by
    have hs : s ⊆ Finset.univ.filter (fun i => supportSize i = r) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    exact_mod_cast (Finset.card_le_card hs).trans (support_count_bound n r hr)
  let D := (2:ℝ)^r * (r:ℝ)^r * (n:ℝ)^2
  have hp : 0 < D := by unfold D; positivity
  calc
    _ ≤ ∑ _ ∈ s, 31104 / D := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := hsmall i hm
      have hd := support_power_bound i h₁
      have h₃ := middle_supportSize_ge hn' hm
      rw [he] at h₂ hd h₃
      have hdim := (noPairVectors_iff (n := n) (by omega) i).mp (Finset.mem_filter.mp hm).2.1
      rw [le_div_iff₀ hp, mul_comm]
      exact support_weight_bound hn' h₃ h₂ hd (by have h := hdim.1; omega)
    _ = (s.card : ℝ) * (31104 / D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (r:ℝ)^r * (31104 / D) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      unfold D
      rw [div_pow, one_pow]
      field_simp
      ring


theorem middle_dimension_estimate : MiddleDimensionEstimate 124416 := by
  filter_upwards [eventually_support_small, eventually_ge_atTop 6] with n h hn
  unfold middleWeight
  have hmem (i : IrredChar (S n)) (_ : i ∈ middleModes n) :
      supportSize i ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (supportSize_le i))
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  apply (Finset.sum_le_sum (fun r hr =>
    support_slice hn (by omega) h r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))).trans
  rw [← Finset.mul_sum]
  have hg : (∑ r ∈ Finset.range (n+1), (1/2:ℝ)^r) ≤ 2 := by
    have e := geom_sum_mul (1/2:ℝ) (n+1)
    linarith [show 0 ≤ (1/2:ℝ)^(n+1) by positivity]
  exact (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 62208/(n:ℝ)^2)).trans_eq
    (by ring)


end
end FerayConjugatePowerWord.Mixture
