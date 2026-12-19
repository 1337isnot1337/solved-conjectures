import Conjectures.NonpowerWordEntropy

/-! The two incidences at each phase of a cyclically reduced circuit lead to
overlapping projections. A zero total gap must split off every single list,
including either incidence of a one-letter circuit. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

variable {I C : Type*} [Fintype I] [Fintype C]
variable {p : (I → C) → ℝ}


private def agrees (s : Finset I) (y x : I → C) : Prop := ∀ i ∈ s, y i = x i

omit [Fintype I] [Fintype C] in
private theorem same_cell {s : Finset I} {x y : I → C} (h : agrees s x y) (u : I → C) :
    agrees s u x ↔ agrees s u y := by
  unfold agrees
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

private theorem cylinder_cell {s : Finset I} {x y : I → C} (h : agrees s x y) :
    cylinder p x s = cylinder p y s := by
  unfold cylinder
  apply sum_congr rfl
  intro u _
  exact if_congr (same_cell h u) rfl rfl

omit [Fintype I] [Fintype C] in
private theorem pair_cell {s t : Finset I} {x y z : I → C}
    (hy : agrees s y x) (hz : agrees t z x) (u : I → C) :
    agrees s y u ∧ agrees t z u ↔ agrees (s ∪ t) u x := by
  constructor
  · rintro ⟨hu,hv⟩ i hi
    rcases mem_union.mp hi with h|h
    · exact (hu i h).symm.trans (hy i h)
    · exact (hv i h).symm.trans (hz i h)
  · intro hu
    exact ⟨fun i hi => (hy i hi).trans (hu i (mem_union_left _ hi)).symm,
      fun i hi => (hz i hi).trans (hu i (mem_union_right _ hi)).symm⟩

private theorem cell_ratio (h : ∀ x, 0 ≤ p x) (x : I → C) (s : Finset I) :
    cylinder p x s / cylinder p x s ≤ 1 := by
  rcases ((h x).trans (cylinder_ge h x s)).eq_or_lt with he | he
  · simp [← he]
  · exact (div_self he.ne').le

/-- For compatible prescriptions the intersection is one union cell. Even if
that cell is null we can bound its normalized weight, without positivity of p. -/
private theorem pair_bound (h : ∀ x, 0 ≤ p x) (s t : Finset I) (y z : I → C) :
    (∑ u, if agrees s y u ∧ agrees t z u
      then p u / cylinder p u (s ∪ t) / cylinder p u (s ∩ t) else 0) ≤
      if agrees (s ∩ t) z y then 1 / cylinder p y (s ∩ t) else 0 := by
  have hn := (h y).trans (cylinder_ge h y (s ∩ t))
  by_cases hex : ∃ x, agrees s y x ∧ agrees t z x
  · obtain ⟨x,hy,hz⟩ := hex
    have hit : agrees (s ∩ t) z y := fun i hi =>
      (hz i (mem_inter.mp hi).2).trans (hy i (mem_inter.mp hi).1).symm
    rw [ite_eq_left hit]
    refine le_trans ?_ (div_le_div_of_nonneg_right (cell_ratio h x (s ∪ t)) hn)
    apply le_of_eq
    conv_rhs => lhs; lhs; unfold cylinder
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro u _
    simp only [pair_cell hy hz u]
    by_cases hu : agrees (s ∪ t) u x
    · have huy : agrees (s ∩ t) u y := fun i hi =>
        (hu i (mem_union_left _ (mem_inter.mp hi).1)).trans (hy i (mem_inter.mp hi).1).symm
      rw [ite_eq_left hu, cylinder_cell hu, cylinder_cell huy, ite_eq_left (show ∀ i ∈ s ∪ t, u i = x i from hu)]
    · rw [ite_eq_right hu, ite_eq_right (show ¬∀ i ∈ s ∪ t, u i = x i from hu), zero_mul, zero_mul]
  · rw [sum_eq_zero (fun u _ => ite_eq_right (fun hu => hex ⟨u,hu⟩))]
    exact ite_nonneg (div_nonneg zero_le_one hn) le_rfl

private theorem cross_bound (h : ∀ x, 0 ≤ p x) (s : Finset I) (y : I → C) :
    (∑ z, p z * (if agrees s z y then 1 / cylinder p y s else 0)) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (cell_ratio h y s)
  conv_rhs => lhs; unfold cylinder
  simp only [div_eq_mul_inv, one_mul, sum_mul]
  apply sum_congr rfl
  intro z _
  by_cases hz : agrees s z y
  · rw [ite_eq_left hz, ite_eq_left (show ∀ i ∈ s, z i = y i from hz)]
  · rw [ite_eq_right hz, ite_eq_right (show ¬∀ i ∈ s, z i = y i from hz), mul_zero, zero_mul]

private theorem ratio_sum (h : ∀ x, 0 ≤ p x) (s t : Finset I) :
    (∑ x, p x * (cylinder p x s * cylinder p x t /
      (cylinder p x (s ∩ t) * cylinder p x (s ∪ t)))) ≤ ∑ x, p x := by
  let weight := fun (y z u : I → C) => if agrees s y u ∧ agrees t z u
    then p u / cylinder p u (s ∪ t) / cylinder p u (s ∩ t) else 0
  have expand (x : I → C) : p x * (cylinder p x s * cylinder p x t /
      (cylinder p x (s ∩ t) * cylinder p x (s ∪ t))) =
      ∑ y, p y * ∑ z, p z * weight y z x := by
    conv_lhs => rhs; lhs; unfold cylinder
    rw [sum_mul_sum]
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    by_cases hy : ∀ i ∈ s, y i = x i
    · by_cases hz : ∀ i ∈ t, z i = x i
      · unfold weight
        rw [ite_eq_left hy, ite_eq_left hz,
          ite_eq_left (show agrees s y x ∧ agrees t z x from ⟨hy,hz⟩)]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      · simp [weight, agrees, hz]
    · simp [weight, agrees, hy]
  simp only [expand]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← mul_sum, sum_comm]
  refine mul_le_of_le_one_right (h y) (le_trans ?_ (cross_bound h (s ∩ t) y))
  apply sum_le_sum
  intro z _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (pair_bound h s t y z) (h z)

/-- Submodularity on the cylinder representation used by the phase counting proof. -/
theorem projected_submodular (h : ∀ x, 0 ≤ p x) (s t : Finset I) :
    projectedEntropy p (s ∪ t) + projectedEntropy p (s ∩ t) ≤
      projectedEntropy p s + projectedEntropy p t := by
  have local_bound (x : I → C) :
      p x * Real.log (cylinder p x s) + p x * Real.log (cylinder p x t) -
        (p x * Real.log (cylinder p x (s ∪ t)) + p x * Real.log (cylinder p x (s ∩ t))) ≤
      p x * (cylinder p x s * cylinder p x t /
        (cylinder p x (s ∩ t) * cylinder p x (s ∪ t))) - p x := by
    rcases (h x).eq_or_lt with he|hx
    · simp [← he]
    have pos (u : Finset I) := hx.trans_le (cylinder_ge h x u)
    have num := mul_pos (pos s) (pos t)
    have den := mul_pos (pos (s ∩ t)) (pos (s ∪ t))
    have step := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos num den)) hx.le
    rw [Real.log_div num.ne' den.ne', Real.log_mul (pos s).ne' (pos t).ne',
      Real.log_mul (pos (s ∩ t)).ne' (pos (s ∪ t)).ne'] at step
    linarith only [step]
  have hs := sum_le_sum (s := univ) fun x _ => local_bound x
  simp only [sum_sub_distrib, sum_add_distrib] at hs
  unfold projectedEntropy
  linarith only [hs, ratio_sum h s t]

theorem projected_nonnegative (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x) (s : Finset I) :
    0 ≤ projectedEntropy p s := by
  unfold projectedEntropy
  refine neg_nonneg.mpr (sum_nonpos ?_)
  intro x _
  have upper : cylinder p x s ≤ 1 := by
    rw [← hp]
    unfold cylinder totalMass
    apply sum_le_sum
    intro y _
    split
    · exact le_rfl
    · exact h y
  exact mul_nonpos_of_nonneg_of_nonpos (h x)
    (Real.log_nonpos ((h x).trans (cylinder_ge h x s)) upper)

end
end FerayNonpower.Joint
