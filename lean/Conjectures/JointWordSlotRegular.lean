import Conjectures.JointWordSlotKernel

/-! Bounded measurable observables on the marked arrays are admissible
for one step. Bounds are needed only at nonnegative mass-one inputs. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P G : Type} [Fintype G] [AddCommGroup G] [MeasurableSpace G]
    (e : Option P ≃ P) {F : SlotTest P G} {M : ℝ}

def RegularSlot (F : SlotTest P G) (M : ℝ) :=
  Measurable F ∧ 0 ≤ M ∧ ∀ z, GoodMass z.1 → |F z| ≤ M

omit [Fintype G] in
theorem measurable_play (p : P × P) (z : SlotState P G) (a : G) :
    Measurable (fun u => play e p z u a) := by
  by_cases hh : p.1 = p.2
  · simp only [play,ite_eq_left hh]
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) measurable_const
    simp only [Function.comp_apply]
    cases e.symm i with
    | none => exact measurable_id.mul measurable_const
    | some t =>
      by_cases ht : t = p.1
      · simp only [branch,spike,ite_eq_left ht]
        exact measurable_const.sub (measurable_id.mul measurable_const)
      simp only [branch,spike,ite_eq_right ht]
      exact measurable_const
  simp only [play,ite_eq_right hh]
  exact measurable_const

theorem RegularSlot.after (h : RegularSlot F M) (p : P × P) (z : SlotState P G)
    (hz : GoodMass z.1) :
    Integrable (afterPlay e p F z) unitUniform ∧
    |∫ u, afterPlay e p F z u ∂unitUniform| ≤ M := by
  have hm : Measurable (afterPlay e p F z) := by
    unfold afterPlay uniformMean
    exact (Finset.measurable_fun_sum _ fun a _ => h.1.comp (measurable_play e p z a)).div_const _
  have hb : ∀ᵐ u ∂unitUniform, ‖afterPlay e p F z u‖ ≤ M := by
    filter_upwards [unit_interval] with u hu
    rw [Real.norm_eq_abs]
    exact mean_bound fun a => h.2.2 _ (good_play e p z hz (Set.Ico_subset_Icc_self hu) a)
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable _ hb,?_⟩
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

theorem RegularSlot.admissible (h : RegularSlot F M) : AdmissibleTest e F := by
  intro z hz
  have hs := (prob_pairs hz).summable.mul_right M
  refine ⟨fun p => (h.after e p z hz).1,?_⟩
  apply Summable.of_norm_bounded hs
  intro p
  have hp := mul_nonneg (hz.1 p.1) (hz.1 p.2)
  rw [Real.norm_eq_abs,slotTerm,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h.after e p z hz).2 hp

theorem RegularSlot.kernel_bound (h : RegularSlot F M) (z : SlotState P G) (hz : GoodMass z.1) :
    |slotKernel e F z| ≤ M := by
  have hs := (h.admissible e z hz).2
  have hu := (prob_pairs hz).mul_right M
  rw [one_mul] at hu
  unfold slotKernel
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hasSum_le ?_ hs.norm.hasSum hu)
  intro p
  have hp := mul_nonneg (hz.1 p.1) (hz.1 p.2)
  rw [Real.norm_eq_abs,slotTerm,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h.after e p z hz).2 hp

variable [MeasurableAdd₂ G] [MeasurableSub₂ G]

omit [Fintype G] in
theorem play_pair (p : P × P) (a : G) :
    Measurable (fun t : SlotState P G × ℝ => play e p t.1 t.2 a) := by
  let Y := SlotState P G × ℝ
  have hx (i : P) : Measurable fun z : Y => z.1.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hr (i : P) : Measurable fun z : Y => z.1.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  by_cases hh : p.1 = p.2
  · simp only [play,ite_eq_left hh]
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
      (measurable_pi_iff.mpr fun i => ?_)
    · simp only [Function.comp_apply]
      cases e.symm i with
      | none => exact measurable_snd.mul (hx _)
      | some t =>
        by_cases ht : t = p.1
        · simp only [branch,spike,ite_eq_left ht]
          exact (hx t).sub (measurable_snd.mul (hx _))
        simp only [branch,spike,ite_eq_right ht,sub_zero]
        exact hx t
    simp only [Function.comp_apply]
    cases e.symm i with
    | none => exact measurable_const
    | some t => exact (hr t).sub measurable_const
  simp only [play,ite_eq_right hh]
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
    (measurable_pi_iff.mpr fun i => ?_)
  · by_cases hi : i = p.1
    · simp only [pool,ite_eq_left hi]
      exact (hx _).add (hx _)
    by_cases hj : i = p.2
    · simp only [pool,ite_eq_right hi,ite_eq_left hj]
      exact measurable_const
    simp only [pool,ite_eq_right hi,ite_eq_right hj]
    exact hx i
  · by_cases hi : i = p.1
    · simp only [pool,ite_eq_left hi]
      exact (hr _).add (hr _)
    by_cases hj : i = p.2
    · simp only [pool,ite_eq_right hi,ite_eq_left hj]
      exact measurable_const
    simp only [pool,ite_eq_right hi,ite_eq_right hj]
    exact hr i

theorem RegularSlot.kernel [Countable P] (h : RegularSlot F M) :
    RegularSlot (slotKernel e F) M := by
  refine ⟨?_,h.2.1,h.kernel_bound e⟩
  apply Measurable.tsum
  intro p
  have hx (i : P) : Measurable fun z : SlotState P G => z.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hu : Measurable fun t : SlotState P G × ℝ => afterPlay e p F t.1 t.2 := by
    unfold afterPlay uniformMean
    exact (Finset.measurable_fun_sum _ fun a _ => h.1.comp (play_pair e p a)).div_const _
  exact ((hx _).mul (hx _)).mul hu.stronglyMeasurable.integral_prod_right'.measurable

end
end FerayNonpower.Joint
