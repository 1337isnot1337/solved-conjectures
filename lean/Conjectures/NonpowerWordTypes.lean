import Conjectures.NonpowerWordErrors

/-! Projected types, including zero frequencies. Link the number of orders
of the rows to exactly the projected entropies used in the stability theorem. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {V A I C : Type*} [Fintype V] [Fintype A] [Fintype I] [Fintype C]

omit [Fintype A] in
theorem multiplicity_pos (t : V → A) (v : V) : 0 < multiplicity t (t v) :=
  Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩

theorem entropy_average [Nonempty V] (t : V → A) :
    typeEntropy t = -∑ v, Real.log ((multiplicity t (t v) : ℝ) / Fintype.card V) := by
  have hlog (v : V) : Real.log ((multiplicity t (t v) : ℝ) / Fintype.card V) =
      Real.log (multiplicity t (t v)) - Real.log (Fintype.card V) :=
    Real.log_div (by exact_mod_cast (multiplicity_pos t v).ne') (by positivity)
  simp only [hlog, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, neg_sub, typeEntropy]
  congr 1
  rw [← Fintype.sum_fiberwise t (fun v => Real.log (multiplicity t (t v)))]
  apply sum_congr rfl
  intro a _
  have h (x : {v // t v = a}) : t x = a := x.property
  simp only [h, sum_const, card_univ, nsmul_eq_mul, multiplicity]

theorem empirical_average [Nonempty V] (a : V → I → C) (f : (I → C) → ℝ) :
    (Fintype.card V : ℝ) * (∑ x, empirical a x * f x) = ∑ v, f (a v) := by
  rw [mul_sum]
  simp only [empirical, ← mul_assoc, mul_div_cancel₀ _ (show (Fintype.card V : ℝ) ≠ 0 by positivity),
    sum_mul, ite_mul, zero_mul, one_mul]
  rw [sum_comm]
  simp

/-- Keep the pattern in s, padding the other coordinates by a fixed row. -/
def project (d : I → C) (s : Finset I) (x : I → C) : I → C :=
  fun i => if i ∈ s then x i else d i

omit [Fintype I] [Fintype C] in
theorem project_eq (d : I → C) (s : Finset I) (x y : I → C) :
    project d s x = project d s y ↔ ∀ i ∈ s, x i = y i := by
  constructor
  · intro h i hi
    simpa only [project, ite_eq_left hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ s
    · simpa only [project, ite_eq_left hi] using h i hi
    · simp only [project, ite_eq_right hi]

theorem cylinder_frequency (a : V → I → C) (d : I → C) (s : Finset I) (v : V) :
    cylinder (empirical a) (a v) s =
      (multiplicity (project d s ∘ a) ((project d s ∘ a) v) : ℝ) / Fintype.card V := by
  rw [empirical_cylinder, multiplicity, Fintype.card_subtype]
  simp [project_eq]

theorem entropy_project [Nonempty V] (a : V → I → C) (d : I → C) (s : Finset I) :
    typeEntropy (project d s ∘ a) =
      (Fintype.card V : ℝ) * projectedEntropy (empirical a) s := by
  rw [entropy_average, projectedEntropy, mul_neg, empirical_average]
  simp only [cylinder_frequency a d]

theorem entropy_full [Nonempty V] (a : V → I → C) :
    typeEntropy a = (Fintype.card V : ℝ) * projectedEntropy (empirical a) univ := by
  let d := a (Classical.arbitrary V)
  have e : project d univ ∘ a = a := by
    ext v i
    simp [project]
  simpa only [e] using entropy_project a d univ

theorem mass_at_sample [Nonempty V] (a : V → I → C) (v : V) :
    0 < empirical a (a v) := by
  rw [← cylinder_univ (empirical a) (a v), cylinder_frequency a (a v)]
  exact div_pos (Nat.cast_pos.mpr (multiplicity_pos _ v)) (by positivity)

theorem array_weight [Nonempty V] (a : V → I → C) :
    ∏ v, empirical a (a v) =
      Real.exp (-(Fintype.card V : ℝ) * projectedEntropy (empirical a) univ) := by
  rw [← Real.log_injOn_pos.eq_iff (prod_pos fun v _ => mass_at_sample a v)
    (Real.exp_pos _), Real.log_prod (fun v _ => (mass_at_sample a v).ne'), Real.log_exp]
  simp only [projectedEntropy, cylinder_univ, neg_mul_neg]
  exact (empirical_average a (fun x => Real.log (empirical a x))).symm

theorem all_weights [Nonempty V] (a : V → I → C) :
    ∑ b : V → I → C, ∏ v, empirical a (b v) = 1 := by
  have h := empirical_total a
  unfold totalMass at h
  rw [← Fintype.prod_sum (fun _ : V => empirical a)]
  simp only [h, prod_const_one]

theorem type_class_card [Nonempty V] (a : V → I → C) :
    (Fintype.card {b : V → I → C // empirical b = empirical a} : ℝ) ≤
      Real.exp ((Fintype.card V : ℝ) * projectedEntropy (empirical a) univ) := by
  let S := univ.filter (fun b : V → I → C => empirical b = empirical a)
  have bound : (∑ b ∈ S, ∏ v, empirical a (b v)) ≤ 1 := by
    rw [← all_weights a]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => prod_nonneg fun _ _ => empirical_nonneg _ _
  have eq (b) (hb : b ∈ S) : ∏ v, empirical a (b v) =
      Real.exp (-(Fintype.card V : ℝ) * projectedEntropy (empirical a) univ) := by
    rw [← (mem_filter.mp hb).2, array_weight]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), one_mul] at bound
  rw [Fintype.card_subtype]
  exact bound

omit [Fintype A] in
theorem multiplicity_le (f : V → A) (x : A) : multiplicity f x ≤ Fintype.card V :=
  Fintype.card_subtype_le _
/-- A finite code for the type. It has at most (N+1)^m possibilities for m rows. -/
def histogram (a : V → I → C) (x : I → C) : Fin (Fintype.card V + 1) :=
  ⟨multiplicity a x, Nat.lt_succ_of_le (multiplicity_le a x)⟩

omit [Fintype C] in
theorem histogram_frequency (a : V → I → C) (x : I → C) :
    empirical a x = ((histogram a x).val : ℝ) / Fintype.card V := by
  simp [empirical, histogram, multiplicity, Fintype.card_subtype]

omit [Fintype C] in
theorem empirical_of_histogram {a b : V → I → C} (he : histogram a = histogram b) :
    empirical a = empirical b := by
  funext x
  rw [histogram_frequency, histogram_frequency, he]

end
end FerayNonpower
