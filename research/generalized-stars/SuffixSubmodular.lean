import SuffixFibers

/-!
# Submodularity of entropy on a uniform finite relation

To bound the mean logarithm of a ratio of cell counts, first sum the
ratio itself. For tuples agreeing on the intersection, the simultaneous
constraints on the two coordinate sets describe at most one union cell.
-/

namespace Stars
open Finset

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

private noncomputable def weight (R : Finset (V → A)) (S T : Finset V)
    (r s t : V → A) : ℝ :=
  if Agree S r s ∧ Agree T r t then 1 / (mass R (S ∪ T) r * mass R (S ∩ T) r) else 0

/-- For fixed s and t the joint cell is either empty or a full fiber
over the union. The union mass thus cancels in the latter case. -/
private theorem pair_weight (R : Finset (V → A)) (S T : Finset V)
    (s : V → A) (hs : s ∈ R) (t : V → A) :
    (∑ r ∈ R, weight R S T r s t) ≤
      if Agree (S ∩ T) s t then 1 / mass R (S ∩ T) s else 0 := by
  let F := R.filter fun r => Agree S r s ∧ Agree T r t
  unfold weight
  rw [← sum_filter]
  by_cases h : F.Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨xr, xs, xt⟩ := mem_filter.mp hx
    have st : Agree (S ∩ T) s t := by
      intro i hi
      obtain ⟨is, it⟩ := mem_inter.mp hi
      exact (xs i is).symm.trans (xt i it)
    have cell : F = fiber R (S ∪ T) x := by
      ext r
      rw [mem_fiber, mem_filter]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨rs, rt⟩ i hi
        rcases mem_union.mp hi with is | it
        · exact (xs i is).trans (rs i is).symm
        · exact (xt i it).trans (rt i it).symm
      · intro xr'
        exact ⟨fun i hi => (xr' i (mem_union_left _ hi)).symm.trans (xs i hi),
          fun i hi => (xr' i (mem_union_right _ hi)).symm.trans (xt i hi)⟩
    have same (r) (hr : r ∈ F) :
        1 / (mass R (S ∪ T) r * mass R (S ∩ T) r) =
          1 / (mass R (S ∪ T) x * mass R (S ∩ T) s) := by
      have xr' := (mem_fiber.mp (cell ▸ hr : r ∈ fiber R (S ∪ T) x)).2
      have rs : Agree (S ∩ T) r s :=
        fun i hi => (mem_filter.mp hr).2.1 i (mem_inter.mp hi).1
      rw [mass_eq R xr', mass_eq R rs]
    rw [sum_congr rfl same, cell, sum_const, nsmul_eq_mul, ← mul_div_assoc, ite_eq_left st]
    exact le_of_eq (mul_div_mul_left _ _ (mass_pos R (S ∪ T) xr).ne')
  · have empty : F = ∅ := not_nonempty_iff_eq_empty.mp h
    dsimp only [F] at empty
    rw [empty, sum_empty]
    split
    · exact div_nonneg zero_le_one (mass_pos R _ hs).le
    exact le_rfl

/-- The sum of the ratios is at most the size of the relation. -/
private theorem ratio_sum (R : Finset (V → A)) (S T : Finset V) :
    (∑ r ∈ R, mass R S r * mass R T r / (mass R (S ∪ T) r * mass R (S ∩ T) r)) ≤
      (R.card : ℝ) := by
  have expand (r : V → A) :
      mass R S r * mass R T r / (mass R (S ∪ T) r * mass R (S ∩ T) r) =
        ∑ s ∈ R, ∑ t ∈ R, weight R S T r s t := by
    simp only [weight, ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter,
      sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rfl
  have row (s : V → A) (hs : s ∈ R) :
      (∑ t ∈ R, ∑ r ∈ R, weight R S T r s t) ≤ 1 := by
    refine (sum_le_sum (fun t _ => pair_weight R S T s hs t)).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel₀ 1 (mass_pos R (S ∩ T) hs).ne')
  rw [sum_congr rfl (fun r _ => expand r), sum_comm,
    sum_congr rfl (fun s _ => sum_comm (f := fun r t => weight R S T r s t))]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum row

/-- The uniform distribution on a nonempty relation has submodular
coordinate entropy. We use the natural logarithm. -/
theorem entropy_submod (R : Finset (V → A)) (ne : R.Nonempty) (S T : Finset V) :
    entropy R (S ∪ T) + entropy R (S ∩ T) ≤ entropy R S + entropy R T := by
  have entry (r) (hr : r ∈ R) :
      Real.log (mass R S r) + Real.log (mass R T r) -
          (Real.log (mass R (S ∪ T) r) + Real.log (mass R (S ∩ T) r)) ≤
        mass R S r * mass R T r / (mass R (S ∪ T) r * mass R (S ∩ T) r) - 1 := by
    have pos (I) := mass_pos R I hr
    have top := mul_pos (pos S) (pos T)
    have bot := mul_pos (pos (S ∪ T)) (pos (S ∩ T))
    rw [← Real.log_mul (pos S).ne' (pos T).ne',
      ← Real.log_mul (pos _).ne' (pos _).ne', ← Real.log_div top.ne' bot.ne']
    exact Real.log_le_sub_one_of_pos (div_pos top bot)
  have total := sum_le_sum entry
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at total
  have pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have bound := total.trans (sub_nonpos.mpr (ratio_sum R S T))
  rw [sub_nonpos] at bound
  have avg := (div_le_div_iff_of_pos_right pos).mpr bound
  rw [add_div, add_div] at avg
  unfold entropy
  linarith

end Stars
