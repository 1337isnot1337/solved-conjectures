import Conjectures.CompoundTraceJSVEstimator
import Conjectures.CompoundTraceJSVTransfer

/-! Bounds and equilibrium expectations for the perfect and punctured
matching indicators, and for the ratio of consecutive perfect weights. -/

namespace CompoundTrace.RandomTape.JSV
open Finset
noncomputable section

variable {n h t : ℕ} {M M' : Input n} {H : Holes n}

theorem full_step (M : Input n) (ht : t < rounds n h) (σ : Matching n) :
    full (atTime M h t) σ ≤ full (atTime M h (t+1)) σ ∧
      full (atTime M h (t+1)) σ ≤ 2 * full (atTime M h t) σ := by
  simp only [← cast_fullNat]
  exact_mod_cast matching_step M ht σ univ

theorem total_step (M : Input n) (ht : t < rounds n h) :
    total (atTime M h t) ≤ total (atTime M h (t+1)) ∧
      total (atTime M h (t+1)) ≤ 2 * total (atTime M h t) := by
  unfold total
  rw [mul_sum]
  exact ⟨sum_le_sum fun σ _ => (full_step M ht σ).1,
    sum_le_sum fun σ _ => (full_step M ht σ).2⟩

theorem cut_step (M : Input n) (ht : t < rounds n h) (x : Fin n) (σ : Matching n) :
    cut (atTime M h t) x σ ≤ cut (atTime M h (t+1)) x σ ∧
      cut (atTime M h (t+1)) x σ ≤ 2 * cut (atTime M h t) x σ := by
  have e (W : Input n) : cut W x σ = ((∏ j ∈ univ.erase x, W (σ j) j : ℕ) : ℝ) := by
    rw [cut,← prod_erase_mul _ _ (mem_univ x),ite_eq_left rfl,mul_one,Nat.cast_prod]
    exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [e,e]
  exact_mod_cast matching_step M ht σ (univ.erase x)

theorem minor_step (M : Input n) (ht : t < rounds n h) (x v : Fin n) :
    minor (atTime M h t) x v ≤ minor (atTime M h (t+1)) x v ∧
      minor (atTime M h (t+1)) x v ≤ 2 * minor (atTime M h t) x v := by
  have e (σ : Matching n) :
      openWeight (atTime M h t) x v σ ≤ openWeight (atTime M h (t+1)) x v σ ∧
      openWeight (atTime M h (t+1)) x v σ ≤ 2 * openWeight (atTime M h t) x v σ := by
    unfold openWeight
    split
    · exact cut_step M ht x σ
    simp
  unfold minor
  rw [mul_sum]
  exact ⟨sum_le_sum fun σ _ => (e σ).1,sum_le_sum fun σ _ => (e σ).2⟩

def truth (M M' : Input n) (H : Holes n) (i : Test n) : ℝ :=
  match i with
  | none => total M / mass M H
  | some none => total M' / 2 / mass M H
  | some (some (x,v)) => H x v * minor M x v / mass M H

theorem observed_bounds (M : Input n) (ht : t < rounds n h) (i : Test n) (s : State n) :
    let a := (observe (atTime M h t) (atTime M h (t+1)) i s : ℝ)
    0 ≤ a ∧ a ≤ 1 := by
  rcases i with _|(_|⟨x,v⟩)
  · simp only [observe]; split <;> norm_num
  · simp only [observe]
    split
    · push_cast
      rw [cast_fullNat,cast_fullNat]
      exact ⟨div_nonneg (full_nn _ _) (mul_nonneg (by norm_num) (full_nn _ _)),
        div_le_one_of_le₀ (full_step M ht _).2 (mul_nonneg (by norm_num) (full_nn _ _))⟩
    norm_num
  simp only [observe]; split <;> norm_num

theorem observed_mean (b : Balanced M H) (M' : Input n) (i : Test n) :
    ∑ s, (activity M H s / mass M H) * (observe M M' i s : ℝ) = truth M M' H i := by
  simp_rw [div_mul_eq_mul_div,← sum_div]
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  rcases i with _|(_|⟨x,v⟩)
  · simp [truth,observe,activity,total]
  · simp [truth,observe,activity,total,cast_fullNat]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun σ _ => ?_
    have h := b.full_pos σ
    field_simp
  simp only [truth,observe,reduceCtorEq,false_and,ite_false,Rat.cast_zero,mul_zero,
    sum_const_zero,zero_add,Option.some.injEq]
  congr 1
  rw [sum_eq_single x]
  · rw [minor,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hi : σ x = v <;> simp [hi,activity,openMass,openWeight]
  · exact fun y _ hy => by simp [hy]
  simp

end
end CompoundTrace.RandomTape.JSV
