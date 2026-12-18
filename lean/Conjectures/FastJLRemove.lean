import Conjectures.FastJLContraction
import Conjectures.FastJLTrim

/-! Removing one sparse contribution at the midpoint of the phase.
All estimates include the last phase, where the allowed support is zero. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] {x : V I} {k r : ℕ} {ρ z : ℝ}

def denom (s : ℕ) : ℝ := √(↑(max 1 s) : ℝ)
theorem denom_pos (s : ℕ) : 0 < denom s :=
  sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
theorem denom_eq (h : 0 < k) : denom k = √(k:ℝ) := by rw [denom,max_eq_right h]
@[simp] theorem denom_zero : denom 0 = 1 := by simp [denom]

theorem ball_zero (I : Type) [Fintype I] (k : ℕ) : Ball k (0 : V I) :=
  ⟨⟨∅,by simp,fun _ _ => rfl⟩,by simp⟩

omit [Fintype I] in
theorem Through.drop {g : I → J} (h : Through g x) (t : Finset I) :
    Through g (part t x) := by
  obtain ⟨s,hs,ho⟩ := h
  exact ⟨s,hs,ho.of_zero fun i hi => by simp [part,hi]⟩

theorem drop_max {g : I → J} (s : ℕ) (h : Through g x) (hx : len x ≤ 1) :
    ∃ y v, x = y + v ∧ Ball s y ∧ Through g v ∧ len v ≤ 1 ∧
      ∀ i, |v i| ≤ (denom s)⁻¹ := by
  by_cases hs : s = 0
  · subst s
    exact ⟨0,x,(zero_add _).symm,ball_zero _ _,h,hx,
      fun i => by simpa using (coord_le x i).trans hx⟩
  have hp := Nat.pos_of_ne_zero hs
  have hc := cap_all s hx
  refine ⟨topPart s 1 x,trim s 1 x,(top_trim ..).symm,⟨hc.sparse hp,hc.top hp⟩,
    h.drop _,(trim_len _ _ _).trans hx,?_⟩
  intro i
  rw [denom_eq hp,← sqrt_inv,le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  simpa using trim_sq s 1 x i

theorem drop_sum (s : ℕ) (hρ : 0 ≤ ρ) (hx : len x ≤ 1) (hl : l1 x ≤ ρ * denom s) :
    ∃ y v, x = y + v ∧ Ball s y ∧ len v ≤ ρ := by
  by_cases hs : s = 0
  · subst s
    rw [denom_zero,mul_one] at hl
    refine ⟨0,x,(zero_add _).symm,ball_zero _ _,?_⟩
    have hh := en_l1 x (fun i => (coord_le x i))
    rw [← len_sq] at hh
    nlinarith [len_nn x]
  have hp := Nat.pos_of_ne_zero hs
  let t := univ.filter fun i => l1 x/s < |x i|
  have ht : t.card ≤ s := count_above (f:=fun i => |x i|) hp
    (fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))
  refine ⟨part t x,part tᶜ x,(part_pair ..).symm,part_ball ht hx,?_⟩
  have hv (i : I) : |part tᶜ x i| ≤ l1 x/s := by
    by_cases hi : i ∈ t
    · simpa [part,hi] using div_nonneg (l1_nn x) (Nat.cast_nonneg s)
    rw [part_of_mem _ (mem_compl.mpr hi)]
    exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [len_le hρ]
  refine (en_l1 _ hv).trans ((mul_le_mul_of_nonneg_left (part_l1 _ _)
    (div_nonneg (l1_nn _) (by positivity))).trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← sq]
  have hh := pow_le_pow_left₀ (l1_nn _) hl 2
  rwa [mul_pow,denom_eq hp,sq_sqrt (by positivity)] at hh

theorem max_sparse (hx : Sparse r x) (h : ∀ i, |x i| ≤ z) (hz : 0 ≤ z) :
    len x ≤ z*√(r:ℝ) := by
  obtain ⟨s,hs,ho⟩ := hx
  rw [len_le (by positivity),ho.energy,mul_pow,sq_sqrt (by positivity),mul_comm]
  have hh : (∑ i ∈ s, x i^2) ≤ ∑ _i ∈ s, z^2 :=
    sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _))

end
end FastJL
