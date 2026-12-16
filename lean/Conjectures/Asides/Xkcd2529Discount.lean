import Conjectures.Asides.Xkcd2529Infinite

/-! # Exponential discount for each renewal -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

private theorem half_exp {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
    (by linarith : 0 ≤ 1 - x/2)
  nlinarith [mul_nonneg h (sub_nonneg.mpr h')]

def discount (t : ℝ) (a : Path) := W a * Real.exp (-(t * len a))

theorem disc_le {K n : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t*K = 1) (hn : K ≤ n) :
    ∑ a ∈ atoms n, discount t a ≤ 1 - (t/2) * truncated K := by
  have h₁ : ∑ a ∈ atoms K, discount t a ≤ mass (atoms K) - (t/2)*moment K := by
    rw [mass,moment,Finset.mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    have e := (mem_atoms.mp ha).2
    have he : t*len a ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) ht.le).trans_eq ht'
    exact (mul_le_mul_of_nonneg_left (half_exp (by positivity) he)
      (W_pos a).le).trans_eq (by ring)
  have h₂ : ∑ a ∈ atoms n, (discount t a - W a / 2) ≤
      ∑ a ∈ atoms K, (discount t a - W a / 2) := by
    apply sum_le_sum_of_subset_of_nonpos (atoms_mono hn)
    intro a ha he
    have h : K < len a := lt_of_not_ge fun h => he (mem_atoms.mpr ⟨(mem_atoms.mp ha).1,h⟩)
    have ht₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) ht.le
    have e := (Real.exp_le_exp.mpr (neg_le_neg (show 1 ≤ t*len a by linarith))).trans
      (half_exp zero_le_one le_rfl)
    unfold discount
    linarith [mul_le_mul_of_nonneg_left e (W_pos a).le]
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul] at h₂
  rw [← mass,← mass] at h₂
  unfold truncated
  linarith [mass_atoms n,congrArg (· * mass (atoms K)) ht']

theorem discount_exists (u : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, ∑ a ∈ atoms n, W a * Real.exp (t*u - t*len a) ≤ 1 := by
  obtain ⟨K,hK,h⟩ := infinite_mean (2*u)
  let t := (K:ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*K = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨t,ht,fun n => ?_⟩
  have hh : ∑ a ∈ atoms n, discount t a ≤ Real.exp (-(t*u)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_trans (disc_le ht ht' (le_max_left K n)) ?_)
    · exact sum_le_sum_of_subset_of_nonneg (atoms_mono (le_max_right _ _))
        fun a _ _ => mul_nonneg (W_pos a).le (Real.exp_pos _).le
    · linarith [mul_le_mul_of_nonneg_left h.le ht.le]
  have e := mul_le_mul_of_nonneg_left hh (Real.exp_pos (t*u)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,Finset.mul_sum] at e
  refine le_trans (sum_le_sum ?_) e
  intro a _
  rw [sub_eq_add_neg,Real.exp_add,discount]
  exact le_of_eq (by ring)

end
end MarbleWalk.Bridges
