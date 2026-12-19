import Conjectures.Asides.Xkcd2529Scan

/-! # Finite probabilities for the uniform law on completed walks -/

namespace MarbleWalk
open Finset
open scoped Classical
noncomputable section

def volume (n : ℕ) (P : Path → Prop) := ∑ w ∈ space n, bit (P w)
def chance (n : ℕ) (P : Path → Prop) := volume n P / (space n).card

/-- Normalize by the exponential growth rate. This quantity is submultiplicative
under unrestricted concatenation and dominates the actual probability. -/
def weight (n : ℕ) (P : Path → Prop) := Real.exp (-(n:ℝ)*Real.log μ) * volume n P

theorem volume_eq (n : ℕ) (P : Path → Prop) [DecidablePred P] :
    volume n P = ((space n).filter P).card := bit_sum _ _

theorem volume_all (n : ℕ) : volume n (fun _ => True) = (space n).card := by
  rw [volume_eq]
  simp

theorem volume_nonneg (n : ℕ) (P : Path → Prop) : 0 ≤ volume n P :=
  sum_nonneg fun _ _ => bit_nonneg _

variable {n : ℕ} {P Q : Path → Prop}

theorem volume_mono (h : ∀ w, SAW n w → P w → Q w) : volume n P ≤ volume n Q := by
  rw [volume_eq,volume_eq]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro w hw
  obtain ⟨hw,hp⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,h w (mem_space.mp hw) hp⟩

theorem chance_mono (h : ∀ w, SAW n w → P w → Q w) : chance n P ≤ chance n Q :=
  div_le_div_of_nonneg_right (volume_mono h) (count_pos _).le

theorem chance_nonneg (n : ℕ) (P : Path → Prop) : 0 ≤ chance n P :=
  div_nonneg (volume_nonneg n P) (count_pos n).le

theorem chance_union (n : ℕ) (P Q : Path → Prop) :
    chance n (fun w => P w ∨ Q w) ≤ chance n P + chance n Q := by
  unfold chance
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (count_pos n).le
  rw [volume,volume,volume,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases h : P w <;> by_cases h' : Q w <;> simp [h,h']

theorem chance_cover {ι : Type} (s : Finset ι) (A : ι → Path → Prop)
    (h : ∀ w, SAW n w → P w → ∃ i ∈ s, A i w) :
    chance n P ≤ ∑ i ∈ s, chance n (A i) := by
  unfold chance volume
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (count_pos n).le)
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  by_cases hp : P w
  · obtain ⟨i,hi,he⟩ := h w (mem_space.mp hw) hp
    rw [bit_true hp]
    exact (bit_true he).symm.le.trans (single_le_sum (f := fun j => bit (A j w))
      (fun _ _ => bit_nonneg _) hi)
  · rw [bit_false hp]
    exact sum_nonneg fun _ _ => bit_nonneg _

theorem chance_union_bound {ι : Type} (s : Finset ι) (A : ι → Path → Prop)
    (h : ∀ w, SAW n w → P w → ∃ i ∈ s, A i w) {z : ℝ}
    (ha : ∀ i ∈ s, chance n (A i) ≤ z) :
    chance n P ≤ (s.card:ℝ) * z :=
  (chance_cover s A h).trans ((sum_le_card_nsmul _ _ _ ha).trans_eq (nsmul_eq_mul _ _))

theorem weight_nonneg (n : ℕ) (P : Path → Prop) : 0 ≤ weight n P :=
  mul_nonneg (Real.exp_pos _).le (volume_nonneg n P)

theorem weight_mono (h : ∀ w, SAW n w → P w → Q w) : weight n P ≤ weight n Q :=
  mul_le_mul_of_nonneg_left (volume_mono h) (Real.exp_pos _).le

theorem count_floor (n : ℕ) : n * Real.log μ ≤ logCount n := by
  by_cases hn : n = 0
  · subst n
    simpa using logCount_lower 0
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (log_growth_lower hn)

theorem chance_le_weight (n : ℕ) (P : Path → Prop) : chance n P ≤ weight n P := by
  rw [chance,weight,div_eq_inv_mul,neg_mul,Real.exp_neg]
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg n P)
  apply (inv_le_inv₀ (count_pos n) (Real.exp_pos _)).mpr
  exact (Real.exp_le_exp.mpr (count_floor n)).trans_eq (Real.exp_log (count_pos n))

theorem weight_all (n : ℕ) :
    weight n (fun _ => True) = Real.exp (logCount n - n*Real.log μ) := by
  rw [weight, volume_all, sub_eq_add_neg, add_comm, Real.exp_add,logCount,Real.exp_log (count_pos n),
    neg_mul]

theorem weight_eq (n : ℕ) (P : Path → Prop) :
    weight n P = weight n (fun _ => True) * chance n P := by
  rw [weight, weight,volume_all,chance,mul_assoc,mul_div_cancel₀ _ (count_pos n).ne']

end
end MarbleWalk
