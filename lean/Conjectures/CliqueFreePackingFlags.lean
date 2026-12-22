import Conjectures.CliqueFreePackingEntropy

/-!
# Independent operation flags for the local adjustment

At a cell with touching flags A, use the baseline b if none are set,
the prescribed multiplier if exactly one is set, and zero otherwise.
The mean is exact. The entropy estimate keeps the error due to two
or more flags explicit.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {A : Finset I} {ω : I → Bool} {i : I}

/-- The indicated flag is set and the other flags touching the cell are clear. -/
def sole (A : Finset I) (i : I) (ω : I → Bool) :=
  ω i = true ∧ quiet (A.erase i) ω

def flagValue (A : Finset I) (b : ℝ) (m : I → ℝ) (ω : I → Bool) :=
  (if quiet A ω then b else 0) + ∑ i ∈ A, if sole A i ω then m i else 0

def soleMass (q : I → ℝ) (A : Finset I) (i : I) :=
  q i * idleMass q (A.erase i)

theorem value_quiet (h : quiet A ω) (b : ℝ) (m : I → ℝ) : flagValue A b m ω = b := by
  rw [flagValue,ite_eq_left h,sum_eq_zero,add_zero]
  exact fun i hi => ite_eq_right (fun hs => Bool.false_ne_true ((h i hi).symm.trans hs.1))

theorem value_sole (hi : i ∈ A) (h : sole A i ω) (b : ℝ) (m : I → ℝ) :
    flagValue A b m ω = m i := by
  have hn : ¬quiet A ω := fun hq => Bool.false_ne_true ((hq i hi).symm.trans h.1)
  rw [flagValue,ite_eq_right hn,zero_add,sum_eq_single_of_mem i hi,ite_eq_left h]
  intro j hj hne
  exact ite_eq_right (fun hs => Bool.false_ne_true
    ((h.2 j (mem_erase.mpr ⟨hne,hj⟩)).symm.trans hs.1))

theorem value_multiple (h : ¬quiet A ω) (h' : ¬∃ i ∈ A, sole A i ω)
    (b : ℝ) (m : I → ℝ) : flagValue A b m ω = 0 := by
  rw [flagValue,ite_eq_right h,zero_add]
  exact sum_eq_zero (fun i hi => ite_eq_right (fun hs => h' ⟨i,hi,hs⟩))

private theorem map_value (f : ℝ → ℝ) (A : Finset I) (b : ℝ) (m : I → ℝ)
    (ω : I → Bool) :
    f (flagValue A b m ω) = f 0 + flagValue A (f b - f 0) (fun i => f (m i) - f 0) ω := by
  by_cases h : quiet A ω
  · rw [value_quiet h,value_quiet h,add_sub_cancel]
  by_cases h' : ∃ i ∈ A, sole A i ω
  · obtain ⟨i,hi,hs⟩ := h'
    rw [value_sole hi hs,value_sole hi hs,add_sub_cancel]
  rw [value_multiple h h',value_multiple h h',add_zero]

section Means
variable [Fintype I]

private theorem quiet_cost (q : I → ℝ) (A : Finset I) (r : ℝ) :
    mean (law q) (fun ω => if quiet A ω then r else 0) = idleMass q A * r := by
  have h := quiet_mean q (U:=A) (N:=∅) (by simp) r
  have he (ω : I → Bool) : quiet ∅ ω := by simp [quiet]
  simpa only [he,and_true,show idleMass q ∅ = 1 by simp [idleMass],mul_one] using h

theorem sole_cost (q : I → ℝ) (hi : i ∈ A) (r : ℝ) :
    mean (law q) (fun ω => if sole A i ω then r else 0) = soleMass q A i * r := by
  have eq (ω : I → Bool) : (if sole A i ω then r else 0) =
      (if quiet (A.erase i) ω then r else 0) - (if quiet A ω then r else 0) := by
    have h : quiet A ω ↔ ω i = false ∧ quiet (A.erase i) ω := by
      constructor
      · exact fun hq => ⟨hq i hi,fun j hj => hq j (mem_erase.mp hj).2⟩
      · rintro ⟨he,hq⟩ j hj
        by_cases hj' : j = i
        · exact hj' ▸ he
        exact hq j (mem_erase.mpr ⟨hj',hj⟩)
    cases e : ω i <;> simp [h,sole,e]
  have he : idleMass q A = (1-q i)*idleMass q (A.erase i) := by
    unfold idleMass
    exact (mul_prod_erase _ _ hi).symm
  unfold mean
  simp_rw [eq,mul_sub,sum_sub_distrib]
  rw [show (∑ ω, law q ω * (if quiet (A.erase i) ω then r else 0)) = _ from
        quiet_cost q (A.erase i) r,
      show (∑ ω, law q ω * (if quiet A ω then r else 0)) = _ from quiet_cost q A r,he,soleMass]
  ring

theorem mean_flag (q : I → ℝ) (A : Finset I) (b : ℝ) (m : I → ℝ) :
    mean (law q) (flagValue A b m) = idleMass q A * b + ∑ i ∈ A, soleMass q A i * m i := by
  simp only [mean,flagValue,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · exact quiet_cost q A b
  rw [sum_comm]
  exact sum_congr rfl fun i hi => sole_cost q hi (m i)

theorem mean_map_flag (q : I → ℝ) (A : Finset I) (b : ℝ) (m : I → ℝ) (f : ℝ → ℝ) :
    mean (law q) (fun ω => f (flagValue A b m ω)) =
      (1-idleMass q A-∑ i ∈ A, soleMass q A i)*f 0 +
        idleMass q A*f b + ∑ i ∈ A, soleMass q A i*f (m i) := by
  calc
    _ = f 0 + mean (law q) (flagValue A (f b-f 0) (fun i => f (m i)-f 0)) := by
      simp only [mean,map_value f,mul_add,sum_add_distrib,← sum_mul,law_sum,one_mul]
    _ = _ := by
      rw [mean_flag]
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      ring

end Means

variable {q m : I → ℝ} {U ε δ : ℝ}

theorem sole_bounds (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hA : ∑ j ∈ A, q j ≤ ε) (i : I) :
    0 ≤ soleMass q A i ∧ soleMass q A i ≤ q i ∧ q i - soleMass q A i ≤ q i*ε := by
  obtain ⟨lo,_,hp,hi⟩ := idle_bounds hq hq' (A.erase i)
  have hs : ∑ j ∈ A.erase i, q j ≤ ε :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset i A) (fun j _ _ => hq j)).trans hA
  refine ⟨mul_nonneg (hq i) hp,mul_le_of_le_one_right (hq i) hi,?_⟩
  unfold soleMass
  linarith [mul_le_mul_of_nonneg_left (show 1-ε ≤ idleMass q (A.erase i) by linarith) (hq i)]

theorem collision_bound (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hA : ∑ i ∈ A, q i ≤ ε) :
    1-idleMass q A-(∑ i ∈ A, soleMass q A i) ≤ ε^2 := by
  have ht := sum_le_sum (s:=A) (fun i _ => (sole_bounds hq hq' hA i).2.2)
  rw [sum_sub_distrib,← sum_mul] at ht
  have he : 0 ≤ ε := (sum_nonneg (fun i _ => hq i)).trans hA
  linarith [(idle_bounds hq hq' A).1,mul_le_mul_of_nonneg_right hA he]

private theorem baseline {P S : ℝ} (hP : 1-ε ≤ P) (hP' : P ≤ 1)
    (hS : 0 ≤ S) (hS' : S ≤ U*ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ ε)
    (hU : 1 ≤ U) (small : 4*U*ε ≤ 1) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 2*U ∧ |b-1| ≤ 4*U*ε ∧ P*b + S = 1-δ := by
  have he := hδ.trans hδ'
  have he' : ε ≤ U*ε := by linarith [mul_le_mul_of_nonneg_right hU he]
  have hp : 0 < P := by linarith
  let b := (1-δ-S)/P
  have eq : P*b = 1-δ-S := mul_div_cancel₀ _ hp.ne'
  have hlo : 0 ≤ b := div_nonneg (by linarith) hp.le
  have hhi : b ≤ 2 := le_of_mul_le_mul_left (by linarith) hp
  refine ⟨b,hlo,by linarith,?_,by linarith⟩
  have hscale := mul_le_mul_of_nonneg_right (show 1/2 ≤ P by linarith)
    (show 0 ≤ 4*U*ε by positivity)
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hp,
    le_of_mul_le_mul_left (by linarith) hp⟩

theorem value_range {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2*U)
    (hm : ∀ i ∈ A, 0 ≤ m i) (hm' : ∀ i ∈ A, m i ≤ U) (ω : I → Bool) :
    0 ≤ flagValue A b m ω ∧ flagValue A b m ω ≤ 2*U := by
  by_cases h : quiet A ω
  · rw [value_quiet h]; exact ⟨hb,hb'⟩
  by_cases h' : ∃ i ∈ A, sole A i ω
  · obtain ⟨i,hi,hs⟩ := h'
    rw [value_sole hi hs]
    exact ⟨hm i hi,by linarith [hm' i hi]⟩
  rw [value_multiple h h']
  exact ⟨le_rfl,hb.trans hb'⟩

/-- Choose the no-flag baseline in (3) of the adjustment lemma.
Here δ includes the step size. For a drop set its multiplier to zero,
so its contribution to the charge sum is exactly its flag probability. -/
theorem choose_baseline [Fintype I] (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hA : ∑ i ∈ A, q i ≤ ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ ε)
    (hm : ∀ i ∈ A, 0 ≤ m i) (hm' : ∀ i ∈ A, m i ≤ U)
    (hU : 1 ≤ U) (small : 4*U*ε ≤ 1) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 2*U ∧ |b-1| ≤ 4*U*ε ∧
      (∀ ω, 0 ≤ flagValue A b m ω ∧ flagValue A b m ω ≤ 2*U) ∧
      mean (law q) (flagValue A b m) = 1-δ ∧
      mean (law q) (fun ω => charge (flagValue A b m ω)) ≤
        (∑ i ∈ A, q i*charge (m i)) + 17*U^2*ε^2 := by
  have h := sole_bounds hq hq' hA
  have hS := sum_nonneg (s:=A) (fun i hi => mul_nonneg (h i).1 (hm i hi))
  have hS' : ∑ i ∈ A, soleMass q A i * m i ≤ U*ε := by
    calc
      _ ≤ ∑ i ∈ A, U*q i := sum_le_sum fun i hi => by
        rw [mul_comm U]
        exact mul_le_mul (h i).2.1 (hm' i hi) (hm i hi) (hq i)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hA (zero_le_one.trans hU)
  obtain ⟨low,_,_,high⟩ := idle_bounds hq hq' A
  obtain ⟨b,hb,hb',hd,eq⟩ := baseline (show 1-ε ≤ idleMass q A by linarith)
    high hS hS' hδ hδ' hU small
  refine ⟨b,hb,hb',hd,value_range hb hb' hm hm',by rw [mean_flag,eq],?_⟩
  have hf : idleMass q A * charge b ≤ (4*U*ε)^2 := by
    refine (mul_le_of_le_one_left (charge_nonneg hb) high).trans ((charge_upper hb).trans ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hs := sum_le_sum (s:=A) (fun i hi =>
    mul_le_mul_of_nonneg_right (h i).2.1 (charge_nonneg (hm i hi)))
  rw [mean_map_flag,show charge 0 = 1 by simp [charge]]
  have one : 1 ≤ U^2 := one_le_pow₀ hU
  linarith only [hf,hs,collision_bound hq hq' hA,mul_le_mul_of_nonneg_right one (sq_nonneg ε)]

end
end CliqueFreePacking.Drift
