import Conjectures.CliqueFreePackingEntropy
import Conjectures.CliqueFreePackingLocal

/-!
# A two-color split for rejected proposals

Each rejected proposal has a distinct witness. A uniform coloring
separates that pair in the required order with probability one quarter.
The coloring is auxiliary and need not be part of the eventual trial.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def rejected (N : I → Finset I) (ω : I → Bool) (i : I) : Prop :=
  ω i = true ∧ ∃ j ∈ N i, ω j = true

def witnessed (N : I → Finset I) (ω χ : I → Bool) (i : I) : Prop :=
  ω i = true ∧ χ i = false ∧ ∃ j ∈ N i, ω j = true ∧ χ j = true

def rejectedCost (N : I → Finset I) (a : I → ℝ) (ω : I → Bool) :=
  ∑ i, if rejected N ω i then a i else 0

def splitCost (N : I → Finset I) (a : I → ℝ) (ω χ : I → Bool) :=
  ∑ i, if witnessed N ω χ i then a i else 0

variable {N : I → Finset I} {a : I → ℝ}

theorem split_le (ha : ∀ i, 0 ≤ a i) (N : I → Finset I) (ω χ : I → Bool) :
    splitCost N a ω χ ≤ rejectedCost N a ω := by
  refine sum_le_sum fun i _ => ?_
  by_cases h : witnessed N ω χ i
  · obtain ⟨hi,_,j,hj,hj',_⟩ := h
    have hr : rejected N ω i := ⟨hi,j,hj,hj'⟩
    rw [ite_eq_left hr]
    split <;> simp [ha]
  rw [ite_eq_right h]
  split <;> simp [ha]

variable [DecidableEq I]

def splitLaw : (I → Bool) → ℝ := law (fun _ : I => 1/2)

omit [DecidableEq I] in
private theorem color_nonneg (χ : I → Bool) : 0 ≤ splitLaw χ :=
  law_nonneg (fun _ => by norm_num) (fun _ => by norm_num) χ

private theorem color_total : ∑ χ : I → Bool, splitLaw χ = 1 := law_sum _

private theorem witness_mean {i j : I} (hne : i ≠ j) (v : ℝ) :
    mean splitLaw (fun χ => if χ i = false ∧ χ j = true then v else 0) = v/4 := by
  let p := fun _ : I => (1/2 : ℝ)
  have hi := quiet_mean p (U:={i}) (N:=∅) (by simp) v
  have hij := quiet_mean p (U:={i}) (N:={j}) (by simp [hne]) v
  have eq (χ : I → Bool) :
      (if χ i = false ∧ χ j = true then v else 0) =
        (if quiet {i} χ ∧ quiet ∅ χ then v else 0) -
        (if quiet {i} χ ∧ quiet {j} χ then v else 0) := by
    cases h : χ i <;> cases h' : χ j <;> simp [quiet,h,h']
  simp only [mean,eq,mul_sub,sum_sub_distrib]
  unfold mean at hi hij
  unfold splitLaw
  rw [hi,hij]
  norm_num [idleMass,p]
  ring

theorem split_mean (hne : ∀ i, i ∉ N i) (ha : ∀ i, 0 ≤ a i) (ω : I → Bool) :
    rejectedCost N a ω / 4 ≤ mean splitLaw (splitCost N a ω) := by
  simp only [mean,splitCost,rejectedCost,mul_sum]
  rw [div_eq_mul_inv,sum_mul]
  rw [sum_comm (s:=(univ : Finset (I → Bool)))]
  refine sum_le_sum fun i _ => ?_
  rw [← div_eq_mul_inv]
  by_cases hr : rejected N ω i
  · rw [ite_eq_left hr]
    obtain ⟨hi,j,hj,hj'⟩ := hr
    have h : i ≠ j := fun he => hne i (he.symm ▸ hj)
    rw [← witness_mean h]
    refine sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (color_nonneg χ)
    dsimp only
    by_cases hc : χ i = false ∧ χ j = true
    · have hw : witnessed N ω χ i := ⟨hi,hc.1,j,hj,hj',hc.2⟩
      rw [ite_eq_left hc,ite_eq_left hw]
    rw [ite_eq_right hc]
    split <;> simp [ha]
  rw [ite_eq_right hr,zero_div]
  refine sum_nonneg fun χ _ => mul_nonneg (color_nonneg χ) ?_
  split <;> simp [ha]

/-- A split captures more than r/8 with probability at least 1/7
whenever the total rejection cost exceeds a nonnegative r. -/
theorem capture_probability (hne : ∀ i, i ∉ N i) (ha : ∀ i, 0 ≤ a i)
    {r : ℝ} (hr : 0 ≤ r) {ω : I → Bool} (heavy : r < rejectedCost N a ω) :
    1 ≤ 7 * prob splitLaw (univ.filter fun χ => r/8 < splitCost N a ω χ) := by
  let V := rejectedCost N a ω
  let T := univ.filter fun χ => r/8 < splitCost N a ω χ
  have eq : (∑ χ, (splitLaw χ * (V/8) + if χ ∈ T then splitLaw χ * (7*V/8) else 0)) =
      V/8 + prob splitLaw T * (7*V/8) := by
    unfold prob
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_of_subset (subset_univ T),
      ← sum_mul,← sum_mul,color_total,one_mul]
  have upper : mean splitLaw (splitCost N a ω) ≤ V/8 + prob splitLaw T * (7*V/8) := by
    rw [← eq]
    refine sum_le_sum fun χ _ => ?_
    split
    next h =>
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((split_le ha N ω χ).trans (by unfold V; linarith))
        (color_nonneg χ)
    next h =>
      have h' : splitCost N a ω χ ≤ r/8 := le_of_not_gt
        (fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩))
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (h'.trans (by unfold V; linarith only [heavy]))
        (color_nonneg χ)
  have lower : V/4 ≤ V/8 + prob splitLaw T * (7*V/8) := (split_mean hne ha ω).trans upper
  change 1 ≤ 7 * prob splitLaw T
  apply le_of_mul_le_mul_right _ (show 0 < V from hr.trans_lt heavy)
  linarith only [lower]

private theorem swap_prob {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]
    (w : Ω → ℝ) (v : Ξ → ℝ) (P : Ω → Ξ → Prop) [∀ ω χ, Decidable (P ω χ)] :
    ∑ ω, w ω * prob v (univ.filter fun χ => P ω χ) =
      ∑ χ, v χ * prob w (univ.filter fun ω => P ω χ) := by
  simp only [prob,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

/-- A bound uniform in the fixed split applies to the original
proposal process, with a constant factor of seven. -/
theorem rejected_of_split (hne : ∀ i, i ∉ N i) (ha : ∀ i, 0 ≤ a i)
    {p : (I → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {r ε : ℝ} (hr : 0 ≤ r)
    (tail : ∀ χ, prob p (univ.filter fun ω => r/8 < splitCost N a ω χ) ≤ ε) :
    prob p (univ.filter fun ω => r < rejectedCost N a ω) ≤ 7*ε := by
  let S := univ.filter fun ω => r < rejectedCost N a ω
  let T := fun ω => univ.filter fun χ => r/8 < splitCost N a ω χ
  have nonneg (ω) : 0 ≤ prob splitLaw (T ω) := sum_nonneg fun χ _ => color_nonneg χ
  calc
    _ ≤ 7 * ∑ ω ∈ S, p ω * prob splitLaw (T ω) := by
      rw [mul_sum]
      refine sum_le_sum fun ω hω => ?_
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (hp ω) (capture_probability hne ha hr (mem_filter.mp hω).2)
    _ ≤ 7 * ∑ ω, p ω * prob splitLaw (T ω) := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun ω _ _ =>
        mul_nonneg (hp ω) (nonneg ω))) (by norm_num)
    _ = 7 * ∑ χ, splitLaw χ * prob p (univ.filter fun ω => r/8 < splitCost N a ω χ) := by
      exact congrArg (7 * ·) (swap_prob p splitLaw (fun ω χ => r/8 < splitCost N a ω χ))
    _ ≤ 7 * ∑ χ : I → Bool, splitLaw χ * ε := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (tail χ) (color_nonneg χ)) (by norm_num)
    _ = _ := by rw [← sum_mul,color_total,one_mul]

end
end CliqueFreePacking.Drift
