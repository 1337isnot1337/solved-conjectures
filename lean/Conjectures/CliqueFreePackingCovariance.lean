import Conjectures.CliqueFreePackingFlags

/-!
# Joint multiplier moments for the local adjustment

Only a single flag acting at both endpoints contributes to the
first-order covariance. Bound the other outcomes on the union of
the two sets of flags, keeping the errors uniform in their sizes.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I : Type*} [DecidableEq I] {q m n : I → ℝ}
  {A B C : Finset I} {U ε b c : ℝ}

section Means
variable [Fintype I]

private theorem compare_means {f g r : (I → Bool) → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i ≤ 1) (h : ∀ ω, |f ω - g ω| ≤ r ω) :
    |mean (law q) f - mean (law q) g| ≤ mean (law q) r := by
  rw [mean,mean,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  have hp := law_nonneg hq hq' ω
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h ω) hp

private theorem envelope (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hC : ∑ i ∈ C, q i ≤ 2*ε) (he : 0 ≤ ε) (U : ℝ) :
    mean (law q) (fun ω => 4*U^2 + flagValue C (16*U^2*ε^2-4*U^2)
      (fun _ => 4*U^2*ε-4*U^2) ω) ≤ 40*U^2*ε^2 := by
  let r := 16*U^2*ε^2 - 4*U^2
  let t := 4*U^2*ε - 4*U^2
  have hs : ∑ i ∈ C, soleMass q C i ≤ 2*ε :=
    (sum_le_sum (fun i _ => (sole_bounds hq hq' hC i).2.1)).trans hC
  have h₀ := mul_le_mul_of_nonneg_right (idle_bounds hq hq' C).2.2.2
    (show 0 ≤ 16*U^2*ε^2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*U^2*ε by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (collision_bound hq hq' hC)
    (show 0 ≤ 4*U^2 by positivity)
  calc
    _ = 4*U^2 + mean (law q) (flagValue C r (fun _ => t)) := by
      simp only [mean,r,t,mul_add,sum_add_distrib,← sum_mul,law_sum,one_mul]
    _ ≤ _ := by
      rw [mean_flag,← sum_mul]
      unfold r t
      linarith only [h₀,h₁,h₂]

/-- Compare a statistic on flags with its linear approximation. The
bounds distinguish zero flags, exactly one flag and all outcomes. -/
theorem rare_estimate (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hC : ∑ i ∈ C, q i ≤ 2*ε) (he : 0 ≤ ε) (U : ℝ)
    (f : (I → Bool) → ℝ) (v : I → ℝ) (hv : ∀ i ∈ C, |v i| ≤ U^2)
    (none_set : ∀ ω, quiet C ω → |f ω| ≤ 16*U^2*ε^2)
    (one_set : ∀ ω i, i ∈ C → sole C i ω → |f ω - v i| ≤ 4*U^2*ε)
    (all : ∀ ω, |f ω| ≤ 4*U^2) :
    |mean (law q) f - ∑ i ∈ C, q i*v i| ≤ 44*U^2*ε^2 := by
  have h₁ : |mean (law q) f - mean (law q) (flagValue C 0 v)| ≤ 40*U^2*ε^2 := by
    refine le_trans (compare_means hq hq' ?_) (envelope hq hq' hC he U)
    intro ω
    by_cases h : quiet C ω
    · rw [value_quiet h,value_quiet h,sub_zero,add_sub_cancel]
      exact none_set ω h
    by_cases h' : ∃ i ∈ C, sole C i ω
    · obtain ⟨i,hi,hs⟩ := h'
      rw [value_sole hi hs,value_sole hi hs,add_sub_cancel]
      exact one_set ω i hi hs
    rw [value_multiple h h',value_multiple h h',sub_zero,add_zero]
    exact all ω
  have h₂ : |mean (law q) (flagValue C 0 v) - ∑ i ∈ C, q i*v i| ≤ 4*U^2*ε^2 := by
    rw [mean_flag,mul_zero,zero_add,← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ C, |soleMass q C i*v i - q i*v i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ C, q i * (2*ε*U^2) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨_,hu,herr⟩ := sole_bounds hq hq' hC i
        rw [abs_sub_comm,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),← mul_assoc]
        exact mul_le_mul herr (hv i hi) (abs_nonneg _) (mul_nonneg (hq i) (by positivity))
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Means

/-- Bounds for the adjustment at one endpoint. -/
structure FlagBounds (A : Finset I) (b : ℝ) (m : I → ℝ) (U ε : ℝ) : Prop where
  base : 0 ≤ b
  high : b ≤ 2*U
  close : |b-1| ≤ 4*U*ε
  lo : ∀ i ∈ A, 0 ≤ m i
  hi : ∀ i ∈ A, m i ≤ U

omit [DecidableEq I] in
private theorem single_bound (h : FlagBounds A b m U ε) (hU : 1 ≤ U)
    {i : I} (hi : i ∈ A) : |m i-1| ≤ U :=
  abs_le.mpr ⟨by linarith [h.lo i hi],by linarith [h.hi i hi]⟩

private theorem deviation (h : FlagBounds A b m U ε) (hU : 1 ≤ U) (ω : I → Bool) :
    |flagValue A b m ω-1| ≤ 2*U := by
  obtain ⟨lo,hi⟩ := value_range h.base h.high h.lo h.hi ω
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem restrict_sole {i : I} {ω : I → Bool} (sub : A ⊆ C)
    (h : sole C i ω) (b : ℝ) (m : I → ℝ) :
    flagValue A b m ω = if i ∈ A then m i else b := by
  split
  next hi =>
    exact value_sole hi ⟨h.1,fun j hj => h.2 j (mem_erase.mpr
      ⟨(mem_erase.mp hj).1,sub (mem_erase.mp hj).2⟩)⟩ b m
  next hi =>
    exact value_quiet (fun j hj => h.2 j (mem_erase.mpr
      ⟨fun he => hi (he ▸ hj),sub hj⟩)) b m

/-- The joint moment in (4) of the adjustment lemma. Here δ and δ'
already include the step size. A drop can occur at only one endpoint. -/
theorem product_moment [Fintype I] {δ δ' : ℝ} (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hA : ∑ i ∈ A, q i ≤ ε) (hB : ∑ i ∈ B, q i ≤ ε) (hU : 1 ≤ U)
    (hm : FlagBounds A b m U ε) (hn : FlagBounds B c n U ε)
    (ha : mean (law q) (flagValue A b m) = 1-δ)
    (hb : mean (law q) (flagValue B c n) = 1-δ') :
    |mean (law q) (fun ω => flagValue A b m ω * flagValue B c n ω) -
      (1-δ-δ' + ∑ i ∈ A ∩ B, q i*((m i-1)*(n i-1)))| ≤ 44*U^2*ε^2 := by
  let f (ω) := (flagValue A b m ω-1)*(flagValue B c n ω-1)
  let v (i : I) := if i ∈ A ∩ B then (m i-1)*(n i-1) else 0
  have he : 0 ≤ ε := (sum_nonneg (fun i _ => hq i)).trans hA
  have hC : ∑ i ∈ A ∪ B, q i ≤ 2*ε := by
    linarith [sum_union_inter (s₁:=A) (s₂:=B) (f:=q),
      sum_nonneg (s:=A ∩ B) (fun i _ => hq i)]
  have hv (i) (_ : i ∈ A ∪ B) : |v i| ≤ U^2 := by
    unfold v
    split
    next hi =>
      obtain ⟨hi,hj⟩ := mem_inter.mp hi
      rw [abs_mul,sq]
      exact mul_le_mul (single_bound hm hU hi) (single_bound hn hU hj)
        (abs_nonneg _) (zero_le_one.trans hU)
    rw [abs_zero]
    exact sq_nonneg _
  have ht : |mean (law q) f - ∑ i ∈ A ∪ B, q i*v i| ≤ 44*U^2*ε^2 := by
    apply rare_estimate hq hq' hC he U f v hv
    · intro ω h
      have ax : quiet A ω := fun i hi => h i (mem_union_left _ hi)
      have bx : quiet B ω := fun i hi => h i (mem_union_right _ hi)
      rw [show f ω = (b-1)*(c-1) by unfold f; rw [value_quiet ax,value_quiet bx],abs_mul]
      exact (mul_le_mul hm.close hn.close (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · intro ω i hi hs
      unfold f v
      rw [restrict_sole subset_union_left hs,restrict_sole subset_union_right hs]
      by_cases h₁ : i ∈ A
      · by_cases h₂ : i ∈ B
        · simp [h₁,h₂]
          positivity
        simp only [h₁,h₂,mem_inter,ite_true,ite_false,and_false,sub_zero,abs_mul]
        exact (mul_le_mul (single_bound hm hU h₁) hn.close (abs_nonneg _)
          (zero_le_one.trans hU)).trans_eq (by ring)
      have h₂ := (mem_union.mp hi).resolve_left h₁
      simp only [h₁,h₂,mem_inter,ite_true,ite_false,false_and,sub_zero,abs_mul]
      exact (mul_le_mul hm.close (single_bound hn hU h₂) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    · intro ω
      unfold f
      rw [abs_mul]
      exact (mul_le_mul (deviation hm hU ω) (deviation hn hU ω)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum : ∑ i ∈ A ∪ B, q i*v i = ∑ i ∈ A ∩ B, q i*((m i-1)*(n i-1)) := by
    simp only [v,mul_ite,mul_zero,← sum_filter]
    rw [filter_mem_eq_of_subset (inter_subset_left.trans subset_union_left)]
  rw [hsum] at ht
  have id : mean (law q) f =
      mean (law q) (fun ω => flagValue A b m ω * flagValue B c n ω) -
        mean (law q) (flagValue A b m) - mean (law q) (flagValue B c n) + 1 := by
    unfold mean
    rw [← law_sum q,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by unfold f; ring
  rw [ha,hb] at id
  rw [id] at ht
  convert ht using 2
  ring

end
end CliqueFreePacking.Drift
