import Conjectures.CliqueFreePackingRestoration

/-!
# Tail bound for the cost of rejected proposals

For a fixed split, expose blue proposals first. Their weighted sum
bounds the expected charge among red proposals. The two independent
sum bounds then apply in order. No conditioning on a null event
is needed.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I : Type} {N : I → Finset I} {q a : I → ℝ} {A S L r t : ℝ}

/-- False denotes red and true denotes blue. -/
def mix (χ α β : I → Bool) (i : I) := if χ i then β i else α i

def redCharge (N : I → Finset I) (a : I → ℝ) (χ β : I → Bool) (i : I) :=
  if χ i = false ∧ ∃ j ∈ N i, β j = true ∧ χ j = true then a i else 0

def blueCharge (N : I → Finset I) (q a : I → ℝ) (j : I) :=
  ∑ i ∈ N j, q i * a i

theorem red_range (ha : ∀ i, 0 ≤ a i) (N : I → Finset I) (χ β : I → Bool) (i : I) :
    0 ≤ redCharge N a χ β i ∧ redCharge N a χ β i ≤ a i := by
  unfold redCharge
  split <;> simp [ha]

theorem blue_range (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i)
    (cap : ∀ i, a i ≤ A) (hA : 0 ≤ A) (rate : ∀ i, ∑ j ∈ N i, q j ≤ L) (j : I) :
    0 ≤ blueCharge N q a j ∧ blueCharge N q a j ≤ L*A := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hq i) (ha i),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate j) hA)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cap i) (hq i)

variable [Fintype I]

private theorem split_eq (N : I → Finset I) (a : I → ℝ) (χ α β : I → Bool) :
    splitCost N a (mix χ α β) χ = loss (redCharge N a χ β) α := by
  refine sum_congr rfl fun i _ => ?_
  have eq : witnessed N (mix χ α β) χ i ↔
      α i = true ∧ χ i = false ∧ ∃ j ∈ N i, β j = true ∧ χ j = true := by
    constructor
    · rintro ⟨hi,h,j,hj,hm,hc⟩
      exact ⟨by simpa [mix,h] using hi,h,j,hj,by simpa [mix,hc] using hm,hc⟩
    rintro ⟨hi,h,j,hj,hm,hc⟩
    exact ⟨by simp [mix,h,hi],h,j,hj,by simp [mix,hc,hm],hc⟩
  cases h : α i <;> simp [eq,redCharge,h]

private theorem transpose (sym : ∀ i j, j ∈ N i ↔ i ∈ N j) (x y : I → ℝ) :
    ∑ i, x i * ∑ j ∈ N i, y j = ∑ j, (∑ i ∈ N j, x i) * y j := by
  have row (f : I → ℝ) (i : I) :
      ∑ j ∈ N i, f j = ∑ j, if j ∈ N i then f j else 0 := by
    rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _)]
  simp only [row,mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [sym i j]

theorem red_mean (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i) (χ β : I → Bool) :
    ∑ i, redCharge N a χ β i * q i ≤ loss (blueCharge N q a) β := by
  let y := fun j => if β j then (1:ℝ) else 0
  have hy (j) : 0 ≤ y j := by unfold y; split <;> norm_num
  calc
    _ ≤ ∑ i, q i * a i * ∑ j ∈ N i, y j := by
      refine sum_le_sum fun i _ => ?_
      unfold redCharge
      split
      next h =>
        obtain ⟨_,j,hj,hb,_⟩ := h
        have one : 1 ≤ ∑ j ∈ N i, y j := by
          simpa only [y,hb,↓reduceIte] using single_le_sum (fun k _ => hy k) hj
        rw [mul_comm (a i)]
        exact le_mul_of_one_le_right (mul_nonneg (hq i) (ha i)) one
      rw [zero_mul]
      exact mul_nonneg (mul_nonneg (hq i) (ha i)) (sum_nonneg fun j _ => hy j)
    _ = _ := by
      rw [transpose sym (fun i => q i*a i) y]
      simp only [y,mul_ite,mul_one,mul_zero,loss,blueCharge]

theorem blue_mean (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i)
    (rate : ∀ i, ∑ j ∈ N i, q j ≤ L) (hL : 0 ≤ L) (hs : ∑ i, q i * a i ≤ S) :
    ∑ i, blueCharge N q a i * q i ≤ L*S := by
  unfold blueCharge
  rw [← transpose sym (fun i => q i*a i) q]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hL)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm L]
  exact mul_le_mul_of_nonneg_left (rate i) (mul_nonneg (hq i) (ha i))

variable [DecidableEq I]

private theorem mix_prob (q : I → ℝ) (χ : I → Bool) (F : (I → Bool) → Prop) [DecidablePred F] :
    prob (law q) (univ.filter F) =
      ∑ β, law q β * prob (law q) (univ.filter fun α => F (mix χ α β)) := by
  let swap (z : (I → Bool) × (I → Bool)) := (mix χ z.1 z.2,mix χ z.2 z.1)
  have inv (z) : swap (swap z) = z := by
    ext i <;> cases h : χ i <;> simp [swap,mix,h]
  have eq (z : (I → Bool) × (I → Bool)) : law q z.1 * law q z.2 = law q (swap z).1 * law q (swap z).2 := by
    unfold law
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases h : χ i <;> simp [swap,mix,h,mul_comm]
  let g := fun ω => if F ω then (1:ℝ) else 0
  have h : ∑ z : (I → Bool) × (I → Bool), law q z.1 * law q z.2 * g (mix χ z.2 z.1) =
      ∑ z : (I → Bool) × (I → Bool), law q z.1 * law q z.2 * g z.2 := by
    refine Fintype.sum_equiv (⟨swap,swap,inv,inv⟩ : _ ≃ _) _ _ fun z => ?_
    exact congrArg (· * g (mix χ z.2 z.1)) (eq z)
  have aux : mean (law q) (fun β => mean (law q) (fun α => g (mix χ α β))) =
      mean (law q) g := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    rw [← one_mul (mean (law q) g),← law_sum q]
    conv_rhs =>
      unfold mean
      rw [sum_mul_sum]
    simp only [mean,mul_sum,mul_assoc] at h ⊢
    exact h
  simpa only [prob,mean,g,mul_ite,mul_one,mul_zero,sum_filter] using aux.symm

private theorem split_tail (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (cap : ∀ i, a i ≤ A) (hA : 0 ≤ A)
    (rate : ∀ i, ∑ j ∈ N i, q j ≤ L) (hL : 0 ≤ L)
    (hs : ∑ i, q i * a i ≤ S) (small : L*S ≤ r/32)
    (ht : 0 ≤ t) (ht₁ : t*A ≤ 1) (ht₂ : t*(L*A) ≤ 1) (χ : I → Bool) :
    prob (law q) (univ.filter fun ω => r/8 < splitCost N a ω χ) ≤
      exp (-(3-exp 1)*(r/4)*t/4) + exp (-(3-exp 1)*(r/8)*t/4) := by
  let H := univ.filter fun β => r/16 < loss (blueCharge N q a) β
  let F := fun β => univ.filter fun α => r/8 < splitCost N a (mix χ α β) χ
  let ε := exp (-(3-exp 1)*(r/4)*t/4)
  have blue : prob (law q) H ≤ exp (-(3-exp 1)*(r/8)*t/4) := by
    have b := blue_range hq ha cap hA rate
    have h := loss_bound (c:=r/8) hq hq' (fun i => (b i).1) ht
      (fun i => (mul_le_mul_of_nonneg_left (b i).2 ht).trans ht₂)
      ((blue_mean sym hq ha rate hL hs).trans (by linarith only [small]))
    rw [show r/8/2 = r/16 by ring] at h
    exact h
  have red (β) (hβ : β ∉ H) : prob (law q) (F β) ≤ ε := by
    have mean := (red_mean sym hq ha χ β).trans (le_of_not_gt
      (fun h => hβ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have b := red_range ha N χ β
    have h := loss_bound (c:=r/4) hq hq' (fun i => (b i).1) ht
      (fun i => (mul_le_mul_of_nonneg_left ((b i).2.trans (cap i)) ht).trans ht₁)
      (mean.trans (le_of_eq (by ring)))
    rw [show r/4/2 = r/8 by ring] at h
    unfold F
    simp only [split_eq]
    exact h
  rw [mix_prob q χ]
  calc
    _ ≤ ∑ β, law q β * (ε + if β ∈ H then 1 else 0) := by
      refine sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ?_ (law_nonneg hq hq' β)
      by_cases hb : β ∈ H
      · rw [ite_eq_left hb]
        have h₁ : prob (law q) (F β) ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ (F β))
            (fun ω _ _ => law_nonneg hq hq' ω)).trans_eq (law_sum q)
        exact h₁.trans (le_add_of_nonneg_left (exp_pos _).le)
      rw [ite_eq_right hb,add_zero]
      exact red β hb
    _ = ε + prob (law q) H := by
      simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,← sum_mul,law_sum,one_mul]
      rw [← sum_filter,filter_mem_eq_of_subset (subset_univ H)]
    _ ≤ _ := add_le_add_right blue _

/-- A finite rejection tail. The competition lists must be symmetric
and exclude the vertex itself. L bounds the sum of competing proposal
probabilities, A the largest charge, and S the expected total charge. -/
theorem rejection_tail (hne : ∀ i, i ∉ N i)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (cap : ∀ i, a i ≤ A) (hA : 0 ≤ A)
    (rate : ∀ i, ∑ j ∈ N i, q j ≤ L) (hL : 0 ≤ L)
    (hs : ∑ i, q i * a i ≤ S) (hr : 0 ≤ r) (small : L*S ≤ r/32)
    (ht : 0 ≤ t) (ht₁ : t*A ≤ 1) (ht₂ : t*(L*A) ≤ 1) :
    prob (law q) (univ.filter fun ω => r < rejectedCost N a ω) ≤
      7*(exp (-(3-exp 1)*(r/4)*t/4) + exp (-(3-exp 1)*(r/8)*t/4)) :=
  rejected_of_split hne ha (law_nonneg hq hq') hr
    (split_tail sym hq hq' ha cap hA rate hL hs small ht ht₁ ht₂)

end
end CliqueFreePacking.Drift
