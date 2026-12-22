import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent bits

Expectations of functions of finitely many independent bits, written as finite
sums. `mix B x y` takes the coordinates in `B` from `x` and the others from `y`.
-/

namespace LocRam

open Finset

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The weight of a vector of independent bits, where bit `k` is true with
probability `p k`. -/
def wt (p : K → ℝ) (x : K → Bool) : ℝ := ∏ k, if x k then p k else 1-p k

/-- The expectation of a function of independent bits. -/
def ex (p : K → ℝ) (f : (K → Bool) → ℝ) : ℝ := ∑ x, wt p x*f x

/-- The bits of `x` on `B` and those of `y` elsewhere. -/
def mix (B : Finset K) (x y : K → Bool) : K → Bool := fun k => if k ∈ B then x k else y k

variable {p : K → ℝ}

omit [DecidableEq K] in
theorem wt_nonneg (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (x : K → Bool) : 0 ≤ wt p x :=
  prod_nonneg fun k _ => by split; exacts [h0 k, sub_nonneg.mpr (h1 k)]

/-- Expectations of products of functions of single bits. -/
theorem ex_prod (φ : K → Bool → ℝ) :
    ex p (fun x => ∏ k, φ k (x k)) = ∏ k, (p k*φ k true+(1-p k)*φ k false) := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset Bool))
    (fun k b => (if b then p k else 1-p k)*φ k b)
  rw [Fintype.piFinset_univ] at h
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  rw [h, ex]
  exact sum_congr rfl fun x _ => by rw [wt, ← prod_mul_distrib]

theorem sum_wt : ∑ x, wt p x = 1 := by
  have h := ex_prod (p := p) fun _ _ => 1
  simpa [ex] using h

theorem ex_const (c : ℝ) : ex p (fun _ => c) = c := by
  rw [ex, ← sum_mul, sum_wt, one_mul]

theorem ex_add (f g : (K → Bool) → ℝ) : ex p (fun x => f x+g x) = ex p f+ex p g := by
  simp only [ex, mul_add, sum_add_distrib]

theorem ex_sub (f g : (K → Bool) → ℝ) : ex p (fun x => f x-g x) = ex p f-ex p g := by
  simp only [ex, mul_sub, sum_sub_distrib]

theorem ex_mul_left (c : ℝ) (f : (K → Bool) → ℝ) : ex p (fun x => c*f x) = c*ex p f := by
  simp only [ex, mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem ex_mul_right (c : ℝ) (f : (K → Bool) → ℝ) : ex p (fun x => f x*c) = ex p f*c := by
  simp only [ex, sum_mul]; exact sum_congr rfl fun x _ => by ring

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → (K → Bool) → ℝ) :
    ex p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ex p (f i) := by
  simp only [ex, mul_sum]; exact sum_comm

theorem ex_mono (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {f g : (K → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : ex p f ≤ ex p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (wt_nonneg h0 h1 x)

theorem ex_nonneg (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {f : (K → Bool) → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ ex p f := by
  simpa using ex_const (p := p) 0 ▸ ex_mono h0 h1 (f := fun _ => 0) h

theorem exists_lt_of_ex (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {f : (K → Bool) → ℝ} {c : ℝ}
    (h : ex p f < c) : ∃ x, f x < c := by
  by_contra! hc
  exact h.not_ge ((ex_const (p := p) c).symm.le.trans (ex_mono h0 h1 hc))

theorem wt_mix (B : Finset K) (x y : K → Bool) :
    wt p (mix B x y)*wt p (mix B y x) = wt p x*wt p y := by
  simp only [wt, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases h : k ∈ B <;> simp only [mix, h, ite_true, ite_false]
  exact mul_comm _ _

/-- Resampling the bits in `B` does not change an expectation. -/
theorem resample (B : Finset K) (f : (K → Bool) → ℝ) :
    ex p f = ex p fun y => ex p fun x => f (mix B x y) := by
  let e : (K → Bool) × (K → Bool) ≃ (K → Bool) × (K → Bool) :=
    { toFun := fun a => (mix B a.1 a.2, mix B a.2 a.1)
      invFun := fun a => (mix B a.1 a.2, mix B a.2 a.1)
      left_inv := fun a => by
        ext k <;> by_cases h : k ∈ B <;> simp [mix, h]
      right_inv := fun a => by
        ext k <;> by_cases h : k ∈ B <;> simp [mix, h] }
  have h1 : ex p f = ∑ a : (K → Bool) × (K → Bool), wt p a.1*wt p a.2*f a.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    change _ = ∑ y, wt p x*wt p y*f x
    rw [← sum_mul, ← mul_sum, sum_wt, mul_one]
  rw [h1, ← e.sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  change _ = wt p y*∑ x, wt p x*f (mix B x y)
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change wt p (mix B x y)*wt p (mix B y x)*f (mix B x y) = _
  rw [wt_mix]; ring

/-- Functions of disjoint sets of bits are independent. -/
theorem ex_mul_of_disjoint (B : Finset K) {f g : (K → Bool) → ℝ}
    (hf : ∀ x y, f (mix B x y) = f x) (hg : ∀ x y, g (mix B x y) = g y) :
    ex p (fun x => f x*g x) = ex p f*ex p g := by
  rw [resample B]
  simp only [hf, hg, ex_mul_right]
  exact ex_mul_left _ _

/-- A product of functions of pairwise disjoint sets of bits. -/
theorem ex_prod_blocks {ι : Type*} [DecidableEq ι] (s : Finset ι) (B : ι → Finset K)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) (f : ι → (K → Bool) → ℝ)
    (hf : ∀ i ∈ s, ∀ x y, (∀ k ∈ B i, x k = y k) → f i x = f i y) :
    ex p (fun x => ∏ i ∈ s, f i x) = ∏ i ∈ s, ex p (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ex_const (p := p) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [ex_mul_of_disjoint (B a), ih]
    · exact fun i hi j hj => hB i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    · exact fun i hi => hf i (mem_insert_of_mem hi)
    · exact fun x y => hf a (mem_insert_self _ _) _ _ fun k hk => by simp [mix, hk]
    · refine fun x y => prod_congr rfl fun i hi => hf i (mem_insert_of_mem hi) _ _ fun k hk => ?_
      have := disjoint_left.mp (hB i (mem_insert_of_mem hi) a (mem_insert_self _ _)
        (fun h => ha (h ▸ hi))) hk
      simp [mix, this]

/-- The probability that the bits in `Z` take prescribed values. -/
theorem ex_cylinder (Z : Finset K) (v : K → Bool) :
    ex p (fun x => if ∀ k ∈ Z, x k = v k then 1 else 0) =
      ∏ k ∈ Z, if v k then p k else 1-p k := by
  have h := ex_prod (p := p) fun k b => if k ∈ Z then (if b = v k then (1:ℝ) else 0) else 1
  have h2 : ∀ x : K → Bool, (∏ k, if k ∈ Z then (if x k = v k then (1:ℝ) else 0) else 1) =
      if ∀ k ∈ Z, x k = v k then 1 else 0 := fun x => by
    rw [prod_ite_mem, univ_inter, prod_ite_zero]; simp
  simp only [h2] at h
  rw [h, ← prod_subset (subset_univ Z)]
  · refine prod_congr rfl fun k hk => ?_
    cases hv : v k <;> simp [hk]
  · intro k _ hk; simp [hk]

/-- Increasing and decreasing functions of the bits are negatively correlated. -/
theorem harris (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {f g : (K → Bool) → ℝ}
    (f0 : ∀ x, 0 ≤ f x) (hf : Monotone f) (g1 : ∀ x, g x ≤ 1)
    (hg : Antitone g) : ex p (fun x => f x*g x) ≤ ex p f*ex p g := by
  have h := fkg (μ := wt p) (f := f) (g := fun x => 1-g x) (fun x => wt_nonneg h0 h1 x) f0
    (fun x => sub_nonneg.mpr (g1 x)) hf (fun x y hxy => sub_le_sub_left (hg hxy) 1) fun x y => by
      simp only [wt, ← prod_mul_distrib]
      refine (prod_congr rfl fun k _ => ?_).le
      cases hx : x k <;> cases hy : y k <;> simp [hx, hy, mul_comm]
  rw [sum_wt, one_mul] at h
  change ex p f*ex p (fun x => 1-g x) ≤ ex p (fun x => f x*(1-g x)) at h
  rw [ex_sub, ex_const] at h
  simp only [mul_sub, mul_one] at h
  rw [ex_sub] at h
  linarith

end LocRam
