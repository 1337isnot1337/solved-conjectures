import Conjectures.CostelloInterval

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def singleColor (f : Fin n → ℝ) (x : I → Fin n) := ∏ i, f (x i)

def other (f : Fin n → ℝ) (j : Fin n) := 1-f j

def bothAt (f : Fin n → ℝ) (x : I → Fin n) := singleColor f x + singleColor (other f) x

def injectiveCount (a : I → ℤ) (f : Fin n → ℝ) :=
  ∑ x ∈ (solutions a n).filter Function.Injective, bothAt f x

def weights (f : Fin n → ℝ) := ∀ j, 0 ≤ f j ∧ f j ≤ 1

theorem mixture {f p q : Fin n → ℝ} {w : ℝ} (v : Fin n)
    (hf : ∀ j, f j = w*p j+(1-w)*q j)
    (he : ∀ j, j ≠ v → p j = f j ∧ q j = f j)
    {x : I → Fin n} (hx : Function.Injective x) :
    singleColor f x = w*singleColor p x + (1-w)*singleColor q x := by
  by_cases h : ∃ i, x i = v
  · obtain ⟨i,rfl⟩ := h
    have hp : (∏ k ∈ univ.erase i, p (x k)) = ∏ k ∈ univ.erase i, f (x k) :=
      prod_congr rfl fun k hk => (he _ (hx.ne (mem_erase.mp hk).1)).1
    have hq : (∏ k ∈ univ.erase i, q (x k)) = ∏ k ∈ univ.erase i, f (x k) :=
      prod_congr rfl fun k hk => (he _ (hx.ne (mem_erase.mp hk).1)).2
    unfold singleColor
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun k => p (x k)) (mem_univ i),
      ← mul_prod_erase _ (fun k => q (x k)) (mem_univ i),hp,hq,hf]
    ring
  · push Not at h
    have hp : singleColor p x = singleColor f x := prod_congr rfl fun k _ => (he _ (h k)).1
    have hq : singleColor q x = singleColor f x := prod_congr rfl fun k _ => (he _ (h k)).2
    rw [hp,hq];ring

theorem both_mix {f p q : Fin n → ℝ} {w : ℝ} (v : Fin n)
    (hf : ∀ j, f j = w*p j+(1-w)*q j)
    (he : ∀ j, j ≠ v → p j = f j ∧ q j = f j)
    {x : I → Fin n} (hx : Function.Injective x) :
    bothAt f x = w*bothAt p x + (1-w)*bothAt q x := by
  have hf' (j) : other f j = w*other p j+(1-w)*other q j := by
    unfold other;rw [hf];ring
  have he' (j) (hj : j ≠ v) : other p j = other f j ∧ other q j = other f j := by
    simp [other,(he j hj).1,(he j hj).2]
  unfold bothAt
  rw [mixture v hf he hx,mixture v hf' he' hx];ring

theorem round_choice (a : I → ℤ) {f : Fin n → ℝ} (hf : weights f) (v : Fin n) :
    ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ injectiveCount a (Function.update f v u) ≤ injectiveCount a f := by
  let p := Function.update f v 1
  let q := Function.update f v 0
  have h (j) : f j = f v*p j+(1-f v)*q j := by
    by_cases hj : j = v
    · simp [p,q,hj]
    · simp [p,q,hj];ring
  have he (j) (hj : j ≠ v) : p j = f j ∧ q j = f j := by simp [p,q,hj]
  have hh : injectiveCount a f = f v*injectiveCount a p+(1-f v)*injectiveCount a q := by
    rw [injectiveCount,injectiveCount,injectiveCount,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ hx => both_mix v h he (mem_filter.mp hx).2
  rcases le_total (injectiveCount a p) (injectiveCount a q) with ht|ht
  · exact ⟨1,.inr rfl,by rw [hh];linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (hf v).2)]⟩
  · exact ⟨0,.inl rfl,by rw [hh];linarith [mul_le_mul_of_nonneg_left ht (hf v).1]⟩

end
end Costello
