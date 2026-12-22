import Conjectures.OddEquationCore

/-! One power of saving, including uniform versions with a parameter. -/
namespace OddEquation
open Finset
noncomputable section

def Lead (d : ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |f n - a*n^d| * n ≤ C*n^d

namespace Lead
variable {d e : ℕ} {f g : ℕ → ℝ} {a b : ℝ}

theorem bound (h : Lead d f a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |f n| ≤ C*n^d := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C + |a|,by positivity,fun n hn => ?_⟩
  have h₁ := (le_mul_of_one_le_right (abs_nonneg _) (show (1:ℝ) ≤ n by exact_mod_cast hn)).trans
    (h n hn)
  calc
    _ ≤ |f n - a*n^d| + |a*n^d| := by simpa using abs_sub_le (f n) (a*n^d) 0
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n^d by positivity),add_mul]; gcongr

theorem const (a : ℝ) : Lead 0 (fun _ => a) a :=
  ⟨0,le_rfl,fun n _ => by simp⟩

theorem zero (d : ℕ) : Lead d (fun _ => 0) 0 :=
  ⟨0,le_rfl,fun n _ => by simp⟩

theorem linear {C : ℝ} (hc : 0 ≤ C) (h : ∀ n : ℕ, |f n - a*n| ≤ C) : Lead 1 f a :=
  ⟨C,hc,fun n _ => by rw [pow_one]; exact mul_le_mul_of_nonneg_right (h n) (by positivity)⟩

theorem add (hx : Lead d f a) (hy : Lead d g b) : Lead d (fun n => f n + g n) (a+b) := by
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,k⟩ := hy
  refine ⟨C+D,by positivity,fun n hn => ?_⟩
  rw [add_mul,add_sub_add_comm,add_mul C]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
    (by rw [add_mul]; exact add_le_add (h n hn) (k n hn))

theorem smul (hx : Lead d f a) (r : ℝ) : Lead d (fun n => r*f n) (r*a) := by
  obtain ⟨C,hC,h⟩ := hx
  refine ⟨|r| * C,by positivity,fun n hn => ?_⟩
  rw [mul_assoc r,← mul_sub,abs_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)

theorem mul (hx : Lead d f a) (hy : Lead e g b) :
    Lead (d+e) (fun n => f n * g n) (a*b) := by
  obtain ⟨B,hB,hf⟩ := hx.bound
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,k⟩ := hy
  refine ⟨B*D+|b| * C,by positivity,fun n hn => ?_⟩
  rw [pow_add, show f n * g n - a*b*((n:ℝ)^d*n^e) =
    f n*(g n-b*n^e) + b*n^e*(f n-a*n^d) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  rw [add_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n^e by positivity)]
  calc
    _ = |f n| * (|g n-b*n^e| * n) + (|b| * n^e)*(|f n-a*n^d| * n) := by ring
    _ ≤ B*n^d*(D*n^e) + (|b| * n^e)*(C*n^d) := by
      exact add_le_add (mul_le_mul (hf n hn) (k n hn) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (h n hn) (by positivity))
    _ = _ := by ring

theorem sum {J : Type} (s : Finset J) {f : J → ℕ → ℝ} {a : J → ℝ}
    (h : ∀ i, Lead d (f i) (a i)) :
    Lead d (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero d
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {J : Type} (s : Finset J) {f : J → ℕ → ℝ} {a : J → ℝ}
    (h : ∀ i, Lead 1 (f i) (a i)) :
    Lead s.card (fun n => ∏ i ∈ s, f i n) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,add_comm s.card]
    exact (h i).mul ih

end Lead
end
end OddEquation
