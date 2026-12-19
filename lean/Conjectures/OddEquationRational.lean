import Conjectures.OddEquationCore

/-! Keep rationality of the endpoints and jump heights explicit. -/
namespace OddEquation
open Finset
noncomputable section

def Q (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

namespace Q
variable {x y : ℝ}

theorem nat (n : ℕ) : Q n := ⟨n,by simp⟩
theorem int (n : ℤ) : Q n := ⟨n,by simp⟩
theorem one : Q 1 := ⟨1,by simp⟩
theorem zero : Q 0 := ⟨0,by simp⟩

theorem add (h : Q x) (k : Q y) : Q (x+y) := by
  obtain ⟨p,rfl⟩ := h;obtain ⟨q,rfl⟩ := k; exact ⟨p+q,by simp⟩

theorem sub (h : Q x) (k : Q y) : Q (x-y) := by
  obtain ⟨p,rfl⟩ := h;obtain ⟨q,rfl⟩ := k; exact ⟨p-q,by simp⟩

theorem neg (h : Q x) : Q (-x) := by
  obtain ⟨p,rfl⟩ := h; exact ⟨-p,by simp⟩

theorem mul (h : Q x) (k : Q y) : Q (x*y) := by
  obtain ⟨p,rfl⟩ := h;obtain ⟨q,rfl⟩ := k; exact ⟨p*q,by simp⟩

theorem div (h : Q x) (k : Q y) : Q (x/y) := by
  obtain ⟨p,rfl⟩ := h;obtain ⟨q,rfl⟩ := k; exact ⟨p/q,by simp⟩

theorem inv (h : Q x) : Q (x⁻¹) := by simpa only [one_div] using one.div h

theorem pow (h : Q x) (n : ℕ) : Q (x^n) := by
  obtain ⟨p,rfl⟩ := h; exact ⟨p^n,by simp⟩

theorem abs (h : Q x) : Q |x| := by
  rw [abs_eq_max_neg]; exact (max_choice _ _).elim (fun he => he.symm ▸ h) (fun he => he.symm ▸ h.neg)

theorem ite {p : Prop} [Decidable p] (h : Q x) (k : Q y) : Q (if p then x else y) := by
  split <;> assumption

theorem sum {I : Type} {s : Finset I} {f : I → ℝ} (h : ∀ i, Q (f i)) : Q (∑ i ∈ s, f i) := by
  choose q hq using h
  exact ⟨∑ i ∈ s, q i, by simp [Rat.cast_sum,hq]⟩

theorem prod {I : Type} {s : Finset I} {f : I → ℝ} (h : ∀ i, Q (f i)) : Q (∏ i ∈ s, f i) := by
  choose q hq using h
  exact ⟨∏ i ∈ s, q i, by simp [Rat.cast_prod,hq]⟩

end Q
end
end OddEquation
