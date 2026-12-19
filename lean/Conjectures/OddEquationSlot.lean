import Conjectures.OddEquationFace

/-! A coordinate in the volume formula can select an endpoint or a bump. -/
namespace OddEquation
open Finset
noncomputable section

abbrev Slot (Γ : Type) := Bool ⊕ Γ
variable {Γ I : Type} [Fintype I]

def base (z : Γ → ℝ) : Slot Γ → ℝ
  | .inl b => if b then 1 else 0
  | .inr j => z j

def marked : Slot Γ → Bool
  | .inl _ => false
  | .inr _ => true

def marks (s : I → Slot Γ) := univ.filter fun i => marked (s i)
@[simp] theorem mem_marks {s : I → Slot Γ} {i : I} :
    i ∈ marks s ↔ marked (s i) = true := by simp [marks]

def score (a : I → ℤ) (s : I → Slot Γ) (z : Γ → ℝ) : ℝ := form a (base z ∘ s)

theorem base_blend (x y : Γ → ℝ) (t : ℝ) (u : Slot Γ) :
    base (blend x y t) u = base x u + t*(base y u-base x u) := by
  cases u <;> simp [base,blend]

theorem score_blend (a : I → ℤ) (s : I → Slot Γ) (x y : Γ → ℝ) (t : ℝ) :
    score a s (blend x y t) = score a s x + t*(score a s y-score a s x) := by
  have h : base (blend x y t) ∘ s = blend (base x ∘ s) (base y ∘ s) t :=
    funext fun i => base_blend _ _ _ _
  rw [score,h,form_blend]
  rfl

variable [DecidableEq Γ]

def grouped (a : I → ℤ) (s : I → Slot Γ) (j : Γ) : ℝ :=
  ∑ i, if s i = .inr j then (a i:ℝ) else 0

theorem occurs {a : I → ℤ} {s : I → Slot Γ} {j : Γ} (h : grouped a s j ≠ 0) :
    ∃ i, s i = .inr j := by
  by_contra! hn
  exact h (sum_eq_zero fun i _ => ite_eq_right (hn i))

theorem group_at {a : I → ℤ} {s : I → Slot Γ} {i : I} {j : Γ} (h : s i = .inr j)
    (hinj : Set.InjOn s ↑(marks s)) : grouped a s j = a i := by
  unfold grouped
  rw [Fintype.sum_eq_single i]
  · rw [ite_eq_left h]
  · exact fun k hk => ite_eq_right fun he => hk (hinj
      (mem_marks.mpr (by rw [he];rfl)) (mem_marks.mpr (by rw [h];rfl)) (he.trans h.symm))

variable [Fintype Γ]

theorem score_group (a : I → ℤ) (s : I → Slot Γ) (z : Γ → ℝ) :
    score a s z = score a s 0 + ∑ j, grouped a s j * z j := by
  simp only [score,form,grouped,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i =>
    (if s i = Sum.inr j then (a i:ℝ) else 0) * z j),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  cases s i <;> simp [base,ite_mul]

theorem score_constant {a : I → ℤ} {s : I → Slot Γ} (h : ∀ j, grouped a s j = 0)
    {z : Γ → ℝ} (hz : score a s z = 0) (y : Γ → ℝ) : score a s y = 0 := by
  rw [score_group] at hz ⊢
  simpa only [h,zero_mul] using hz

end
end OddEquation
