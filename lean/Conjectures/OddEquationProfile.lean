import Conjectures.OddEquationCalibration

/-! Endpoint and bump weights. Each block has one distinguished negative sign. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} (E : B → Law) (θ : B → ℝ)

def front : Slot (Center E) → ℝ
  | .inl b => -bit b
  | .inr j => (E j.1).eps j.2 * θ j.1

variable {E} {e : Law} {s : Choice E e} {c : B}

theorem front_neg (v : Slot (Center E)) :
    front E (-θ) v = (if marked v then (-1:ℝ) else 1) * front E θ v := by
  cases v <;> simp [front,marked]

def scaleProd (s : Choice E e) := ∏ i, front E θ (s i)

theorem scale_flip (s : Choice E e) :
    scaleProd (-θ) s = (-1:ℝ)^(marks s).card * scaleProd θ s := by
  simp only [scaleProd,front_neg,prod_mul_distrib]
  congr 1
  rw [← prod_filter,prod_const]
  rfl

theorem scale_zero (hs : (marks s).Nonempty) : scaleProd (0:B → ℝ) s = 0 := by
  obtain ⟨i,hi⟩ := hs
  refine prod_eq_zero (mem_univ i) ?_
  have hh := mem_marks.mp hi
  cases h : s i with
  | inl b => rw [h] at hh; contradiction
  | inr v => simp [front]

theorem scale_empty (hs : ¬(marks s).Nonempty) : scaleProd θ s = scaleProd (0:B → ℝ) s := by
  unfold scaleProd
  apply prod_congr rfl
  intro i _
  cases h : s i with
  | inl b => rfl
  | inr v => exact (hs ⟨i,mem_marks.mpr (by rw [h];rfl)⟩).elim

theorem scale_short {D : ℕ} (hθ : ∀ c, (E c).d < D → θ c = 0)
    (hp : scaleProd θ s ≠ 0) {j : (E c).Label} {i : e.I} (hi : s i = .inr ⟨c,j⟩) :
    D ≤ (E c).d := by
  by_contra! h
  exact hp (prod_eq_zero (mem_univ i) (by rw [hi];simp [front,hθ c h]))

theorem scale_matched (p : Match (e:=e) s c) : scaleProd θ s = θ c ^ e.d := by
  rw [scaleProd,← mul_prod_erase _ _ (mem_univ p.m),p.top,
    ← p.image_eq,prod_image p.inj.injOn]
  simp only [p.assign,front,bit_true,prod_mul_distrib,prod_const,card_univ,Law.label_card,
    Law.eps_prod,p.toSelection.same_degree,neg_one_mul,neg_neg]

end
end OddEquation
