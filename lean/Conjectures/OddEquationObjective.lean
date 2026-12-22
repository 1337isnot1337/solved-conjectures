import Conjectures.OddEquationWeights

namespace OddEquation
open Finset
noncomputable section

variable {r n : ℕ} {I : Type} [Fintype I]

/-- Changing one coordinate preserves the weighted average and costs at
most `D` in either direction. -/
structure Test (r n : ℕ) (D : ℝ) where
  f : Paint r n → ℝ
  average : ∀ {p : Paint r n}, Distribution p → ∀ j,
    ∑ d, p d j * f (pin p j d) = f p
  change : ∀ {p q : Paint r n}, Distribution p → Distribution q →
    ∀ {j : Fin n}, Off j p q → |f p - f q| ≤ D

namespace Test
variable {D : I → ℝ} (F : ∀ i, Test r n (D i))

def square (p q : Paint r n) := ∑ i, ((F i).f q - (F i).f p)^2

def linear (p q : Paint r n) (j : Fin n) (d : Fin r) := ∑ i,
  ((F i).f q - (F i).f p) * ((F i).f (pin q j d) - (F i).f q)

theorem zero (p : Paint r n) {q : Paint r n} (hq : Distribution q) (j : Fin n) :
    ∑ d, q d j * linear F p q j d = 0 := by
  simp only [linear,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp_rw [mul_left_comm (q _ j) ((F i).f q - (F i).f p),← mul_sum, mul_sub]
  rw [sum_sub_distrib,(F i).average hq,hq.average_const,sub_self,mul_zero]

theorem descent (p : Paint r n) {q : Paint r n} (hq : Distribution q) (j : Fin n) :
    ∃ d, linear F p q j d ≤ 0 := by
  by_contra! h
  have he : ∃ d, 0 < q d j := by
    by_contra! hh
    have hu : (∑ d, q d j) ≤ 0 := sum_nonpos fun d _ => hh d
    rw [hq.total] at hu
    exact one_pos.not_ge hu
  obtain ⟨d,hd⟩ := he
  exact (ne_of_gt (sum_pos' (s:=univ) (f:=fun c => q c j * linear F p q j c)
    (fun c _ => mul_nonneg (hq.positive c j) (h c).le)
    ⟨d,mem_univ _,mul_pos hd (h d)⟩)) (zero F p hq j)

theorem step (p : Paint r n) {q : Paint r n} (hq : Distribution q) (j : Fin n) :
    ∃ d, square F p (pin q j d) ≤ square F p q + ∑ i, D i ^ 2 := by
  obtain ⟨d,hd⟩ := descent F p hq j
  refine ⟨d,?_⟩
  apply le_trans _ (show square F p q + (∑ i, D i ^ 2) + 2*linear F p q j d ≤
    square F p q + ∑ i, D i ^ 2 from by linarith)
  rw [square,square,linear,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh := (F i).change (hq.pin j d) hq (pin_off _ _ _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  linarith
end Test

end
end OddEquation
