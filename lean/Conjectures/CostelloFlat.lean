import Conjectures.CostelloRich

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def Flat (a : I → ℤ) (k : ℕ) := ∀ {n : ℕ} (f : Fin n → ℝ),
  (∀ j, f j * f j = f j) → OddEquation.count a f = (∑ j, f j)^k

theorem zero_flat (h : ∀ i, a i = 0) : Flat a (Fintype.card I) := by
  intro n f _
  have hp := Fintype.prod_sum (fun (_ : I) (j : Fin n) => f j)
  simpa [OddEquation.count,OddEquation.value,h] using hp.symm

def duplicate {i j : I} (h : j ≠ i) (x : {l : I // l ≠ i} → Fin n) (l : I) :=
  if hl : l ≠ i then x ⟨l,hl⟩ else x ⟨j,h⟩

omit [Fintype I] in
theorem duplicate_inj {i j : I} (h : j ≠ i) :
    Function.Injective (duplicate (n:=n) h) := by
  intro x y he
  funext l
  simpa [duplicate,l.property] using congrFun he l.val

theorem flat_duplicate {i j : I} (h : j ≠ i)
    (hh : ∀ {n} (x : I → Fin n), OddEquation.value a x = 0 ↔ x i = x j) :
    Flat a (Fintype.card {l : I // l ≠ i}) := by
  intro n f hf
  have he : (∑ t, f t) ^ Fintype.card {l : I // l ≠ i} =
      ∑ x : {l : I // l ≠ i} → Fin n, ∏ l, f (x l) := by
    simpa using Fintype.prod_sum (fun (_ : {l : I // l ≠ i}) (t : Fin n) => f t)
  rw [he]
  symm
  refine Fintype.sum_of_injective _ (duplicate_inj h) _ _ ?_ ?_
  · intro x hx
    apply ite_eq_right
    rw [hh]
    intro h'
    apply hx
    refine ⟨fun l => x l.val,?_⟩
    funext l
    by_cases hl : l = i
    · subst l;simpa [duplicate] using h'.symm
    · simp [duplicate,hl]
  · intro x
    rw [ite_eq_left ((hh _).mpr (by simp [duplicate,h]))]
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have hj := mem_erase.mpr ⟨h,mem_univ j⟩
    rw [← mul_prod_erase _ _ hj,← mul_assoc]
    have hsame : duplicate h x i = duplicate h x j := by simp [duplicate,h]
    rw [hsame,hf,mul_prod_erase _ (fun l => f (duplicate h x l)) hj,prod_subtype (p:=fun l => l ≠ i) _ (fun l => by simp)]
    exact prod_congr rfl fun l _ => by simp [duplicate,l.property]

end
end Costello
