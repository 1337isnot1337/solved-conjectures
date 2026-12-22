import Conjectures.CompoundTraceUniform

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}

variable {p : I → J} {q : J}


abbrev Slice (p : I → J) (q : J) := {i : I // p i = q}

def cut (p : I → J) (q : J) (A : Matrix I I ℝ) : Matrix (Slice p q) (Slice p q) ℝ :=
  A.submatrix Subtype.val Subtype.val

def Split (p : I → J) (A : Matrix I I ℝ) := ∀ i j, p i ≠ p j → A i j = 0

omit [DecidableEq I] [Fintype J] in
theorem cut_product (h : Split p A) (q : J) (B : Matrix I I ℝ) :
    cut p q (A*B) = cut p q A * cut p q B := by
  ext i j
  rw [Matrix.mul_apply]
  change (A*B) i.val j.val = _
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Subtype.val : Slice p q → I) Subtype.val_injective _ _
    (fun k hk => ?_) (fun _ => rfl)
  rw [h i.val k,zero_mul]
  exact fun he => hk ⟨⟨k,he.symm.trans i.property⟩,rfl⟩

omit [Fintype J] in
theorem cut_pow (h : Split p A) (q : J) (t : ℕ) :
    cut p q (A^t) = cut p q A ^ t := by
  induction t with
  | zero =>
    ext i j
    simp [cut,Matrix.one_apply,Subtype.val_inj]
  | succ t ih =>
    rw [pow_succ',pow_succ',cut_product h,ih]

theorem trace_split (h : Split p A) (t : ℕ) :
    (A^t).trace = ∑ q, (cut p q A ^ t).trace := by
  simp only [← cut_pow h]
  have he := (Equiv.sigmaFiberEquiv p).sum_comp (fun i => (A^t) i i)
  rw [Fintype.sum_sigma] at he
  exact he.symm

omit [DecidableEq I] [Fintype J] in
theorem cut_vector (h : Split p A) (w : I → ℂ) (i : Slice p q) :
    (∑ j : Slice p q, (cut p q A i j : ℂ) * w j.val) =
      ∑ k, (A i.val k : ℂ) * w k := by
  refine Fintype.sum_of_injective (Subtype.val : Slice p q → I) Subtype.val_injective _ _
    (fun k hk => ?_) (fun _ => rfl)
  rw [h i.val k,Complex.ofReal_zero,zero_mul]
  exact fun he => hk ⟨⟨k,he.symm.trans i.property⟩,rfl⟩

end
end CompoundTrace
