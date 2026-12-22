import Conjectures.CompoundTraceActivity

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

omit [DecidableEq J] [Fintype J] in
theorem Split.pow (h : Split p A) (t : ℕ) : Split p (A ^ t) := by
  induction t with
  | zero =>
    intro i j hij
    simp [ne_of_apply_ne p hij]
  | succ t ih =>
    intro i j hij
    rw [pow_succ,Matrix.mul_apply]
    refine sum_eq_zero fun l _ => ?_
    by_cases he : p i = p l
    · rw [h l j (he ▸ hij),mul_zero]
    rw [ih i l he,zero_mul]

def mass (A : Matrix I I ℝ) := ∑ i, ∑ j, A i j

omit [DecidableEq I] in
theorem split_sum (h : Split p A) (f : J → ℝ) :
    (∑ i, (∑ j, A i j) * f (p i)) = ∑ q, mass (cut p q A) * f q := by
  have he := (Equiv.sigmaFiberEquiv p).sum_comp (fun i => (∑ j, A i j) * f (p i))
  rw [Fintype.sum_sigma] at he
  rw [← he]
  refine sum_congr rfl fun q _ => ?_
  rw [mass,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, A i.val j) * f (p i.val) = _
  rw [i.property]
  congr 1
  symm
  refine Fintype.sum_of_injective (Subtype.val : Slice p q → I) Subtype.val_injective _ _
    (fun k hk => ?_) (fun _ => rfl)
  exact h i.val k (fun e => hk ⟨⟨k,e.symm.trans i.property⟩,rfl⟩)

def totals (E : I → I → ℝ) (t : ℕ) (k : Degree I) := mass (compound E k ^ t)

theorem split_totals (E : I → I → ℝ) (t : ℕ) (f : Degree I → ℝ) :
    (∑ X, (∑ Y, (allDegrees E ^ t) X Y) * f (degree X)) =
      ∑ k, totals E t k * f k := by
  rw [split_sum ((separated E).pow t)]
  simp only [totals,compound,cut_pow (separated E)]

end
end CompoundTrace
