import Conjectures.CompoundTraceMass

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

def totalPolynomial (E : I → I → ℝ) (t offset : ℕ) : Polynomial ℝ :=
  ∑ k : Degree I, Polynomial.monomial (offset+k.val) (totals E t k)

theorem total_coeff (E : I → I → ℝ) (t offset : ℕ) (k : Degree I) :
    (totalPolynomial E t offset).coeff (offset + k.val) = totals E t k := by
  rw [totalPolynomial,Polynomial.finsetSum_coeff,sum_eq_single k]
  · exact Polynomial.coeff_monomial_same _ _
  · intro l _ hl
    rw [Polynomial.coeff_monomial,ite_eq_right]
    exact fun he => hl (Fin.ext (Nat.add_left_cancel he))
  exact fun h => False.elim (h (mem_univ k))

theorem with_layers {F : J → J → ℝ} {u v : I ↪ J}
    (he : transfer F u v = allDegrees E ^ t) :
    series F (boundary u) (boundary v) univ univ =
      totalPolynomial E t (Fintype.card J - Fintype.card I) := by
  apply Polynomial.funext
  intro z
  rw [activity,he,totalPolynomial,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  exact split_totals E t (fun k => z ^ (Fintype.card J - Fintype.card I + k.val))

def LogConcave {n : ℕ} (f : Fin (n+1) → ℝ) :=
  ∀ i j : Fin n, i ≤ j → f j.succ * f i.castSucc ≤ f i.succ * f j.castSucc

theorem log_totals (hE : Positive E) (ht : 0 < t) : LogConcave (totals E t) := by
  obtain ⟨J,s,d,F,u,v,_,hF,he⟩ := layers ht E
  have h := matching (hF.pos hE) (boundary_nn u) (boundary_nn v) univ univ
  let offset := Fintype.card J - Fintype.card I
  have eq (k : Degree I) :
      counts F (boundary u) (boundary v) univ univ (offset+k.val) = totals E t k := by
    rw [counts,with_layers he]
    exact total_coeff E t offset k
  intro i j hij
  rw [← eq j.succ,← eq i.castSucc,← eq i.succ,← eq j.castSucc]
  exact h (offset+i.val) (offset+j.val) (Nat.add_le_add_left hij _)

end
end CompoundTrace
