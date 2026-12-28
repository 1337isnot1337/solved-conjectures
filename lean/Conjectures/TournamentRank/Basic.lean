import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Matrices whose off-diagonal entries are endpoint labels: definition and rank tools

`Admissible a M` is the class of matrices in Open Problem 16 of Balachandran, Mathew and Mishra.
The lemma `rank_lift_le` is the only tool for bounding ranks from above: pulling a matrix back along
two maps and multiplying the rows and columns by scalars does not increase the rank.
-/

open Matrix

namespace TournamentRank

/-- `M` is symmetric with zero diagonal, and each entry `M i j` with `i ≠ j` is one of the two
labels `a i`, `a j`. -/
structure Admissible {ι : Type*} (a : ι → ℝ) (M : Matrix ι ι ℝ) : Prop where
  symm : M.IsSymm
  diag : ∀ i, M i i = 0
  entry : ∀ i j, i ≠ j → M i j = a i ∨ M i j = a j

theorem Admissible.submatrix {ι κ : Type*} {a : ι → ℝ} {M : Matrix ι ι ℝ} (h : Admissible a M)
    {f : κ → ι} (hf : Function.Injective f) :
    Admissible (fun i => a (f i)) (M.submatrix f f) where
  symm := h.symm.submatrix f
  diag i := h.diag (f i)
  entry i j hij := h.entry (f i) (f j) (hf.ne hij)

section Rank

variable {ι κ : Type*} [Fintype κ]

theorem rank_add_le (A B : Matrix ι κ ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (?_ : _ ≤ A.mulVecLin.range ⊔ B.mulVecLin.range)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

theorem rank_lift_le {V W : Type*} [Fintype V] [Fintype W]
    (X : Matrix V W ℝ) (f : ι → V) (g : κ → W) (c : ι → ℝ) (d : κ → ℝ) :
    (of fun u v => c u * X (f u) (g v) * d v : Matrix ι κ ℝ).rank ≤ X.rank := by
  classical
  have h : (of fun u v => c u * X (f u) (g v) * d v : Matrix ι κ ℝ) =
      (of fun u w => if f u = w then c u else 0 : Matrix ι V ℝ) * X *
        (of fun w v => if g v = w then d v else 0 : Matrix W κ ℝ) := by
    ext u v
    simp [Matrix.mul_apply]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_finset_sum_le {τ : Type*} (s : Finset τ) (F : τ → Matrix ι κ ℝ) (r : ℕ)
    (h : ∀ t ∈ s, (F t).rank ≤ r) : (∑ t ∈ s, F t).rank ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    have h1 := h t (Finset.mem_insert_self t s)
    have h2 := ih fun u hu => h u (Finset.mem_insert_of_mem hu)
    have h3 := rank_add_le (F t) (∑ t ∈ s, F t)
    linarith [add_mul s.card 1 r]

end Rank

end TournamentRank
