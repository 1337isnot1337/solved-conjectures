import Conjectures.UlamManyAlgebra
import Conjectures.UlamManyAlign

/-! The aligned rows give a common triple system. A shared completion can occur in several rows, since each host uses a single permutation on all completions. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {q : ℕ} {f g : Fin q × Fin 2 ↪ Fin n} {D : Fin q → Finset (Fin n)}
  {R : Fin k → System (Fin n)} {i : Fin k} {r : ℝ}


theorem aligned_piece [NeZero n] (sub : ∀ j, R j ⊆ H j)
    (source : ∀ u, z ≤ (leaves (R i) f u).card)
    (others : ∀ j, j ≠ i → ∃ g : Fin q × Fin 2 ↪ Fin n, ∀ u, r*n ≤ (leaves (R j) g u).card)
    (nonneg : 0 ≤ r) :
    ∃ F, Piece H F ∧ (q:ℝ)*z*r^(k-1) ≤ F.card := by
  obtain ⟨D,fs,aligned,cnt⟩ := many_rows source others nonneg (univ.erase i) (notMem_erase _ _)
  refine ⟨attached f D,?_,?_⟩
  · intro j
    have align : Aligned R D j := by
      by_cases eq : j = i
      · subst j
        exact ⟨f,Equiv.refl _,fun u _ hy => fs u hy⟩
      exact aligned _ (mem_erase.mpr ⟨eq,mem_univ _⟩)
    obtain ⟨g,p,into⟩ := align
    obtain ⟨σ,carry⟩ := attach_into fs into
    exact ⟨σ,fun e he => sub j (carry e he)⟩
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at cnt
  rw [attach_count fs,Nat.cast_sum]
  exact cnt

theorem source_large (tr : Triple A) (hm : m ≤ 2*A.card)
    (hl : 1 ≤ log n) (small : ((supp A).card:ℝ) ≤ 3*s m*log n) :
    m ≤ 8*(A.filter (largePair A (s m/(100*(log n)^2)))).card := by
  let z := s m/(100*(log n)^2)
  have ps : 0 ≤ s m := by unfold s; positivity
  have pl : 0 < log n := by linarith
  have nn : 0 ≤ z := by unfold z; positivity
  have cap : ((supp A).card:ℝ)^2*z ≤ 9*(m:ℝ)/100 := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2) nn).trans_eq ?_
    unfold z
    rw [← cube m]
    field_simp
    ring
  have count : (m:ℝ) ≤ 2*A.card := by exact_mod_cast hm
  have few : (m:ℝ) ≤ 8*((A.filter (largePair A z)).card:ℝ) := by
    linarith only [count,cap,abundant tr nn,Nat.cast_nonneg (α:=ℝ) m]
  exact_mod_cast few

end
end Ulam.Many
