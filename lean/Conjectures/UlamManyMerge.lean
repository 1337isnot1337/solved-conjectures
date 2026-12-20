import Conjectures.UlamManyDefs
import Conjectures.UlamDenseLinks

/-! Average the overlap of two arrays of links. A cyclic shift aligns the rows, then a single vertex permutation aligns every pair system. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Sharing Duo
variable {h : ℕ}

theorem row_shift [NeZero h] (v w : Fin h → ℕ) :
    ∃ σ : Equiv.Perm (Fin h),
      (∑ i, v i)*(∑ i, w i) ≤ h*∑ i, v i*w (σ i) := by
  have avg : (∑ j, ∑ i, v i*w (i+j)) = (∑ i, v i)*(∑ i, w i) := by
    rw [sum_comm,sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_sum]
    exact congrArg (v i * ·) (Equiv.sum_comp (Equiv.addLeft i) w)
  obtain ⟨j,_,best⟩ := exists_max_image univ (fun j => ∑ i, v i*w (i+j)) univ_nonempty
  refine ⟨Equiv.addRight j,?_⟩
  have upper := sum_le_sum (s:=univ) (fun i _ => best i (mem_univ _))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,avg] at upper
  exact upper

theorem row_align {V : Type} [Fintype V] (Q R : Fin h → System V)
    (q : ∀ i, Duo.Pairs (Q i)) (r : ∀ i, Duo.Pairs (R i)) :
    ∃ p : Equiv.Perm V, ∃ F : Fin h → System V,
      (∀ i, F i ⊆ Q i ∧ Carries p (F i) (R i)) ∧
      (∑ i, (Q i).card*(R i).card) ≤ (∑ i, (F i).card)*(Fintype.card V)^2 := by
  let cut := fun (p : Equiv.Perm V) i => (Q i).filter fun e => imageAt e p ∈ R i
  let C := (Fintype.card V).choose 2
  have eq (i : Fin h) : (∑ p, (cut p i).card) = ∑ e ∈ Q i, (hits e (R i)).card := by
    have count {A : Type} (s : Finset A) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
    simp only [cut,hits,count,sum_filter]
    rw [sum_comm]
  have avg : ∑ p, (∑ i, (cut p i).card)*C =
      ∑ _ : Equiv.Perm V, ∑ i, (Q i).card*(R i).card := by
    simp only [sum_mul]
    rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun (_ : Equiv.Perm V) i =>
      (Q i).card*(R i).card)]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← sum_mul,eq,sum_mul]
    exact (sum_congr rfl (fun e he => pair_density (q i e he) (r i))).trans
      (by simp only [sum_const,card_univ,smul_eq_mul]; ring)
  have pos : ∃ p, (∑ i, (Q i).card*(R i).card) ≤ (∑ i, (cut p i).card)*C := by
    by_contra! miss
    exact avg.not_lt (sum_lt_sum_of_nonempty univ_nonempty (fun p _ => miss p))
  obtain ⟨p,hp⟩ := pos
  exact ⟨p,cut p,fun _ => ⟨filter_subset _ _,fun _ e => (mem_filter.mp e).2⟩,
    hp.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))⟩

end
end Ulam.Many
