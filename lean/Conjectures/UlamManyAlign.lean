import Conjectures.UlamManyMatching

/-! One cyclic shift simultaneously aligns the completions in every row. Iterating costs only the row density in each further host. -/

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


theorem shift_avg [NeZero n] (D E : Fin q → Finset (Fin n))
    (density : ∀ i, r*n ≤ (E i).card) :
    ∃ J : Fin q → Finset (Fin n), (∀ i, J i ⊆ D i) ∧
      (∃ σ : Equiv.Perm (Fin n), ∀ i, ∀ y ∈ J i, σ y ∈ E i) ∧
      (∑ i, ((D i).card:ℝ))*r ≤ ∑ i, ((J i).card:ℝ) := by
  let L (x : Fin n) (i : Fin q) := (D i).filter fun y => y+x ∈ E i
  have row_sum (i : Fin q) :
      (∑ x, (L x i).card) = (D i).card * (E i).card := by
    simp only [L,card_filter]
    rw [sum_comm]
    have h (y : Fin n) : (∑ x, if y+x ∈ E i then (1:ℕ) else 0) = (E i).card := by
      refine (Equiv.sum_comp (Equiv.addLeft y) (fun x => if x ∈ E i then (1:ℕ) else 0)).trans ?_
      simp
    rw [sum_congr rfl (fun y _ => h y),sum_const,smul_eq_mul]
  obtain ⟨x,_,best⟩ := exists_max_image univ (fun x => ∑ i, (L x i).card) univ_nonempty
  have count := sum_le_sum (s:=univ) (fun y _ => best y (mem_univ _))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_comm,
    sum_congr rfl (fun i _ => row_sum i)] at count
  have g : (∑ i, ((D i).card:ℝ)*(E i).card) ≤ (n:ℝ)*∑ i, ((L x i).card:ℝ) := by
    exact_mod_cast count
  refine ⟨L x,fun _ => filter_subset _ _,⟨Equiv.addRight x,fun i y hy => (mem_filter.mp hy).2⟩,?_⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply (mul_le_mul_iff_right₀ pn).mp
  refine le_trans ?_ g
  rw [sum_mul,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  linarith only [mul_le_mul_of_nonneg_left (density i) (Nat.cast_nonneg (α:=ℝ) (D i).card)]

def Aligned (R : Fin k → System (Fin n)) (D : Fin q → Finset (Fin n)) (i : Fin k) :=
  ∃ (g : Fin q × Fin 2 ↪ Fin n) (p : Equiv.Perm (Fin n)), ∀ u, ∀ y ∈ D u,
    p y ∈ leaves (R i) g u

theorem many_rows [NeZero n] (source : ∀ u, z ≤ (leaves (R i) f u).card)
    (others : ∀ j, j ≠ i → ∃ g : Fin q × Fin 2 ↪ Fin n, ∀ u, r*n ≤ (leaves (R j) g u).card)
    (nonneg : 0 ≤ r) (S : Finset (Fin k)) (off : i ∉ S) :
    ∃ D : Fin q → Finset (Fin n), (∀ u, D u ⊆ leaves (R i) f u) ∧
      (∀ j ∈ S, Aligned R D j) ∧ (q:ℝ)*z*r^S.card ≤ ∑ u, ((D u).card:ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,fun _ => Subset.rfl,by simp,?_⟩
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,card_empty,pow_zero,mul_one]
      using sum_le_sum (s:=univ) (fun u _ => source u)
  | @insert j S fresh ih =>
    have ne : j ≠ i := fun e => off (e ▸ mem_insert_self j S)
    obtain ⟨D,sub,into,large⟩ := ih (fun o => off (mem_insert_of_mem o))
    obtain ⟨g,dense⟩ := others j ne
    obtain ⟨J,js,⟨σ,hit⟩,high⟩ := shift_avg D _ dense
    refine ⟨J,fun u => (js u).trans (sub u),?_,?_⟩
    · intro j' hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨g,σ,hit⟩
      obtain ⟨g',p,ok⟩ := into j' hj
      exact ⟨g',p,fun u y hy => ok u y (js u hy)⟩
    rw [card_insert_of_notMem fresh,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right large nonneg).trans high

end
end Ulam.Many
