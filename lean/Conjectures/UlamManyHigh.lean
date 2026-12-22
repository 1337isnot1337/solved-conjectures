import Conjectures.UlamManyDefs
import Conjectures.UlamLinkPiece

/-! Two local codegree patterns in the nonexceptional hosts. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


variable {V : Type} [DecidableEq V]

def largePair (A : System V) (z : ℝ) (e : Finset V) :=
  ∃ q ⊆ e, q.card = 2 ∧ z ≤ (codegree A q:ℝ)

def corner (A : System V) (z : ℝ) (e : Finset V) :=
  ∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ e = {x,y,w} ∧
    z ≤ (codegree A {x,y}:ℝ) ∧ z ≤ (codegree A {x,w}:ℝ)

theorem heavy_partners [Fintype V] {A : System V} (tr : Triple A) (x : V) (z : ℝ) :
    ((univ.filter fun y => x ≠ y ∧ z ≤ (codegree A {x,y}:ℝ)).card:ℝ)*z ≤ 2*(degree A x:ℝ) := by
  let T := univ.filter fun y => x ≠ y ∧ z ≤ (codegree A {x,y}:ℝ)
  let E := A.filter fun e => x ∈ e
  have key (y : V) (_hy : y ∈ T) :
      codegree A {x,y} = (E.filter (fun e => y ∈ e)).card := by
    unfold codegree E
    congr 1
    ext e
    simp [insert_subset_iff,and_assoc]
  have high : (T.card:ℝ)*z ≤ ∑ y ∈ T, (codegree A {x,y}:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=T) (fun y hy => (mem_filter.mp hy).2.2)
  have bound : (∑ y ∈ T, codegree A {x,y}) ≤ 2 * degree A x := by
    rw [sum_congr rfl key]
    calc
      _ = ∑ e ∈ E, (T.filter (fun y => y ∈ e)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ E, 2 := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨a,b⟩ := mem_filter.mp he
        have le : T.filter (fun y => y ∈ e) ⊆ e.erase x := by
          intro y hy
          obtain ⟨yt,ye⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨(mem_filter.mp yt).2.1.symm,ye⟩
        exact (card_le_card le).trans (by rw [card_erase_of_mem b,tr e a])
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]; rfl
  exact high.trans (by exact_mod_cast bound)

theorem triple_degrees [Fintype V] {A : System V} (tr : Triple A) :
    ∑ x, degree A x = 3*A.card := by
  calc
    _ = ∑ e ∈ A, (univ.filter fun x => x ∈ e).card := by
      simp only [degree,card_filter]
      rw [sum_comm]
    _ = ∑ _ ∈ A, 3 := by
      refine sum_congr rfl fun e he => ?_
      simpa using tr e he
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end
end Ulam.Many
