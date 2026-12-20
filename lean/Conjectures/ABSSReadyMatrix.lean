import Conjectures.ABSSReadyExcess
import Conjectures.ABSSChoose

/-! Obtain the fractional assignment for the next round, including empty groups. -/

namespace ABSS.Window
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {B d Q p K ε : ℝ}

variable (a : Window S B d Q p K ε) (room : Room B p K ε)

include a room

theorem matrix : ∃ P, Matrix S (p*B/2) P := by
  apply State.choose_matrix (K := K)
  intro A
  refine ⟨a.bal A,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    rw [← (G.mem_pool.mp hx).2]
    exact a.mass room false x
  · intro x hx i hi
    obtain ⟨xx,xt⟩ := G.mem_pool.mp hx
    obtain ⟨ii,it⟩ := G.mem_pool.mp hi
    exact a.between (u := (x,i)) ⟨xx,ii,xt.trans it.symm⟩
  · intro x hx
    obtain ⟨xx,xt⟩ := G.mem_pool.mp hx
    rw [a.bal, ← xt]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)/10 ≤ 98/100)
      (Nat.cast_nonneg _)) (a.weight room false xx)
  · intro i hi
    obtain ⟨ii,it⟩ := G.mem_pool.mp hi
    rw [← it]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)/10 ≤ 98/100)
      (Nat.cast_nonneg _)) (a.weight room true ii)
  · intro i hi
    obtain ⟨ii,it⟩ := G.mem_pool.mp hi
    rw [← it]
    apply (a.adjusted room ii).trans
    change _ ≤ ((S.line true i).card:ℝ)^2/100
    linarith only [sq_nonneg ((S.line true i).card:ℝ)]

end
end ABSS.Window
