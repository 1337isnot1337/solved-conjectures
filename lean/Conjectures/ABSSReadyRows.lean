import Conjectures.ABSSReadyMatrix
import Conjectures.ABSSRowsInduct

/-! The normalized excess provides the pairwise tolerances for row subdivision. -/

namespace ABSS.Window
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {B d Q p K ε : ℝ}

variable (a : Window S B d Q p K ε) (room : Room B p K ε)

def relative (S : State G) (i j : V) :=
  max (S.correlation i j - ((S.line true i).card:ℝ)) 0 / ((S.line true i).card:ℝ)

include a room

theorem relative_le {i j : V} (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i)) :
    relative S i j ≤ K^2 := by
  have h : S.correlation i j ≤ ((S.line true i).card:ℝ)*K^2 := by
    calc
      _ ≤ ∑ _x ∈ S.line true i, K^2 := by
        refine sum_le_sum fun x hx => ?_
        have z := S.cols hi hj hx
        have l := a.between z.1
        have r := a.between z.2
        rw [sq]
        exact mul_le_mul l.2 r.2 r.1 (zero_le_one.trans room.k1.le)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hp := a.line_pos room true i
  apply (div_le_iff₀ hp).mpr
  exact max_le (by linarith only [h,hp]) (by positivity)

theorem ready : Label.Ready S B d Q p K (relative S) := by
  have factor : p+ε ≤ 2*p := by linarith only [room.linear,room.pp]
  refine ⟨a.sh,a.bal,?_,?_,a.mass room true,fun _ h => a.between h,?_,?_,?_⟩
  · exact fun x hx => (a.degree x hx).trans (mul_le_mul_of_nonneg_right factor a.sh.d0)
  · exact fun i hi A link => (a.forb i hi A link).trans (mul_le_mul_of_nonneg_right factor a.sh.q0)
  · exact fun _ h => a.weight room false h
  · exact fun _ hi _ hj => ⟨div_nonneg (le_max_right _ _) (Nat.cast_nonneg _),
      a.relative_le room hi hj⟩
  · intro i hi
    have eq : (S.part true (G.g i)).card = (S.line true i).card := (a.bal _).symm
    simp only [relative,← sum_div,eq]
    exact (div_le_iff₀ (a.line_pos room true i)).mpr (by
      rw [mul_assoc, ← sq]
      exact a.adjusted room hi)

end
end ABSS.Window
