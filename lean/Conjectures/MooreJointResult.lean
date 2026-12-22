import Conjectures.MooreJointPair
import Conjectures.MooreJointMatrix

/-! When the gap is small, the two principal directions are simple.
The error matrix is diagonal in the same basis as adjacency. -/

namespace MooreGap.Joint
open Finset Matrix Spectrum EvenWalk Bi
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem graph (hd : 1 ≤ d) (hs : |σ| = 1) (h : EvenWalk.Data G d m c σ)
    (small : gap V d m < T d m) : Nonempty (Data G d m c σ) := by
  have herm : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have pl := positive h.regular
  have mi := negative c h.regular
  obtain ⟨i,hi⟩ := pick herm (w:=1) one_ne_zero
  obtain ⟨j,hj⟩ := pick herm (signs_ne c)
  have pos := equal herm pl (eigen herm i) hi
  have neg := equal herm mi (eigen herm j) hj
  have diff : (d:ℝ) ≠ -(d:ℝ) := by linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]
  have ji : j ≠ i := fun eq => diff (pos.symm.trans ((congrArg herm.eigenvalues eq.symm).trans neg))
  let f := herm.eigenvalues
  have bd (l) (li : l ≠ i) (lj : l ≠ j) :
      |Roots.P ((d:ℝ)-1) m (f l)| ≤ gap V d m := by
    obtain ⟨x,ex,wx,sx,nx⟩ := other herm pl mi diff hi hj li lj
    exact Bi.bound hs h ex wx sx nx
  have left (l) (li : l ≠ i) : f l ≠ (d:ℝ) := by
    rintro eq
    by_cases lj : l = j
    · subst l
      exact diff (eq.symm.trans neg)
    have b := bd l li lj
    rw [eq,principal hd h,abs_of_nonneg (Nat.cast_nonneg _)] at b
    exact small.not_ge b
  have right (l) (lj : l ≠ j) : f l ≠ -(d:ℝ) := by
    rintro eq
    by_cases li : l = i
    · subst l
      exact diff (pos.symm.trans eq)
    have b := bd l li lj
    rw [eq,parity,principal hd h,abs_mul, Nat.abs_cast] at b
    split at b <;> simp only [abs_neg,abs_one,one_mul] at b <;> exact small.not_ge b
  let q := (if Even m then (1:ℝ) else -1) * gap V d m
  let e (l : V) := if l = i then gap V d m else if l = j then q else
    σ * -Roots.P ((d:ℝ)-1) m (f l)
  refine ⟨⟨herm,i,j,ji,pos,neg,e,?_,?_,fun l li lj => by simp [e,li,lj,f],
    by simp [e],by simp [e,ji,q]⟩⟩
  · intro l
    by_cases li : l = i
    · subst l
      rw [show e i = gap V d m by simp [e]]
      apply align herm pl _ hi left
      funext u
      simpa [mulVec_apply_eq_sum,gap] using h.error u
    by_cases lj : l = j
    · subst l
      rw [show e j = q by simp [e,ji]]
      exact align herm mi (signs_error hd h) hj right
    have wx : (1 : V → ℝ) ⬝ᵥ column herm l = 0 :=
      Classical.byContradiction fun nz => left l li (equal herm pl (eigen herm l) nz)
    have sx : signs c ⬝ᵥ column herm l = 0 :=
      Classical.byContradiction fun nz => right l lj (equal herm mi (eigen herm l) nz)
    simp only [e,ite_eq_right li,ite_eq_right lj,E,smul_mulVec,sub_mulVec,kill c m wx sx,
      mul_walk (eigen herm l),zero_sub,neg_smul,mul_smul,f]
  · intro l
    have nn : 0 ≤ gap V d m := by unfold gap; positivity
    by_cases li : l = i
    · simp [e,li,abs_of_nonneg nn]
    by_cases lj : l = j
    · simp only [e,ite_eq_right li,ite_eq_left lj,q,abs_mul,abs_of_nonneg nn]
      split <;> simp
    simpa only [e,ite_eq_right li,ite_eq_right lj,abs_mul,hs,one_mul,abs_neg] using bd l li lj

end
end MooreGap.Joint
