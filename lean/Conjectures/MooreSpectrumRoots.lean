import Conjectures.MooreSpectrumShift
import Conjectures.MooreSpectrumTrace
import Conjectures.MooreSpectrumPoly

/-! The integer polynomial obtained after deleting the principal index
has exactly the remaining eigenvalues, including multiplicities. -/

namespace MooreGap.Spectrum
open Finset Polynomial Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem root_list (h : A.IsHermitian) (i : V) :
    A.charpoly.roots = {h.eigenvalues i} + ((univ.erase i).val.map h.eigenvalues) := by
  rw [h.roots_charpoly_eq_eigenvalues,RCLike.ofReal_real_eq_id,Function.id_comp,
    erase_val,← Multiset.map_singleton,← Multiset.map_add,Multiset.singleton_add,
    Multiset.cons_erase (show i ∈ univ.val from mem_univ i)]

theorem remove_principal (h : A.IsHermitian)
    {q : ℤ[X]} (monic : q.Monic) (lift : q.map (Int.castRingHom ℝ) = A.charpoly)
    {d : ℕ} (i : V) (hi : h.eigenvalues i = d) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = ((univ.erase i).val.map h.eigenvalues) := by
  have eq := root_list h i
  rw [hi,← lift] at eq
  have root : (d:ℝ) ∈ (q.map (Int.castRingHom ℝ)).roots := by rw [eq]; simp
  obtain ⟨p,hp,sp,roots⟩ := remove_root monic (by rw [lift]; exact h.splits_charpoly) root
  exact ⟨p,hp,sp,add_left_cancel (roots.symm.trans eq)⟩

theorem trace_others (h : A.IsHermitian) (i : V) (z : ℝ) (j : ℕ) :
    (((univ.erase i).val.map h.eigenvalues).map (Roots.P z j)).sum +
      Roots.P z j (h.eigenvalues i) = Matrix.trace (Walk.P z A j) := by
  rw [← trace_walk h,root_list h i,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,add_comm]

end
end MooreGap.Spectrum
