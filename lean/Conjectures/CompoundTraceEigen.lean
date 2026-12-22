import Conjectures.CompoundTraceRadius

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


theorem eigen : z ∈ spectrum ℂ (complex A) ↔
    ∃ w : I → ℂ, w ≠ 0 ∧ ∀ i, (∑ j, (A i j : ℂ) * w j) = z * w i := by
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
    refine ⟨w,hw.2,?_⟩
    have hv := hw.apply_eq_smul
    rw [Matrix.toLin'_apply] at hv
    exact fun i => congrFun hv i
  rintro ⟨w,hw,hs⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=w)
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.toLin'_apply]
  exact ⟨funext hs,hw⟩

theorem trace_bound (A : Matrix I I ℝ) : A.trace ≤ Fintype.card I * radius A := by
  have he : (complex A).trace = (A.trace : ℂ) := by
    simp [Matrix.trace,complex,Matrix.diag_apply]
  have hu : A.trace ≤ ‖(complex A).trace‖ := by
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  let m := (complex A).charpoly.roots
  have hc : m.card ≤ Fintype.card I :=
    (Polynomial.card_roots' _).trans_eq (Matrix.charpoly_natDegree_eq_dim _)
  have hs : ∀ y ∈ m.map (fun x => ‖x‖), y ≤ radius A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact root_le (mem_insert_of_mem (Multiset.mem_toFinset.mpr hx))
  rw [Matrix.trace_eq_sum_roots_charpoly (complex A)] at hu
  refine (hu.trans (norm_multiset_sum_le m)).trans ?_
  refine (Multiset.sum_le_card_nsmul _ _ hs).trans ?_
  rw [Multiset.card_map,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (radius_nn A)

theorem root_value (A : Matrix I I ℝ) : spectralRadius ℂ (complex A) = ENNReal.ofReal (radius A) := by
  have h (x : ℂ) : (↑‖x‖₊ : ENNReal) = ENNReal.ofReal ‖x‖ :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rw [h]
    exact ENNReal.ofReal_le_ofReal (mem_le hz)
  obtain ⟨z,hz,hr⟩ := radius_realized A
  rw [hr]
  rcases roots_iff.mp hz with he|he
  · simp [he]
  rw [← h]
  exact le_iSup₂_of_le z he le_rfl

end
end CompoundTrace
