import Conjectures.CompoundTraceLayers
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum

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


def complex (A : Matrix I I ℝ) := A.map (Complex.ofRealHom : ℝ →+* ℂ)

def roots (A : Matrix I I ℝ) := insert (0:ℂ) (complex A).charpoly.roots.toFinset

theorem roots_iff : z ∈ roots A ↔ z = 0 ∨ z ∈ spectrum ℂ (complex A) := by
  rw [roots,mem_insert,Multiset.mem_toFinset,
    Polynomial.mem_roots (complex A).charpoly_monic.ne_zero,Matrix.mem_spectrum_iff_isRoot_charpoly]

theorem root_zero (A : Matrix I I ℝ) : 0 ∈ roots A := roots_iff.mpr (.inl rfl)

/-- Largest absolute value of a complex eigenvalue, with value zero on
the empty matrix. -/
def radius (A : Matrix I I ℝ) : ℝ :=
  (roots A).sup' ⟨0,root_zero A⟩ fun z => ‖z‖

theorem root_le (hz : z ∈ roots A) : ‖z‖ ≤ radius A :=
  le_sup' (fun z => ‖z‖) hz

theorem radius_nn (A : Matrix I I ℝ) : 0 ≤ radius A :=
  (norm_nonneg _).trans (root_le (root_zero A))

theorem radius_le (h : 0 ≤ L) (hA : ∀ z ∈ spectrum ℂ (complex A), ‖z‖ ≤ L) :
    radius A ≤ L := by
  obtain ⟨z,hz,hr⟩ := exists_mem_eq_sup' ⟨0,root_zero A⟩ (fun z => ‖z‖)
  rw [radius,hr]
  rcases roots_iff.mp hz with he|he
  · rwa [he,norm_zero]
  exact hA _ he

theorem mem_le (hz : z ∈ spectrum ℂ (complex A)) : ‖z‖ ≤ radius A :=
  root_le (roots_iff.mpr (.inr hz))

theorem radius_realized (A : Matrix I I ℝ) :
    ∃ z ∈ roots A, radius A = ‖z‖ :=
  exists_mem_eq_sup' ⟨0,root_zero A⟩ (fun z => ‖z‖)

theorem radius_power (A : Matrix I I ℝ) (ht : 0 < t) :
    radius (A^t) = radius A ^ t := by
  have hc : complex (A^t) = complex A ^ t := Matrix.map_pow _ _ _
  apply le_antisymm
  · apply radius_le (pow_nonneg (radius_nn A) _)
    rw [hc,spectrum.map_pow_of_pos _ ht]
    rintro _ ⟨z,hz,rfl⟩
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_le hz) _
  obtain ⟨z,hz,hr⟩ := radius_realized A
  rw [hr,← norm_pow]
  apply root_le
  rw [roots_iff,hc]
  rcases roots_iff.mp hz with he|he
  · exact .inl (by rw [he,zero_pow ht.ne'])
  exact .inr (spectrum.pow_mem_pow _ _ he)

end
end CompoundTrace
