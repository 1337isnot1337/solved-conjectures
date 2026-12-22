import Conjectures.CompoundTraceConcavity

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

variable {s : ℝ}

theorem radius_smul_le (A : Matrix I I ℝ) (hs : 0 < s) :
    s * radius A ≤ radius (s • A) := by
  obtain ⟨z,hz,he⟩ := radius_realized A
  rw [he,show s * ‖z‖ = ‖(s : ℂ) * z‖ by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]]
  refine root_le (roots_iff.mpr ?_)
  rcases roots_iff.mp hz with h|h
  · exact .inl (by rw [h,mul_zero])
  obtain ⟨w,hw,hv⟩ := eigen.mp h
  refine .inr (eigen.mpr ⟨w,hw,?_⟩)
  intro i
  rw [mul_assoc,← hv,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem radius_smul (A : Matrix I I ℝ) (hs : 0 < s) :
    radius (s • A) = s * radius A := by
  refine le_antisymm ?_ (radius_smul_le A hs)
  have h := radius_smul_le (s • A) (inv_pos.mpr hs)
  rwa [inv_smul_smul₀ hs.ne',inv_mul_le_iff₀ hs] at h

def stretch (E : I → I → ℝ) (s : ℝ) := fun i j => s * E i j

omit [DecidableEq I] [Fintype I] in
theorem Positive.stretch (h : Positive E) (hs : 0 < s) :
    Positive (CompoundTrace.stretch E s) := fun i j => mul_nonneg hs.le (h i j)

theorem scale_compound (E : I → I → ℝ) (k : Degree I) (s : ℝ) :
    compound (stretch E s) k = s ^ k.val • compound E k := by
  ext X Y
  change allDegrees (stretch E s) X.val Y.val = s ^ k.val * allDegrees E X.val Y.val
  rw [all_entry,all_entry]
  unfold stretch
  rw [scale_perfect,mul_comm]
  rw [show (kept X.val).card = k.val from active_card X]

theorem scale_rho (E : I → I → ℝ) (k : Degree I) (hs : 0 < s) :
    rho (stretch E s) k = s ^ k.val * rho E k := by
  rw [rho,rho,scale_compound,radius_smul _ (pow_pos hs _)]

theorem scale_grand (E : I → I → ℝ) (s : ℝ) :
    grand (stretch E s) 1 = ∑ k : Degree I, s ^ k.val * (compound E k).trace := by
  simp only [grand,pow_one,scale_compound,Matrix.trace_smul,smul_eq_mul]

end
end CompoundTrace
